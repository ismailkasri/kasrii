try {
  require('dotenv').config();
} catch (_) {}

const WebSocket = require('ws');
const { ethers } = require('ethers');
const axios = require('axios');
const http = require('http');

// ==========================================
// 1. Configuration & Constants
// ==========================================
const TELEGRAM_BOT_TOKEN = process.env.TELEGRAM_BOT_TOKEN;
const TELEGRAM_CHAT_ID = process.env.TELEGRAM_CHAT_ID;
const SOLANA_WSS_URL = process.env.SOLANA_WSS_URL;
const BSC_WSS_URL = process.env.BSC_WSS_URL;

if (!TELEGRAM_BOT_TOKEN || !TELEGRAM_CHAT_ID || !SOLANA_WSS_URL || !BSC_WSS_URL) {
  console.error(
    '❌ Error: Missing required environment variables: TELEGRAM_BOT_TOKEN, TELEGRAM_CHAT_ID, SOLANA_WSS_URL, BSC_WSS_URL'
  );
  process.exit(1);
}

const PORT = process.env.PORT || 10000;
const USER_AGENT = 'Mozilla/5.0 (Dual-Chain-Backup-Sniper)';

// Free APIs
const DEXSCREENER_PROFILES_URL = 'https://api.dexscreener.com/token-profiles/latest/v1';
const DEXSCREENER_BOOSTS_URL = 'https://api.dexscreener.com/token-boosts/latest/v1';
const DEXSCREENER_SEARCH_SOL_URL = 'https://api.dexscreener.com/latest/dex/search?q=pumpswap';
const DEXSCREENER_SEARCH_BSC_URL = 'https://api.dexscreener.com/latest/dex/search?q=four';
const DEXSCREENER_TOKENS_URL = 'https://api.dexscreener.com/latest/dex/tokens';
const RUGCHECK_BASE_URL = 'https://api.rugcheck.xyz/v1/tokens';
const GOPLUS_BSC_URL = 'https://api.gopluslabs.io/api/v1/token_security/56';

const WBNB_LOWER = '0xbb4cdb9cbd36b01bd1cbaebf2de08d9173bc095c';
const SOL_MINT = 'So11111111111111111111111111111111111111112';

// Flexible Backup Trending Filter (10m - 50m)
const MIN_AGE_MINUTES = 10;
const MAX_AGE_MINUTES = 50;
const MIN_LIQUIDITY_USD = 5000;

// Strict Alternation & Cooldown Timers
const CHAIN_COOLDOWN_MS = 20 * 60 * 1000;         // 20 minutes per chain after it posts
const ALTERNATION_GAP_MS = 10 * 60 * 1000;        // Minimum 10 minutes between any two alerts (Sol <-> BSC)

// Polling & Anti-429 Guard
const SCAN_INTERVAL_MS = 90 * 1000;               // Scan every 90s
const MULTIPLIER_INTERVAL_MS = 90 * 1000;         // Multiplier tracker every 90s (staggered 45s)
const DEX_MIN_SPACING_MS = 2000;
const DEX_429_COOLDOWN_MS = 90 * 1000;
const DEXSCREENER_MAX_BATCH = 30;

// Multiplier Tracker Settings
const MULTIPLIER_LEVELS = [1.5, 2, 3, 5, 8, 10, 15, 20, 50];
const MULTIPLIER_TRACK_DURATION_MS = 3 * 60 * 60 * 1000; // 3 hours

// Reconnect & Cleanup
const RECONNECT_DELAY_MS = 5000;
const CLEANUP_INTERVAL_MS = 10 * 60 * 1000;
const REJECT_COOLDOWN_MS = 10 * 60 * 1000;

// In-Memory State
const alertedContracts = new Set();               // CA keys ('sol:MINT' or 'bsc:0x...')
const rejectedCache = new Map();                  // CA key -> rejectedAt
const trackedTokens = new Map();                  // CA key -> tracker info

let solCooldownUntil = 0;
let bscCooldownUntil = 0;
let lastAnyAlertTime = 0;
let lastAlertChain = null;                        // 'solana' | 'bsc' | null

let isScanning = false;
let isCheckingMultipliers = false;

// DexScreener Serialized Lock
let lastDexCallAt = 0;
let dexRateLimitUntil = 0;
let dexRequestLock = Promise.resolve();

// Chainstack Solana WSS State
let solWs = null;
let solWsReady = false;
let solLatestSlot = 0;
let solReconnectTimer = null;
let solPingInterval = null;
let solPendingRpc = new Map();
let solRpcId = 1;

// Chainstack BSC WSS State
let bscProvider = null;
let bscWsReady = false;
let bscLatestBlock = 0;
let bscProviderGen = 0;
let bscReconnectTimer = null;
let bscPingInterval = null;

// ==========================================
// 2. Helper Functions
// ==========================================
function sleep(ms) {
  return new Promise((resolve) => setTimeout(resolve, ms));
}

function getContractKey(chain, address) {
  return chain === 'solana' ? `sol:${address}` : `bsc:${String(address).toLowerCase()}`;
}

function canPostSolana(now = Date.now()) {
  const chainReady = now >= solCooldownUntil;
  const gapReady = lastAnyAlertTime === 0 || now - lastAnyAlertTime >= ALTERNATION_GAP_MS;
  return chainReady && gapReady;
}

function canPostBsc(now = Date.now()) {
  const chainReady = now >= bscCooldownUntil;
  const gapReady = lastAnyAlertTime === 0 || now - lastAnyAlertTime >= ALTERNATION_GAP_MS;
  return chainReady && gapReady;
}

function getRemainingMin(untilMs) {
  const diff = untilMs - Date.now();
  return diff > 0 ? Number((diff / 60000).toFixed(1)) : 0;
}

function escapeHtml(text) {
  try {
    if (text === null || text === undefined) return '';
    return String(text)
      .replace(/&/g, '&amp;')
      .replace(/</g, '&lt;')
      .replace(/>/g, '&gt;')
      .replace(/"/g, '&quot;');
  } catch (err) {
    return '';
  }
}

function formatUsd(amount) {
  try {
    if (!Number.isFinite(amount) || amount <= 0) return '$0';
    if (amount >= 1_000_000) return `$${(amount / 1_000_000).toFixed(2)}M`;
    if (amount >= 1_000) return `$${(amount / 1_000).toFixed(1)}K`;
    return `$${amount.toFixed(0)}`;
  } catch (err) {
    return '$0';
  }
}

function formatMultiplierMc(amount) {
  try {
    if (!Number.isFinite(amount) || amount <= 0) return '0';
    if (amount >= 1_000_000) return `${(amount / 1_000_000).toFixed(1)}M`;
    if (amount >= 1_000) return `${(amount / 1_000).toFixed(1)}K`;
    return `${amount.toFixed(0)}`;
  } catch (err) {
    return '0';
  }
}

function formatElapsedTime(alertTime) {
  try {
    const totalMinutes = Math.max(0, Math.floor((Date.now() - alertTime) / 60000));
    const hours = Math.floor(totalMinutes / 60);
    const minutes = totalMinutes % 60;
    if (hours > 0) {
      return `${hours}h:${minutes}m`;
    }
    return `${minutes}m`;
  } catch (err) {
    return '0m';
  }
}

// ==========================================
// 3. Chainstack Solana WSS & BSC WSS Connections (Auto-Reconnect)
// ==========================================
function solWssRpc(method, params = []) {
  return new Promise((resolve) => {
    try {
      if (!solWs || solWs.readyState !== WebSocket.OPEN) {
        resolve(null);
        return;
      }

      const id = solRpcId++;
      const timer = setTimeout(() => {
        solPendingRpc.delete(id);
        resolve(null);
      }, 6000);

      solPendingRpc.set(id, { resolve, timer });
      solWs.send(JSON.stringify({ jsonrpc: '2.0', id, method, params }));
    } catch (err) {
      resolve(null);
    }
  });
}

function scheduleSolReconnect() {
  try {
    solWsReady = false;
    if (solPingInterval) {
      clearInterval(solPingInterval);
      solPingInterval = null;
    }
    for (const [, pending] of solPendingRpc.entries()) {
      clearTimeout(pending.timer);
      pending.resolve(null);
    }
    solPendingRpc.clear();

    if (solReconnectTimer) return;
    console.log(`🔄 Reconnecting Chainstack Solana WSS in ${RECONNECT_DELAY_MS / 1000}s...`);
    solReconnectTimer = setTimeout(() => {
      solReconnectTimer = null;
      connectSolanaWss();
    }, RECONNECT_DELAY_MS);
  } catch (err) {
    console.error('⚠️ Error in scheduleSolReconnect:', err.message);
  }
}

function connectSolanaWss() {
  try {
    if (solWs) {
      try {
        solWs.removeAllListeners();
        solWs.terminate();
      } catch (_) {}
      solWs = null;
    }

    console.log('🔌 Connecting to Chainstack Solana WebSocket...');
    solWs = new WebSocket(SOLANA_WSS_URL);

    solWs.on('open', async () => {
      try {
        solWsReady = true;
        const slot = await solWssRpc('getSlot');
        if (Number.isFinite(slot)) solLatestSlot = slot;
        console.log(`🟢 Connected to Chainstack Solana WSS (Slot: #${solLatestSlot})`);

        if (solPingInterval) clearInterval(solPingInterval);
        solPingInterval = setInterval(async () => {
          try {
            if (solWs && solWs.readyState === WebSocket.OPEN) {
              solWs.ping();
              const latest = await solWssRpc('getSlot');
              if (Number.isFinite(latest)) solLatestSlot = latest;
            }
          } catch (_) {}
        }, 30000);
      } catch (err) {
        console.error('⚠️ Solana WSS open error:', err.message);
      }
    });

    solWs.on('message', (raw) => {
      try {
        const msg = JSON.parse(raw.toString());
        if (msg.id && solPendingRpc.has(msg.id)) {
          const pending = solPendingRpc.get(msg.id);
          solPendingRpc.delete(msg.id);
          clearTimeout(pending.timer);
          pending.resolve(msg.result ?? null);
        }
      } catch (_) {}
    });

    solWs.on('close', (code) => {
      console.warn(`🔴 Chainstack Solana WSS closed (Code: ${code})`);
      scheduleSolReconnect();
    });

    solWs.on('error', (err) => {
      console.error('❌ Chainstack Solana WSS error:', err.message);
      try {
        solWs.close();
      } catch (_) {
        scheduleSolReconnect();
      }
    });
  } catch (err) {
    console.error('❌ Failed to initialize Chainstack Solana WSS:', err.message);
    scheduleSolReconnect();
  }
}

function cleanupBscProvider() {
  try {
    bscWsReady = false;
    if (bscPingInterval) {
      clearInterval(bscPingInterval);
      bscPingInterval = null;
    }
    if (bscProvider) {
      try {
        bscProvider.removeAllListeners();
        bscProvider.destroy();
      } catch (_) {}
      bscProvider = null;
    }
  } catch (err) {
    console.error('⚠️ Error cleaning up BSC provider:', err.message);
  }
}

function scheduleBscReconnect(gen) {
  try {
    if (gen !== bscProviderGen) return;
    if (bscReconnectTimer) return;

    cleanupBscProvider();
    console.log(`🔄 Reconnecting Chainstack BSC WSS in ${RECONNECT_DELAY_MS / 1000}s...`);
    bscReconnectTimer = setTimeout(() => {
      bscReconnectTimer = null;
      connectBscWss();
    }, RECONNECT_DELAY_MS);
  } catch (err) {
    console.error('⚠️ Error in scheduleBscReconnect:', err.message);
  }
}

async function connectBscWss() {
  const currentGen = ++bscProviderGen;

  try {
    cleanupBscProvider();
    console.log('🔌 Connecting to Chainstack BSC WebSocket...');

    bscProvider = new ethers.WebSocketProvider(BSC_WSS_URL, 56, { staticNetwork: true });

    const rawWs = bscProvider.websocket;
    if (rawWs && typeof rawWs.on === 'function') {
      rawWs.on('error', (err) => {
        console.error('❌ Chainstack BSC WSS error:', err.message);
        scheduleBscReconnect(currentGen);
      });
      rawWs.on('close', (code) => {
        console.warn(`🔴 Chainstack BSC WSS closed (Code: ${code})`);
        scheduleBscReconnect(currentGen);
      });
    }

    bscProvider.on('error', (err) => {
      console.error('❌ Ethers BSC provider error:', err.message);
      scheduleBscReconnect(currentGen);
    });

    await bscProvider.ready;
    if (currentGen !== bscProviderGen) return;

    const block = await bscProvider.getBlockNumber();
    bscLatestBlock = block;
    bscWsReady = true;
    console.log(`🟢 Connected to Chainstack BSC WSS (Block: #${bscLatestBlock})`);

    bscPingInterval = setInterval(async () => {
      try {
        if (bscProvider?.websocket && bscProvider.websocket.readyState === 1) {
          if (typeof bscProvider.websocket.ping === 'function') {
            bscProvider.websocket.ping();
          }
          const latest = await bscProvider.getBlockNumber().catch(() => null);
          if (Number.isFinite(latest)) bscLatestBlock = latest;
        }
      } catch (_) {}
    }, 30000);
  } catch (err) {
    console.error('❌ Failed to connect to Chainstack BSC WSS:', err.message);
    scheduleBscReconnect(currentGen);
  }
}

// ==========================================
// 4. DexScreener Serialized Batch Fetcher (Anti-429)
// ==========================================
function dexScreenerGet(url) {
  const run = async () => {
    try {
      const now = Date.now();
      if (now < dexRateLimitUntil) {
        const waitSec = Math.ceil((dexRateLimitUntil - now) / 1000);
        console.log(`⏳ Skipping DexScreener call (429 cooldown: ${waitSec}s left)`);
        return null;
      }

      const elapsed = now - lastDexCallAt;
      if (elapsed < DEX_MIN_SPACING_MS) {
        await sleep(DEX_MIN_SPACING_MS - elapsed);
      }

      if (Date.now() < dexRateLimitUntil) {
        return null;
      }

      lastDexCallAt = Date.now();
      const response = await axios.get(url, {
        headers: {
          'User-Agent': USER_AGENT,
          Accept: 'application/json',
        },
        timeout: 8000,
      });

      return response.data;
    } catch (err) {
      if (err.response?.status === 429) {
        dexRateLimitUntil = Date.now() + DEX_429_COOLDOWN_MS;
        console.warn(
          `⚠️ DexScreener 429 Too Many Requests. Cooling down for ${DEX_429_COOLDOWN_MS / 1000}s...`
        );
      } else {
        console.error('⚠️ DexScreener request failed:', err.message);
      }
      return null;
    }
  };

  const next = dexRequestLock.then(run, run);
  dexRequestLock = next.catch(() => null);
  return next;
}

function mergePairsForChain(pairs, targetChain, boostMap, targetMap) {
  if (!Array.isArray(pairs)) return;

  for (const pair of pairs) {
    if (String(pair?.chainId || '').toLowerCase() !== targetChain) continue;
    const displayAddress = pair?.baseToken?.address;
    if (!displayAddress) continue;

    const key = getContractKey(targetChain, displayAddress);
    if (targetChain === 'solana' && displayAddress === SOL_MINT) continue;
    if (targetChain === 'bsc' && displayAddress.toLowerCase() === WBNB_LOWER) continue;

    const liquidityUsd = Number(pair?.liquidity?.usd) || 0;
    const volumeH1 = Number(pair?.volume?.h1) || 0;
    const boostScore = boostMap?.get(key) || 0;
    const existing = targetMap.get(key);

    if (
      !existing ||
      liquidityUsd > existing.liquidityUsd ||
      (liquidityUsd === existing.liquidityUsd && volumeH1 > existing.volumeH1)
    ) {
      targetMap.set(key, {
        key,
        chain: targetChain,
        address: displayAddress,
        pairAddress: pair.pairAddress || '',
        dexId: String(pair.dexId || '').toLowerCase(),
        pairUrl: String(pair.url || '').toLowerCase(),
        name: pair?.baseToken?.name || 'Unknown Token',
        symbol: pair?.baseToken?.symbol || 'UNKNOWN',
        priceUsd: Number(pair.priceUsd) || 0,
        marketCapUsd: Number(pair.marketCap) || Number(pair.fdv) || 0,
        liquidityUsd,
        volumeH1,
        buysH1: Number(pair?.txns?.h1?.buys) || 0,
        sellsH1: Number(pair?.txns?.h1?.sells) || 0,
        pairCreatedAt: Number(pair.pairCreatedAt) || 0,
        boostScore,
        trendRankScore: volumeH1 + Math.min(25000, boostScore * 50),
      });
    }
  }
}

// Single HTTP request for up to 30 addresses (NO loop)
async function fetchPairsBatchSingleCall(addresses, targetChain, boostMap) {
  const resultMap = new Map();
  try {
    if (!Array.isArray(addresses) || addresses.length === 0) return resultMap;

    const batch = [...new Set(addresses.filter(Boolean))].slice(0, DEXSCREENER_MAX_BATCH);
    if (batch.length === 0) return resultMap;

    const data = await dexScreenerGet(`${DEXSCREENER_TOKENS_URL}/${batch.join(',')}`);
    mergePairsForChain(data?.pairs, targetChain, boostMap, resultMap);
  } catch (err) {
    console.error(`⚠️ Error in fetchPairsBatchSingleCall (${targetChain}):`, err.message);
  }
  return resultMap;
}

async function fetchTrendingCandidatesForChain(chain, profilesData, boostsData) {
  const pairsMap = new Map();
  const boostMap = new Map();

  try {
    const now = Date.now();
    const isEligible = (key) => {
      if (alertedContracts.has(key)) return false;
      const rejectedAt = rejectedCache.get(key);
      if (rejectedAt && now - rejectedAt < REJECT_COOLDOWN_MS) return false;
      return true;
    };

    const priorityAddresses = new Map(); // key -> address (from latest profiles & boosts)

    // 1. Collect newest token profiles first (contains brand-new launches)
    if (Array.isArray(profilesData)) {
      for (const item of profilesData) {
        if (String(item?.chainId || '').toLowerCase() !== chain || !item?.tokenAddress) continue;
        const addr = String(item.tokenAddress).trim();
        const key = getContractKey(chain, addr);
        if (isEligible(key) && !priorityAddresses.has(key)) {
          priorityAddresses.set(key, addr);
        }
      }
    }

    // 2. Collect latest boosted tokens
    if (Array.isArray(boostsData)) {
      for (const item of boostsData) {
        if (String(item?.chainId || '').toLowerCase() !== chain || !item?.tokenAddress) continue;
        const addr = String(item.tokenAddress).trim();
        const key = getContractKey(chain, addr);
        const boostVal = Number(item.totalAmount) || Number(item.amount) || 0;
        boostMap.set(key, Math.max(boostMap.get(key) || 0, boostVal));

        if (isEligible(key) && !priorityAddresses.has(key)) {
          priorityAddresses.set(key, addr);
        }
      }
    }

    // 3. Search fresh DEX pairs: q=pumpswap (Solana) or q=four (BSC)
    const searchUrl = chain === 'solana' ? DEXSCREENER_SEARCH_SOL_URL : DEXSCREENER_SEARCH_BSC_URL;
    const searchData = await dexScreenerGet(searchUrl);
    const searchPairs = Array.isArray(searchData?.pairs) ? [...searchData.pairs] : [];

    // Sort search pairs newest-created first before adding to batch/map
    searchPairs.sort((a, b) => (Number(b?.pairCreatedAt) || 0) - (Number(a?.pairCreatedAt) || 0));
    mergePairsForChain(searchPairs, chain, boostMap, pairsMap);

    const batchList = [...priorityAddresses.values()];
    for (const pair of searchPairs) {
      if (String(pair?.chainId || '').toLowerCase() !== chain) continue;
      const addr = pair?.baseToken?.address;
      if (!addr) continue;
      const key = getContractKey(chain, addr);
      if (isEligible(key) && !priorityAddresses.has(key)) {
        priorityAddresses.set(key, addr);
        batchList.push(addr);
      }
    }

    // 4. Single batched tokens request (up to 30 addresses) to fetch/refresh full pair metrics
    if (batchList.length > 0) {
      const freshBatch = await fetchPairsBatchSingleCall(batchList, chain, boostMap);
      for (const [k, v] of freshBatch.entries()) {
        pairsMap.set(k, v);
      }
    }
  } catch (err) {
    console.error(`⚠️ Error in fetchTrendingCandidatesForChain (${chain}):`, err.message);
  }

  return pairsMap;
}

// ==========================================
// 5. Fast Basic Security & Chainstack Live Confirmation
// ==========================================
async function checkSolanaSafetyAndLive(candidate) {
  try {
    const res = await axios
      .get(`${RUGCHECK_BASE_URL}/${candidate.address}/report/summary`, {
        headers: { 'User-Agent': USER_AGENT, Accept: 'application/json' },
        timeout: 8000,
      })
      .catch(() => null);

    const risks = Array.isArray(res?.data?.risks) ? res.data.risks : [];
    const dangerRisk = risks.find((r) => String(r?.level || '').toLowerCase() === 'danger');
    if (dangerRisk) {
      return {
        passed: false,
        reason: `RugCheck danger risk: ${dangerRisk.name || dangerRisk.description || 'Unknown'}`,
      };
    }

    let networkStatus = 'WSS Reconnecting';
    if (solWsReady) {
      const slot = await solWssRpc('getSlot');
      if (Number.isFinite(slot)) solLatestSlot = slot;
      networkStatus = `Slot #${solLatestSlot} ⚡`;
    }

    return {
      passed: true,
      securityLabel: 'RugCheck Safe ✅ (No Danger)',
      networkStatus,
    };
  } catch (err) {
    return { passed: false, reason: `Solana security error: ${err.message}` };
  }
}

async function checkBscSafetyAndLive(candidate) {
  try {
    const addrLower = candidate.address.toLowerCase();

    const res = await axios
      .get(`${GOPLUS_BSC_URL}?contract_addresses=${addrLower}`, {
        headers: { 'User-Agent': USER_AGENT, Accept: 'application/json' },
        timeout: 8000,
      })
      .catch(() => null);

    const sec = res?.data?.code === 1 ? res?.data?.result?.[addrLower] : null;
    if (sec && sec.is_honeypot === '1') {
      return { passed: false, reason: 'Confirmed honeypot (GoPlus is_honeypot=1)' };
    }

    const securityLabel =
      sec?.is_honeypot === '0' ? 'GoPlus Safe ✅ (Not Honeypot)' : 'GoPlus Unflagged ✅';

    let networkStatus = 'WSS Reconnecting';
    if (bscProvider && bscWsReady) {
      const block = await bscProvider.getBlockNumber().catch(() => null);
      if (Number.isFinite(block)) bscLatestBlock = block;
      networkStatus = `Block #${bscLatestBlock} ⚡`;
    }

    return {
      passed: true,
      securityLabel,
      networkStatus,
    };
  } catch (err) {
    return { passed: false, reason: `BSC security error: ${err.message}` };
  }
}

// ==========================================
// 6. Telegram Alerts & Multiplier Tracker
// ==========================================
async function sendTelegramAlert(candidate, safetyInfo) {
  try {
    const isSol = candidate.chain === 'solana';
    const safeName = escapeHtml(candidate.name || 'Unknown Token');
    const safeSymbol = escapeHtml(candidate.symbol || 'UNKNOWN');
    const ca = candidate.address;
    const totalTxs = Math.max(1, candidate.buysH1 + candidate.sellsH1);
    const buyPct = (candidate.buysH1 / totalTxs) * 100;

    const header = isSol
      ? `🟣⚡ <b>SOLANA TRENDING BACKUP ALERT!</b> ⚡🟣`
      : `🟡⚡ <b>BNB TRENDING BACKUP ALERT!</b> ⚡🟡`;

    const linksLine = isSol
      ? `<a href="https://pump.fun/coin/${ca}">Pump.fun</a> • ` +
        `<a href="https://photon-sol.tinyastro.io/en/lp/${ca}">Photon</a> • ` +
        `<a href="https://neo.bullx.io/terminal?chainId=1399811149&address=${ca}">BullX</a> • ` +
        `<a href="https://gmgn.ai/sol/token/${ca}">GMGN</a>`
      : `<a href="https://four.meme/token/${ca}">Four.meme</a> • ` +
        `<a href="https://dexscreener.com/bsc/${ca}">DexScreener</a> • ` +
        `<a href="https://gmgn.ai/bsc/token/${ca}">GMGN</a>`;

    const message = [
      header,
      `🏆 <b>${safeName} ($${safeSymbol})</b>`,
      ``,
      `💎 <b>MC:</b> <code>${formatUsd(candidate.marketCapUsd)}</code> | ⏱ <b>Age:</b> <code>${candidate.ageMinutes.toFixed(1)}m</code>`,
      `💧 <b>Liquidity:</b> <code>${formatUsd(candidate.liquidityUsd)}</code> | 💰 <b>Vol (1h):</b> <code>${formatUsd(candidate.volumeH1)}</code>`,
      `📊 <b>1h Buys/Sells:</b> <code>${candidate.buysH1}/${candidate.sellsH1}</code> (<code>${buyPct.toFixed(0)}% Buys</code>)`,
      ``,
      `🛡 <b>Security:</b> <code>${escapeHtml(safetyInfo.securityLabel)}</code>`,
      `📡 <b>Chainstack WSS:</b> <code>${escapeHtml(safetyInfo.networkStatus)}</code>`,
      ``,
      `📋 <b>CA:</b> <code>${ca}</code>`,
      ``,
      `🔗 <b>Quick Links:</b> ${linksLine}`,
    ].join('\n');

    const url = `https://api.telegram.org/bot${TELEGRAM_BOT_TOKEN}/sendMessage`;
    const response = await axios.post(
      url,
      {
        chat_id: TELEGRAM_CHAT_ID,
        text: message,
        parse_mode: 'HTML',
        disable_web_page_preview: true,
      },
      { timeout: 8000 }
    );

    const messageId = response?.data?.result?.message_id || null;
    console.log(
      `✅ [${candidate.chain.toUpperCase()}] BACKUP ALERT SENT: $${candidate.symbol} (${ca}) | Age: ${candidate.ageMinutes.toFixed(1)}m | Vol 1h: ${formatUsd(candidate.volumeH1)} [msg_id: ${messageId}]`
    );
    return messageId;
  } catch (err) {
    console.error(
      '❌ Failed to send Telegram message:',
      err.response?.data?.description || err.message
    );
    return null;
  }
}

async function sendMultiplierReply(tracker, multiplier, currentMC) {
  try {
    const emoji = tracker.chain === 'solana' ? '🟣' : '🟡';
    const elapsed = formatElapsedTime(tracker.alertTime);
    const safeSymbol = escapeHtml(tracker.symbol || 'UNKNOWN');
    const text = `${emoji} $${safeSymbol} ${multiplier.toFixed(1)}x 💹 ${formatMultiplierMc(tracker.initialMC)} ↗️ ${formatMultiplierMc(currentMC)} in ${elapsed}`;

    const url = `https://api.telegram.org/bot${TELEGRAM_BOT_TOKEN}/sendMessage`;
    await axios.post(
      url,
      {
        chat_id: TELEGRAM_CHAT_ID,
        text,
        parse_mode: 'HTML',
        reply_to_message_id: tracker.messageId,
        allow_sending_without_reply: true,
        disable_web_page_preview: true,
      },
      { timeout: 8000 }
    );

    console.log(`🚀 [${tracker.chain.toUpperCase()}] Multiplier sent: $${tracker.symbol} ${multiplier.toFixed(1)}x`);
    return true;
  } catch (err) {
    console.error(
      `❌ Failed to send multiplier reply for $${tracker.symbol}:`,
      err.response?.data?.description || err.message
    );
    return false;
  }
}

async function checkAllMultipliers() {
  if (trackedTokens.size === 0 || isCheckingMultipliers) return;
  isCheckingMultipliers = true;

  try {
    const now = Date.now();
    const solAddresses = [];
    const bscAddresses = [];

    for (const [key, tracker] of trackedTokens.entries()) {
      if (now - tracker.alertTime >= MULTIPLIER_TRACK_DURATION_MS) {
        trackedTokens.delete(key);
        console.log(`⏹️ Multiplier tracking ended (3h limit) for $${tracker.symbol} (${key})`);
      } else if (tracker.chain === 'solana') {
        solAddresses.push(tracker.address);
      } else {
        bscAddresses.push(tracker.address);
      }
    }

    if (trackedTokens.size === 0) return;

    const mergedPairs = new Map();

    if (solAddresses.length > 0) {
      const solPairs = await fetchPairsBatchSingleCall(solAddresses, 'solana', null);
      for (const [k, v] of solPairs.entries()) mergedPairs.set(k, v);
    }

    if (bscAddresses.length > 0) {
      const bscPairs = await fetchPairsBatchSingleCall(bscAddresses, 'bsc', null);
      for (const [k, v] of bscPairs.entries()) mergedPairs.set(k, v);
    }

    if (mergedPairs.size === 0) return;

    for (const [key, tracker] of trackedTokens.entries()) {
      if (!tracker || tracker.initialMC <= 0) continue;

      const pairInfo = mergedPairs.get(key);
      if (!pairInfo) continue;

      let currentMC = pairInfo.marketCapUsd;
      if (currentMC <= 0 && pairInfo.priceUsd > 0 && tracker.initialPriceUsd > 0) {
        currentMC = tracker.initialMC * (pairInfo.priceUsd / tracker.initialPriceUsd);
      }
      if (currentMC <= 0) continue;

      let targetLevel = null;
      for (const level of MULTIPLIER_LEVELS) {
        if (level > tracker.lastMultiplier && currentMC >= tracker.initialMC * level) {
          targetLevel = level;
        }
      }

      if (targetLevel !== null) {
        const sent = await sendMultiplierReply(tracker, targetLevel, currentMC);
        if (sent) {
          tracker.lastMultiplier = targetLevel;
        }
        await sleep(300);
      }
    }
  } catch (err) {
    console.error('⚠️ Error in checkAllMultipliers:', err.message);
  } finally {
    isCheckingMultipliers = false;
  }
}

// ==========================================
// 7. Dual-Chain Alternating Trending Scanner
// ==========================================
function filterAndRankTrendingPairs(pairsMap) {
  const now = Date.now();

  // Sort ALL returned pairs by newest created first (b.pairCreatedAt - a.pairCreatedAt) BEFORE applying 10m-50m age filter
  const newestPairsFirst = [...pairsMap.values()].sort(
    (a, b) => (b.pairCreatedAt || 0) - (a.pairCreatedAt || 0)
  );

  const qualified = [];

  for (const pair of newestPairsFirst) {
    if (alertedContracts.has(pair.key)) continue;

    const rejectedAt = rejectedCache.get(pair.key);
    if (rejectedAt && now - rejectedAt < REJECT_COOLDOWN_MS) continue;

    if (!pair.pairCreatedAt || pair.marketCapUsd <= 0) continue;

    const ageMinutes = (now - pair.pairCreatedAt) / 60000;
    if (ageMinutes < MIN_AGE_MINUTES || ageMinutes > MAX_AGE_MINUTES) continue;

    if (pair.liquidityUsd < MIN_LIQUIDITY_USD) continue;
    if (pair.buysH1 <= pair.sellsH1 || pair.buysH1 <= 0) continue;

    qualified.push({
      ...pair,
      ageMinutes,
    });
  }

  // Among qualified 10m-50m tokens, pick #1 by highest 1h volume & trend rank
  qualified.sort((a, b) => b.trendRankScore - a.trendRankScore || b.volumeH1 - a.volumeH1);
  return { qualified, newestPairsFirst };
}

async function processChainCycle(chain, profilesData, boostsData) {
  const pairsMap = await fetchTrendingCandidatesForChain(chain, profilesData, boostsData);
  const { qualified, newestPairsFirst } = filterAndRankTrendingPairs(pairsMap);

  if (qualified.length === 0) {
    const newestWithTs = newestPairsFirst.find((p) => p.pairCreatedAt > 0);
    const newestAgeInfo = newestWithTs
      ? `Newest: $${newestWithTs.symbol} (${((Date.now() - newestWithTs.pairCreatedAt) / 60000).toFixed(1)}m)`
      : 'No timestamped pairs';

    console.log(
      `🔎 [${chain.toUpperCase()}] Scanned ${pairsMap.size} pairs: 0 passed 10m-50m filter (${newestAgeInfo}).`
    );
    return false;
  }

  console.log(
    `🎯 [${chain.toUpperCase()}] Found ${qualified.length} trending candidates (10m-50m). Checking #1 safety...`
  );

  for (const candidate of qualified) {
    const safetyInfo =
      chain === 'solana'
        ? await checkSolanaSafetyAndLive(candidate)
        : await checkBscSafetyAndLive(candidate);

    if (!safetyInfo.passed) {
      console.log(`🚫 [${chain.toUpperCase()}] Rejected $${candidate.symbol} (${candidate.address}): ${safetyInfo.reason}`);
      rejectedCache.set(candidate.key, Date.now());
      continue;
    }

    const messageId = await sendTelegramAlert(candidate, safetyInfo);
    if (messageId) {
      const now = Date.now();
      alertedContracts.add(candidate.key);

      if (candidate.marketCapUsd > 0) {
        trackedTokens.set(candidate.key, {
          chain,
          address: candidate.address,
          messageId,
          symbol: candidate.symbol || 'UNKNOWN',
          initialMC: candidate.marketCapUsd,
          initialPriceUsd: candidate.priceUsd,
          alertTime: now,
          lastMultiplier: 1,
        });
      }

      lastAnyAlertTime = now;
      lastAlertChain = chain;

      if (chain === 'solana') {
        solCooldownUntil = now + CHAIN_COOLDOWN_MS;
        console.log('⏸️ Solana cooldown: 20m | Next BSC alert allowed after 10m gap.');
      } else {
        bscCooldownUntil = now + CHAIN_COOLDOWN_MS;
        console.log('⏸️ BSC cooldown: 20m | Next Solana alert allowed after 10m gap.');
      }

      return true;
    }
  }

  return false;
}

async function scanDualChainTrending() {
  if (isScanning) return;
  isScanning = true;

  try {
    const now = Date.now();
    const solEligible = canPostSolana(now);
    const bscEligible = canPostBsc(now);

    if (!solEligible && !bscEligible) {
      const nextGlobalMin = getRemainingMin(lastAnyAlertTime + ALTERNATION_GAP_MS);
      console.log(
        `⏳ Waiting alternation/cooldown (Next alert window in ${nextGlobalMin}m | Sol CD: ${getRemainingMin(solCooldownUntil)}m | BSC CD: ${getRemainingMin(bscCooldownUntil)}m)`
      );
      return;
    }

    // Fetch newest profiles & boosts once per cycle
    const profilesData = await dexScreenerGet(DEXSCREENER_PROFILES_URL);
    const boostsData = await dexScreenerGet(DEXSCREENER_BOOSTS_URL);

    // Strictly alternate priority order
    const chainOrder = lastAlertChain === 'solana' ? ['bsc', 'solana'] : ['solana', 'bsc'];

    for (const chain of chainOrder) {
      if (chain === 'solana' && !canPostSolana()) continue;
      if (chain === 'bsc' && !canPostBsc()) continue;

      const alerted = await processChainCycle(chain, profilesData, boostsData);
      if (alerted) {
        break;
      }
    }
  } catch (err) {
    console.error('⚠️ Error in scanDualChainTrending:', err.message);
  } finally {
    isScanning = false;
  }
}

function startSchedulers() {
  setTimeout(() => {
    scanDualChainTrending();
  }, 4000);

  setInterval(() => {
    scanDualChainTrending();
  }, SCAN_INTERVAL_MS);

  // Stagger multiplier tracker by 45s
  setTimeout(() => {
    checkAllMultipliers();
    setInterval(() => {
      checkAllMultipliers();
    }, MULTIPLIER_INTERVAL_MS);
  }, 45 * 1000);

  console.log('⏱️ Schedulers started: Dual-Chain Scanner (90s) & Multiplier Tracker (90s, staggered)');
}

// ==========================================
// 8. Memory Cleanup (Every 10 Minutes)
// ==========================================
function startMemoryCleanup() {
  setInterval(() => {
    try {
      const now = Date.now();
      let clearedRejects = 0;

      for (const [key, rejectedAt] of rejectedCache.entries()) {
        if (now - rejectedAt > REJECT_COOLDOWN_MS) {
          rejectedCache.delete(key);
          clearedRejects++;
        }
      }

      console.log(
        `🧹 Memory cleanup [Sol WSS: ${solWsReady ? 'ON' : 'OFF'} | BSC WSS: ${bscWsReady ? 'ON' : 'OFF'} | Sol CD: ${getRemainingMin(solCooldownUntil)}m | BSC CD: ${getRemainingMin(bscCooldownUntil)}m]: Cleared ${clearedRejects} cache | Multipliers: ${trackedTokens.size} | Total Alerts: ${alertedContracts.size}`
      );
    } catch (err) {
      console.error('⚠️ Error in memory cleanup:', err.message);
    }
  }, CLEANUP_INTERVAL_MS);
}

// ==========================================
// 9. Process Protection & Keep-Alive HTTP Server (Render)
// ==========================================
process.on('uncaughtException', (err) => {
  console.error('🛡️ Uncaught Exception caught:', err.message);
});

process.on('unhandledRejection', (reason) => {
  console.error('🛡️ Unhandled Rejection caught:', reason);
});

try {
  const server = http.createServer((req, res) => {
    res.writeHead(200, { 'Content-Type': 'application/json' });
    res.end(
      JSON.stringify({
        status: 'ok',
        mode: 'Dual-Chain Backup Sniper (Solana + BSC)',
        solWssConnected: solWsReady,
        bscWssConnected: bscWsReady,
        solLatestSlot,
        bscLatestBlock,
        lastAlertChain,
        nextAlternationGapMin: lastAnyAlertTime > 0 ? getRemainingMin(lastAnyAlertTime + ALTERNATION_GAP_MS) : 0,
        solCooldownRemainingMin: getRemainingMin(solCooldownUntil),
        bscCooldownRemainingMin: getRemainingMin(bscCooldownUntil),
        trackedMultipliers: trackedTokens.size,
        alertedCount: alertedContracts.size,
        uptimeSeconds: Math.floor(process.uptime()),
      })
    );
  });

  server.listen(PORT, () => {
    console.log(`🌐 Keep-alive HTTP server listening on port ${PORT}`);
  });
} catch (err) {
  console.error('⚠️ Unable to start HTTP server:', err.message);
}

// ==========================================
// 10. Start Dual-Chain Bot
// ==========================================
async function startBot() {
  try {
    console.log('🚀 Starting Dual-Chain Backup Sniper (Profiles+Boosts+pumpswap/four | 10m-50m)...');
    startMemoryCleanup();
    connectSolanaWss();
    await connectBscWss();
    startSchedulers();
  } catch (err) {
    console.error('❌ Startup error:', err.message);
  }
}

startBot();
