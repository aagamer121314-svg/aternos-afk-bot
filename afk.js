const mineflayer = require('mineflayer');
const { Vec3 } = require('vec3');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');
const net = require('net');

const DIR = __dirname;
const LOG_DIR = path.join(DIR, 'logs');
if (!fs.existsSync(LOG_DIR)) fs.mkdirSync(LOG_DIR, { recursive: true });
const LOG_FILE = path.join(LOG_DIR, 'afk.log');
const STATE_FILE = path.join(DIR, 'state.json');
// Game me baith ke likhne ke bina command dene ke liye: is file me line likho, bot chalayega.
const CMD_FILE = path.join(DIR, 'cmd.txt');
// Bot jahan jahan ghuma, wahan ke biome + coords yahan yaad rakhega.
const BIOMES_FILE = path.join(DIR, 'biomes.json');
// Bot jo tree dekhe uske coords yaad rakhe, aur world seed bhi save rahe.
const TREES_FILE = path.join(DIR, 'trees.json');
const SEED_FILE = path.join(DIR, 'seed.txt');
// Bot jo village/dungeon/portal jaisi jagah dekhe, unke coords yaad rakhega.
const LANDMARKS_FILE = path.join(DIR, 'landmarks.json');
// Server ka world seed — offline calculation (slime chunks) ke liye.
const DEFAULT_SEED = '-5930708049228607585';
// Dedicated AFK bot: ek jagah shift (crouch) me khada rehta hai, 24/7.
const XP_FARMER = { name: 'XpFarmer', x: 703.697, y: 19, z: 1717.49 };
// Owner gate: XpFarmer sirf tab game me aaye jab AyaanXDeathh online ho, warna bahar rahe.
const OWNER_GATE_NAME = 'AyaanXDeathh';
const OWNER_GATE_NAMES = ['ayaanxdeathh', 'ayaanwarrior0'];
const OWNER_POLL_MS = 15000;

function isOwnerGateName(name) {
  return !!name && OWNER_GATE_NAMES.includes(String(name).toLowerCase());
}

const CONFIG = {
  host: 'LoLSmpReunited.aternos.me',
  port: 24464,
  username: '',
  auth: 'offline',
  version: '1.21.11',
  reconnectDelay: 15000,
  offlineRetryDelay: 30000,
  actionInterval: 45000,
  watchdogTimeout: 120000,
  // Cloud runner (GitHub Actions) 6h job limit se pehle clean exit ke liye.
  maxRuntimeMin: 0,

  // Pro survival + auto kaam (server khali ho to khud grind/mine kare).
  autoMode: true,
  // Join par server starter kit deta hai (stone tools). Agar permission ho to ye kit bhi try karega.
  botKit: 'bot',
  // Gear kho jaye to same naam se reconnect karke fresh starter kit lena (server join par deta hai).
  regearOnDeath: true,

  // 4 bots: AyaanXBot1..4, har 3 ghante naam rotate hota hai aur bot naye naam se reconnect karta hai.
  botCount: 4,
  botNames: [],
  rotationIntervalMs: 3 * 60 * 60 * 1000,
  rotationReconnectDelay: 4000,

  chatCooldownMs: 1200,
  maxReplyLength: 220,
  aiTimeoutMs: 12000,
  // Ye models is key pe tested hain (free tier pe available). Purane 2.5 models naye keys pe 404 dete hain.
  geminiModels: ['gemini-3.1-flash-lite', 'gemini-flash-lite-latest', 'gemini-3.5-flash-lite', 'gemini-3.5-flash'],
  geminiKeyPaths: [
    path.join(DIR, 'gemini_key.txt'),
    'C:\\Users\\aagam\\opencode-voice\\gemini_key.txt',
    'C:\\Users\\aagam\\Documents\\JarvisXDeath\\gemini_key.txt',
    'C:\\Users\\aagam\\OneDrive\\Documents\\JarvisXDeath\\gemini_key.txt',
  ],
};

// Cloud hosting (Render/Oracle/etc.) ke liye env overrides. Local par kuch nahi badalta.
if (process.env.MC_HOST) CONFIG.host = process.env.MC_HOST.trim();
if (process.env.MC_PORT) CONFIG.port = Number(process.env.MC_PORT) || CONFIG.port;
if (process.env.MC_AUTH) CONFIG.auth = process.env.MC_AUTH.trim();
if (process.env.MC_VERSION) CONFIG.version = process.env.MC_VERSION.trim();
if (process.env.MAX_RUNTIME_MIN) CONFIG.maxRuntimeMin = Number(process.env.MAX_RUNTIME_MIN) || 0;
if (process.env.AUTO_MODE === '0' || process.env.AUTO_MODE === 'false') CONFIG.autoMode = false;
if (process.env.BOT_KIT) CONFIG.botKit = process.env.BOT_KIT.trim();
if (process.env.REGEAR_ON_DEATH === '0') CONFIG.regearOnDeath = false;
if (process.env.BOT_NAMES) {
  const names = process.env.BOT_NAMES.split(',').map((s) => s.trim()).filter(isValidBotName);
  if (names.length) CONFIG.botNames = names;
}

// Bot names fixed hain: AyaanXBot1..4. Har 3 ghante inhi 4 ke beech naam rotate hota hai.
const FIXED_BOT_NAMES = ['AyaanXBot1', 'AyaanXBot2', 'AyaanXBot3', 'AyaanXBot4'];

// Owner ke naam kabhi bot name na banein.
const RESERVED_NAMES = ['ayaanxdeathh', 'ayaanwarrior0'];

function isValidBotName(name) {
  return typeof name === 'string' && /^[A-Za-z0-9_]{3,16}$/.test(name);
}

let bot = null;
let reconnectTimer = null;
let actionTimer = null;
let watchdogTimer = null;
let rotationTimer = null;
let lastTick = Date.now();
let connecting = false;
let rotating = false;
let rotationIndex = 0;
let rotationDueAt = 0;
let savedRotationDueAt = 0;
let pathfinderLib = null;
let pathfinderReady = false;
let currentTask = null;
let lastSendAt = 0;
let sendChain = Promise.resolve();
let aiBusy = false;
let GEMINI_KEY = null;
let geminiCooldownUntil = 0;

let grindMode = null;
let grindAnchor = null;
let grindRadius = 24;
let grindTimer = null;
let grindBusy = false;
let grindGen = 0;
let grindAuto = false;
const grindBlacklist = new Map();
const grindStats = { kills: 0, mined: 0, harvested: 0, dug: 0 };
let moveTimer = null;
let cmdFileTimer = null;
let moveSample = { key: '', at: 0, stuck: 0 };
let airSince = 0;
const treeBlacklist = new Map();

// Server/client position desync: snow layer ki height client se match na ho to
// Paper bot ko har tick wapas teleport karta rehta hai (bot ek jagah jam jata
// hai). Aise spot ko kuch der avoid karo aur chunk reload karwao.
const desyncSpots = [];
let desyncTpTimes = [];
let desyncLastY = null;
let desyncEscaping = false;
let lastDesyncEscapeAt = 0;
let lastHomeUsed = null;
let lastHomePos = null;
const homeCooldown = new Map();

function markDesyncSpot(pos) {
  if (!pos) return;
  desyncSpots.push({ x: pos.x, y: pos.y, z: pos.z, at: Date.now() });
  while (desyncSpots.length > 20) desyncSpots.shift();
}

function nearDesyncSpot(pos) {
  if (!pos) return false;
  const now = Date.now();
  for (const s of desyncSpots) {
    if (now - s.at > 600000) continue;
    if (Math.hypot(pos.x - s.x, pos.z - s.z) <= 3) return true;
  }
  return false;
}

function isTreeBlacklisted(pos) {
  const key = `${pos.x},${pos.y},${pos.z}`;
  const at = treeBlacklist.get(key);
  if (!at) {
    return nearDesyncSpot(pos);
  }
  if (Date.now() - at > 120000) {
    treeBlacklist.delete(key);
    return nearDesyncSpot(pos);
  }
  return true;
}

function blacklistTree(pos) {
  treeBlacklist.set(`${pos.x},${pos.y},${pos.z}`, Date.now());
  if (treeBlacklist.size > 100) {
    const now = Date.now();
    for (const [k, t] of treeBlacklist) if (now - t > 180000) treeBlacklist.delete(k);
  }
}

let woodBusy = false;
let woodGen = 0;
let woodReq = null; // { want, recipient, mined, startedAt, done } — progress reply ke liye
let exploreBusy = false;
let exploreGen = 0;
let biomes = {};
let biomesLoaded = false;
let trees = {};
let treesLoaded = false;
let lastTreeScanAt = 0;
let xpFarmerOn = false;
let ownerWatchTimer = null;
let ownerJoinedAt = 0;
let ownerPollBusy = false;
let ownerLastLogAt = 0;
let mcPingLib = null;
let xpFarmerGen = 0;
let xpHomeReady = false;      // spot par /sethome ho chuka hai
let xpHomeAskedAt = 0;
let xpHomeSetAt = 0;
let xpHomeFailedAt = 0;
let farmerAttackAt = 0;
let lastServerTeleportAt = 0;

// ===== Build protection: player ke banaye/rakhe blocks kabhi na toote =====
const protectedBlocks = new Set();
const protectedAreas = [];
const BUILD_BLOCK_RE = new RegExp(
  [
    '_planks$', '_stairs$', '_slab$', '_fence$', '_fence_gate$', '_door$', '_trapdoor$', '_wall$',
    '_bricks?$', '_bricks_', '_tiles$', '^polished_', '^chiseled_', '^cut_', '^smooth_',
    '^glass$', '^glass_pane$', '^tinted_glass$', '_stained_glass', '^wool$', '_wool$',
    '_concrete$', '_concrete_powder$', '_terracotta$', '_glazed_terracotta$', '_carpet$',
    '^bricks$', '^mossy_', '^cobblestone$', '^cobblestone_',
    '^bookshelf$', '^crafting_table$', '^furnace$', '^blast_furnace$', '^smoker$',
    '^chest$', '^trapped_chest$', '^barrel$', '^ender_chest$',
    '^torch$', '^wall_torch$', '^lantern$', '^soul_lantern$',
    '^anvil$', '^chipped_anvil$', '^damaged_anvil$', '^enchanting_table$', '^beacon$',
    '^iron_bars$', '^chain$', '^ladder$', '^rail$', '^powered_rail$', '^detector_rail$', '^activator_rail$',
    '^quartz', '^purpur', '^prismarine', '^dark_prismarine$', '^sea_lantern$', '^glowstone$', '^shroomlight$',
    '^copper_', '^oxidized_', '^weathered_', '^exposed_', '^redstone_', '^repeater$', '^comparator$',
    '^observer$', '^piston$', '^sticky_piston$', '^hopper$', '^dropper$', '^dispenser$',
    '^note_block$', '^jukebox$', '^target$', '^daylight_detector$', '^scaffolding$',
    '^stonecutter$', '^smithing_table$', '^cartography_table$', '^fletching_table$', '^loom$',
    '^composter$', '^lectern$', '^brewing_stand$', '^cauldron$', '^water_cauldron$', '^lava_cauldron$',
    '^powder_snow_cauldron$', '^bed$', '_bed$', '_sign$', '_banner$', '_head$', '_skull$',
  ].join('|'),
  'i'
);

function isBuildBlockName(name) {
  return !!name && BUILD_BLOCK_RE.test(name);
}

function posKey(p) {
  return `${Math.floor(p.x)},${Math.floor(p.y)},${Math.floor(p.z)}`;
}

function protectArea(x, y, z, rx = 12, ry = 8, rz = 12, label = '', permanent = false) {
  const key = `${label}:${Math.floor(x)},${Math.floor(y)},${Math.floor(z)}`;
  if (protectedAreas.some((a) => a.key === key)) return;
  protectedAreas.push({
    key,
    permanent,
    minX: Math.floor(x - rx), maxX: Math.floor(x + rx),
    minY: Math.floor(y - ry), maxY: Math.floor(y + ry),
    minZ: Math.floor(z - rz), maxZ: Math.floor(z + rz),
    label,
  });
  // Purani temporary areas nikaalo, permanent (xp farm) kabhi na hato.
  while (protectedAreas.length > 40) {
    const idx = protectedAreas.findIndex((a) => !a.permanent);
    if (idx === -1) break;
    protectedAreas.splice(idx, 1);
  }
}

function isProtectedPos(p) {
  if (!p) return false;
  if (protectedBlocks.has(posKey(p))) return true;
  for (const a of protectedAreas) {
    if (p.x >= a.minX && p.x <= a.maxX && p.y >= a.minY && p.y <= a.maxY && p.z >= a.minZ && p.z <= a.maxZ) return true;
  }
  return false;
}

// Purane builds bhi pehchano: chest/bed/crafting table ke aas-paas base hota hai.
// Wahan 10 block radius tak kuch na tode — chahe block natural dikhe.
let baseScanTimer = null;

function scanForBases() {
  if (!bot || !bot.entity || !bot.registry) return;
  try {
    const ids = [];
    for (const [name, def] of Object.entries(bot.registry.blocksByName || {})) {
      if (!def) continue;
      if (/^(chest|trapped_chest|barrel|ender_chest|furnace|blast_furnace|smoker|crafting_table|enchanting_table|anvil|chipped_anvil|damaged_anvil|beacon|lectern|brewing_stand|stonecutter|smithing_table|cartography_table|fletching_table|loom|composter)$/.test(name) || /_bed$/.test(name) || /_sign$/.test(name)) {
        ids.push(def.id);
      }
    }
    if (!ids.length) return;
    const found = bot.findBlocks({ matching: ids, maxDistance: 20, count: 12 });
    let added = 0;
    for (const p of found) {
      const b = bot.blockAt(p);
      if (!b) continue;
      protectArea(p.x, p.y, p.z, 10, 6, 10, 'base:' + b.name);
      added++;
    }
    if (added) log(`build protection: ${added} base markers ke aas-paas build safe`);
  } catch (e) {}
}

function startBuildProtector() {
  if (!bot || bot._buildProtectorStarted) return;
  bot._buildProtectorStarted = true;
  // XP farm ka area hamesha protected (owner ka build hai).
  protectArea(XP_FARMER.x, XP_FARMER.y, XP_FARMER.z, 14, 12, 14, 'xp-farm', true);
  bot.on('blockUpdate', (oldBlock, newBlock) => {
    try {
      if (!oldBlock || !newBlock) return;
      if (newBlock.name === oldBlock.name) return;
      if (!newBlock.position) return;
      if (/^(air|cave_air|void_air|water|flowing_water|lava|flowing_lava|fire|soul_fire)$/i.test(newBlock.name)) return;
      if (!isBuildBlockName(newBlock.name) && /^(air|cave_air|void_air|water|flowing_water|lava|flowing_lava|fire|soul_fire|snow|snow_layer|ice|frosted_ice|.*_leaves|.*_sapling|short_grass|tall_grass|fern|large_fern|dead_bush|vine|glow_lichen|seagrass|tall_seagrass|kelp|wheat|carrots|potatoes|beetroots|.*_stem|sweet_berry_bush|bamboo|sugar_cane|cactus|.*_flower|dandelion|poppy|blue_orchid|allium|azure_bluet|oxeye_daisy|cornflower|lily_of_the_valley|wither_rose|torchflower|pink_petals|spore_blossom|big_dripleaf|small_dripleaf|cave_vines|.*_coral|.*_coral_fan|sea_pickle|.*_mushroom|brown_mushroom_block|red_mushroom_block|sculk|sculk_vein|sculk_sensor|sculk_catalyst|sculk_shrieker|amethyst_cluster|.*_bud|pointed_dripstone|dripstone_block)$/i.test(newBlock.name)) {
        return;
      }
      // Sirf tab record karo jab koi asli player paas me ho (bot khud place kare to nahi).
      const byPlayer = Object.values(bot.players || {}).some((pl) => {
        if (!pl || !pl.username || pl.username === bot.username) return false;
        const e = pl.entity;
        return e && e.position && e.position.distanceTo(newBlock.position) < 10;
      });
      if (!byPlayer) return;
      protectedBlocks.add(posKey(newBlock.position));
      if (protectedBlocks.size > 4000) {
        const first = protectedBlocks.values().next().value;
        if (first) protectedBlocks.delete(first);
      }
    } catch (e) {}
  });
  log(`build protection ON: ${protectedAreas.length} area, player-placed blocks protected`);
  if (baseScanTimer) { try { clearInterval(baseScanTimer); } catch (e) {} }
  setTimeout(() => scanForBases(), 5000);
  baseScanTimer = setInterval(() => scanForBases(), 90000);
}


// Pro survival state
let worldSeed = '';
let landmarks = {};
let landmarksLoaded = false;
let lastLandmarkScanAt = 0;
let deathHistory = [];
let gearBusy = false;
let gearGen = 0;
let gearRejoinCount = 0;
let regearPending = false;
let regearTriedAt = 0;
let lastGearAttemptAt = 0;
let fightActive = false;
let lastFleeAt = 0;
let lastFoodHuntAt = 0;
let lastHomeSafeAt = 0;
let autoWorkTimer = null;
let autoWorkKind = null;
let autoWorkUntil = 0;
let lastAutoWorkAt = 0;
let autoWorkCooldownUntil = 0;
let lastBridgeAt = 0;
let lastVoidWarpAt = 0;
let spawnGraceUntil = 0;

let combatTimer = null;
let fightToken = 0;
let lastAttackAt = 0;
let lastEatAt = 0;
let lastArmorAt = 0;
let lastAutoDefendAt = 0;
let eating = false;

const aiQueue = [];
const chatHistory = [];
const lastReplyAt = new Map();
const seenMessages = new Map();
const spamTracker = new Map();

function ts() {
  return new Date().toISOString().replace('T', ' ').slice(0, 19);
}

function log(...args) {
  const line = `[${ts()}] ${args.join(' ')}`;
  console.log(line);
  try {
    if (fs.existsSync(LOG_FILE) && fs.statSync(LOG_FILE).size > 5 * 1024 * 1024) {
      fs.renameSync(LOG_FILE, path.join(LOG_DIR, `afk-${Date.now()}.log`));
    }
    fs.appendFileSync(LOG_FILE, line + '\n');
  } catch (e) {}
}

function sleep(ms) {
  return new Promise((resolve) => setTimeout(resolve, ms));
}

// prismarine-physics snow layer ki pehli state ko "empty" collision deta hai.
// Isse client bot snow par 0.125 neeche rehta hai aur Paper use "moved wrongly"
// bol kar har tick wapas kheenchta hai. Collision shapes ko sahi kar do.
function patchSnowCollision() {
  if (!bot || !bot.registry) return 0;
  try {
    const reg = bot.registry;
    const snow = reg.blocksByName && reg.blocksByName.snow;
    if (!snow) return 0;
    for (let i = 0; i < 8; i++) {
      const st = reg.blocksByStateId[snow.minStateId + i];
      if (!st) continue;
      if (!st.stateShapes) st.stateShapes = [];
      st.stateShapes[i] = [[0, 0, 0, 1, (i + 1) / 8, 1]];
    }
    return 8;
  } catch (e) {
    return 0;
  }
}

function clip(text, n) {
  const s = String(text == null ? '' : text);
  return s.length > n ? s.slice(0, Math.max(0, n - 3)) + '...' : s;
}

function botName() {
  return (bot && bot.username) || CONFIG.username;
}

function loadState() {
  let s = null;
  try {
    if (fs.existsSync(STATE_FILE)) s = JSON.parse(fs.readFileSync(STATE_FILE, 'utf8'));
  } catch (e) {
    log('state load error:', e.message);
  }

  if (s && typeof s === 'object') {
    if (Number.isFinite(s.rotationDueAt)) savedRotationDueAt = s.rotationDueAt;
    if (s.xpFarmer === true) xpFarmerOn = true;
    if (s.xpHomeReady === true) xpHomeReady = true;
    if (s.grind && ['mobs', 'mine', 'farm'].includes(s.grind.mode)) {
      grindMode = s.grind.mode;
      grindRadius = Number(s.grind.radius) || 24;
      grindAuto = !!s.grind.auto;
      if ([s.grind.x, s.grind.y, s.grind.z].every(Number.isFinite)) {
        grindAnchor = new Vec3(s.grind.x, s.grind.y, s.grind.z);
      }
    }
  }

  // Names fixed hain (AyaanXBot1..4); saved state me kuch aur ho to override.
  // Cloud par BOT_NAMES env se alag names diye ja sakte hain.
  if (!process.env.BOT_NAMES) CONFIG.botNames = FIXED_BOT_NAMES.slice(0, CONFIG.botCount);
  const namesChanged = !s || !Array.isArray(s.botNames) || s.botNames.join('|') !== CONFIG.botNames.join('|');

  if (s && isValidBotName(s.username) && CONFIG.botNames.includes(s.username)) {
    CONFIG.username = s.username;
  } else {
    CONFIG.username = CONFIG.botNames[0];
  }

  // Xp farmer mode on hai to usi naam se connect hoga.
  if (xpFarmerOn) CONFIG.username = XP_FARMER.name;
  rotationIndex = Math.max(0, CONFIG.botNames.indexOf(CONFIG.username));
  if (namesChanged) {
    log(`bot names fixed: ${CONFIG.botNames.join(', ')}`);
    saveState();
  }
}

function saveState() {
  try {
    fs.writeFileSync(STATE_FILE, JSON.stringify({
      username: CONFIG.username,
      botNames: CONFIG.botNames,
      xpFarmer: xpFarmerOn,
      xpHomeReady,
      rotationDueAt: rotationDueAt || savedRotationDueAt || 0,
      grind: grindMode ? {
        mode: grindMode,
        x: grindAnchor ? grindAnchor.x : null,
        y: grindAnchor ? grindAnchor.y : null,
        z: grindAnchor ? grindAnchor.z : null,
        radius: grindRadius,
        auto: grindAuto,
      } : null,
    }, null, 2));
  } catch (e) {
    log('state save error:', e.message);
  }
}

function loadGeminiKey() {
  const envKey = (process.env.GEMINI_API_KEY || '').trim();
  if (envKey) return envKey;
  for (const p of CONFIG.geminiKeyPaths) {
    try {
      if (!fs.existsSync(p)) continue;
      const key = fs.readFileSync(p, 'utf8').trim();
      if (key && key.length > 20) return key;
    } catch (e) {}
  }
  return null;
}

function clearTimers() {
  if (actionTimer) { clearInterval(actionTimer); actionTimer = null; }
  if (watchdogTimer) { clearInterval(watchdogTimer); watchdogTimer = null; }
  if (combatTimer) { clearInterval(combatTimer); combatTimer = null; }
  if (moveTimer) { clearInterval(moveTimer); moveTimer = null; }
  if (cmdFileTimer) { clearInterval(cmdFileTimer); cmdFileTimer = null; }
  if (autoWorkTimer) { clearInterval(autoWorkTimer); autoWorkTimer = null; }
}

function clearRotationTimer() {
  if (rotationTimer) { clearTimeout(rotationTimer); rotationTimer = null; }
}

function scheduleReconnect(delay, reason) {
  if (reconnectTimer) return;
  log(`Reconnect in ${Math.round(delay / 1000)}s (${reason})`);
  reconnectTimer = setTimeout(() => {
    reconnectTimer = null;
    connectIfOwnerOnline();
  }, delay);
}

const recentReplies = [];

// Same reply baar baar na jaye — thoda variety rakho.
function pickReply(list) {
  const fresh = list.filter((r) => !recentReplies.includes(r));
  const pool = fresh.length ? fresh : list;
  const chosen = pool[Math.floor(Math.random() * pool.length)];
  recentReplies.push(chosen);
  while (recentReplies.length > 10) recentReplies.shift();
  return chosen;
}

function makeReply(name, m) {
  const players = bot && bot.players
    ? Object.keys(bot.players).filter((n) => n !== bot.username).length
    : 0;

  if (/^(hi|hello|hey|yo|salam|assalam|namaste|hii|hlo)\b/.test(m)) {
    return `Hello ${name}! Main ${botName()} hoon, server 24/7 online rakh raha hoon 😄`;
  }
  if (/kya haal|kaise ho|how are you|kya chal/.test(m)) {
    return `Sab badhiya ${name}! Tum batao, server online hai 😎`;
  }
  if (/kitne (log|players)|players online|online kitne/.test(m)) {
    return `Abhi ${players} players online hain.`;
  }
  if (/aaja|aa ja|come|idhar aao|yahan aao|paas aao/.test(m)) {
    return `Aa raha hoon ${name}, thoda ruko!`;
  }
  if (/follow|mere piche|mere peeche/.test(m)) {
    return `Theek hai ${name}, tumhare piche aa raha hoon.`;
  }
  if (/\bstop\b|ruko|ruk jao|band karo/.test(m)) {
    return `Ok ${name}, ruk gaya.`;
  }
  if (/jump|kood|uchhal/.test(m)) {
    return `Jump! ${name} 😄`;
  }
  if (/\b(wood|lakdi|lakar|tree|ped|pedh)\b/.test(m)) {
    return `Theek hai ${name}, tree tod ke wood la raha hoon.`;
  }
  if (/\b(pvp|1v1|duel|fight)\b/.test(m)) {
    return `PvP mode on ${name}! Target bolo: "pvp <player>".`;
  }
  if (/\bgrind\b/.test(m)) {
    return `Theek hai ${name}, grind mode chalu kar raha hoon.`;
  }
  if (/\bhome\b|ghar/.test(m)) {
    return `Homes ke liye /sethome 1, /sethome 2, /sethome 3 aur /home 1, /home 2, /home 3 use karo.`;
  }
  if (/\bspawn\b/.test(m)) {
    return `Spawn par jaane ke liye /spawn use karo.`;
  }
  if (/server|online|band|off|24/.test(m)) {
    return `Server online hai ${name}, main 24/7 dhyan rakhta hoon 😎`;
  }
  if (/bye|good night|gn\b/.test(m)) {
    return pickReply([
      `Bye ${name}! Server chalu rahega.`,
      `Chalo milte hain ${name}, main online hi hoon 😎`,
    ]);
  }
  if (/help|madad|commands/.test(m)) {
    return `Grind: "grind mobs|mine|farm". Wood: "wood la do". PvP: "pvp <naam>". Homes: /sethome 1, /home 1.`;
  }
  if (/kya kar raha|what are you doing|busy|kaam kya/.test(m)) {
    if (grindMode) {
      return `Abhi ${grindMode} grind chal raha hai ${name} — fights ${grindStats.kills}, mined ${grindStats.mined}, crops ${grindStats.harvested}.`;
    }
    return currentTask
      ? `Abhi ${currentTask.type} kar raha hoon ${name}.`
      : `Main yahin AFK hoon ${name}, server online hai.`;
  }
  if (/gear|hathiyar|\bkit\b/.test(m)) {
    return `Gear check kar raha hoon ${name} — weapon, pickaxe aur armor sambhalta hoon.`;
  }
  if (/slime/.test(m)) {
    return `Seed se nearest slime chunk nikal raha hoon ${name}, ek second.`;
  }
  if (/landmark|village|dungeon|jagah yaad/.test(m)) {
    return `Jo village/dungeon/portal yaad hain, unke coords bata raha hoon ${name}.`;
  }
  if (/kahan|where|location|coords/.test(m)) {
    return `Apni location aur biome bata raha hoon ${name}.`;
  }
  if (/\bauto\b/.test(m)) {
    return `Auto mode ${CONFIG.autoMode ? 'on hai' : 'off hai'} ${name} — server khali ho to khud grind/mine karta hoon.`;
  }
  if (/safe|chhup|bachao|shelter/.test(m)) {
    return `Theek hai ${name}, safe jagah/ghar ja raha hoon.`;
  }
  if (/noob|faltu|bekar|useless|bakwas|nub|bot hai kya/.test(m)) {
    return pickReply([
      `Noob? ${name}, main 24/7 online rehta hoon — tum aate ho tabhi dikhta hoon 😏`,
      `Bolne me sab pro hote hain ${name}, 1v1 kar le 😎`,
      `Theek hai ${name}, server online rakhna bhi koi kaam hota hai 😤`,
    ]);
  }
  if (/\bop\b|\bpro\b|mast|badhiya|gg|legend|best|nice/.test(m)) {
    return pickReply([
      `Thanks ${name}! Pro kaam pro hi hota hai 😎`,
      `GG ${name}! Grind chalu hai, tension mat lo.`,
      `Arre ${name}, tareef mat karo — kaam karne do 😄`,
    ]);
  }
  if (/joke|hasao|funny|majak|mazak/.test(m)) {
    return pickReply([
      `Creeper ne player se kaha: "tu phat ja" 😂`,
      `Mera favourite block? Bedrock — main kabhi hilta nahi 😎`,
      `Grind itna kiya ${name} ki pickaxe ne resignation de di.`,
    ]);
  }
  if (/bhookh|food|eat|hungry|khana/.test(m)) {
    return `Mera food ${bot && typeof bot.food === 'number' ? bot.food : '?'}/20 hai ${name}, bhookh lagi to khud kha lunga.`;
  }
  if (/health|\bhp\b|damage|mar gaya/.test(m)) {
    return `Abhi HP ${bot && typeof bot.health === 'number' ? Math.round(bot.health) : '?'}/20 hai ${name}.`;
  }
  if (/\?$/.test(m)) {
    return pickReply([
      `Hmm ${name}, main AFK bot hoon — par server online hai 😄`,
      `Achha sawaal ${name}, par pehle batao kya karna hai?`,
      `Pata hai ${name}, main bas grind aur guard karta hoon 😎`,
    ]);
  }

  return pickReply([
    `Haan ${name}, bolo!`,
    `Main yahin hoon, server online hai 😎`,
    `Samajh gaya ${name}!`,
    `Ok bhai, tension mat lo — server chalu hai.`,
    `Bolo ${name}, kya karna hai?`,
    `Sun raha hoon ${name}, batao.`,
  ]);
}

function rememberChat(name, message) {
  chatHistory.push({ name, message, at: Date.now() });
  while (chatHistory.length > 12) chatHistory.shift();
}

function isSpam(name, now) {
  let rec = spamTracker.get(name);
  if (!rec) {
    rec = { times: [], mutedUntil: 0 };
    spamTracker.set(name, rec);
  }
  if (rec.mutedUntil > now) return true;
  rec.times = rec.times.filter((t) => now - t < 8000);
  rec.times.push(now);
  if (rec.times.length > 7) {
    rec.mutedUntil = now + 20000;
    log(`spam guard: ${name} muted for 20s`);
    return true;
  }
  return false;
}

function parseStayOrder(lower) {
  // "stay 1 more hour", "1 ghanta aur ruko", "2 ghante ruko", "stay one hour"
  if (!/\bstay\b|\bruk|\bwait\b|\bghant/.test(lower)) return null;
  if (!/\b(hour|hours|hr|hrs|ghant|ghanta|ghante)\b/.test(lower)) return null;

  const wordNums = { one: 1, two: 2, three: 3, four: 4, five: 5, six: 6, seven: 7, eight: 8, nine: 9, ten: 10 };
  let hours = null;

  const m = lower.match(/(\d+(?:\.\d+)?)\s*(?:more\s*)?(?:hour|hours|hr|hrs|ghant[ae]?)/);
  if (m) hours = parseFloat(m[1]);

  if (!hours) {
    const w = lower.match(/\b(one|two|three|four|five|six|seven|eight|nine|ten)\s+(?:more\s+)?(?:hour|hours)/);
    if (w) hours = wordNums[w[1]];
  }

  if (!hours && /\bstay\b/.test(lower) && /more|aur/.test(lower)) hours = 1;
  if (!hours || !Number.isFinite(hours) || hours <= 0) return null;
  return { hours: Math.min(hours, 24) };
}

function formatHours(hours) {
  return hours === 1 ? '1 ghanta' : `${hours} ghante`;
}

function nextBotName() {
  rotationIndex = (rotationIndex + 1) % CONFIG.botNames.length;
  return CONFIG.botNames[rotationIndex];
}

function nextBotNamePreview() {
  return CONFIG.botNames[(rotationIndex + 1) % CONFIG.botNames.length];
}

function scheduleRotation() {
  clearRotationTimer();
  if (!CONFIG.rotationIntervalMs || CONFIG.botNames.length < 2) return;

  const now = Date.now();
  const due = savedRotationDueAt || rotationDueAt;
  let delay;
  if (due > now) delay = due - now;
  else if (due > 0) delay = 10000;
  else delay = CONFIG.rotationIntervalMs;

  savedRotationDueAt = 0;
  rotationDueAt = now + delay;
  rotationTimer = setTimeout(() => rotateBot('timer'), delay);
  saveState();

  const mins = Math.max(1, Math.round(delay / 60000));
  log(`rotation scheduled in ${mins} min (next: ${nextBotNamePreview()})`);
}

function postponeRotation(hours, byName, isWhisper) {
  const ms = Math.max(0.05, Math.min(24, hours)) * 60 * 60 * 1000;
  clearRotationTimer();
  rotationDueAt = Date.now() + ms;
  savedRotationDueAt = 0;
  rotationTimer = setTimeout(() => rotateBot('stay-order'), ms);
  saveState();

  const when = new Date(rotationDueAt).toLocaleTimeString('en-IN', { hour: '2-digit', minute: '2-digit' });
  const msg = `Theek hai ${byName}, ${formatHours(hours)} aur ruk raha hoon. Rotation ${when} baje hoga.`;
  log(`rotation postponed by ${byName} for ${hours}h (due ${when})`);
  queueChat(msg, isWhisper ? byName : null);
}

function rotateBot(reason) {
  clearRotationTimer();

  if (!bot || !bot.entity) {
    CONFIG.username = nextBotName();
    rotationDueAt = 0;
    savedRotationDueAt = 0;
    saveState();
    log(`rotation (${reason}) while offline -> next bot ${CONFIG.username}`);
    return;
  }

  const oldName = bot.username;
  const newName = nextBotName();
  CONFIG.username = newName;
  rotationDueAt = 0;
  savedRotationDueAt = 0;
  rotating = true;
  currentTask = null;
  clearGrindTimer();
  grindBusy = false;
  woodGen++;
  woodBusy = false;
  saveState();

  try { if (bot.pathfinder) bot.pathfinder.setGoal(null); } catch (e) {}
  log(`rotation (${reason}): ${oldName} -> ${newName}`);

  try {
    bot.quit('rotation');
  } catch (e) {
    log('rotation quit error:', e.message);
  }

  // Agar 'end' event na aaye to fallback reconnect.
  setTimeout(() => {
    if (!bot || !bot.entity) {
      rotating = false;
      if (!reconnectTimer) scheduleReconnect(CONFIG.rotationReconnectDelay, 'rotation fallback');
    }
  }, 6000);
}

function sanitizeReply(text) {
  if (typeof text !== 'string') return null;
  let s = text
    .replace(/```[\s\S]*?```/g, ' ')
    .replace(/§./g, '')
    .replace(/[\u0000-\u001f\u007f]/g, ' ')
    .replace(/\s+/g, ' ')
    .trim();
  if (!s) return null;
  if (s.length > CONFIG.maxReplyLength) s = s.slice(0, CONFIG.maxReplyLength - 3) + '...';
  return s;
}

function queueChat(text, whisperTo) {
  const msg = sanitizeReply(text);
  if (!msg) return Promise.resolve();

  sendChain = sendChain.then(async () => {
    const wait = Math.max(0, 900 - (Date.now() - lastSendAt));
    if (wait) await sleep(wait);
    if (!bot || !bot.entity) return;
    try {
      if (whisperTo) bot.whisper(whisperTo, msg);
      else bot.chat(msg);
      lastSendAt = Date.now();
    } catch (e) {
      log('send error:', e.message);
    }
  }).catch((e) => log('send chain error:', e.message));

  return sendChain;
}

function parseAIJson(text) {
  if (typeof text !== 'string') return null;
  let t = text.trim();
  t = t.replace(/^```(?:json)?\s*/i, '').replace(/```\s*$/i, '').trim();
  const first = t.indexOf('{');
  const last = t.lastIndexOf('}');
  if (first >= 0 && last > first) t = t.slice(first, last + 1);
  try {
    const obj = JSON.parse(t);
    return obj && typeof obj === 'object' ? obj : null;
  } catch (e) {
    return null;
  }
}

function buildSystemPrompt() {
  return `You are ${botName()}, a pro Minecraft SMP player and 24/7 AFK helper on "LoLSmpReunited".
Owner: AyaanXDeathh (alt AyaanWarrior0). Owner ki baat maan lo, baaki players se chill rehna.
Personality: confident pro gamer, chill, witty, helpful. Trash talk ka reply light banter me do, kabhi gaali nahi.
Always reply in short Roman Hinglish (Hindi written in English letters), casual dosti wali tone. Max 150 characters.
Never use Hindi script, markdown, or code fences. Max 1 emoji.
Har reply fresh ho — apni pichli line repeat mat karo. Player ke tone me reply karo (joke pe joke, serious pe serious).

You also understand the player's task and choose exactly one action.
Return ONLY a valid JSON object:
{"reply":"...","action":"none","args":{}}

Allowed actions:
- none: just chat, no task
- come: walk to the player who is talking
- follow: follow the player who is talking
- stop: stop moving/following
- jump: jump once
- say: say text in chat, args {"text":"..."}
- goto: walk to coordinates or a player, args {"x":0,"y":64,"z":0} or {"player":"name"}
- mine: mine the nearest block, args {"block":"oak_log"}
- collect: pick up nearby dropped items
- drop: drop one item, args {"item":"..."} (item "wood" => saare logs drop karo)
- guard: stay and guard the current spot
- home: use /home, args {"name":"1"} optional
- spawn: use /spawn
- sethome: set home, args {"name":"1"} optional
- eat: eat food if hungry
- attack: attack the nearest hostile mob
- pvp: fight a specific player in melee, args {"target":"playerName"}
- grind: keep grinding continuously, args {"mode":"mobs|mine|farm","x":0,"y":64,"z":0,"radius":24}
- wood: chop trees and bring logs to the player, args {"count":16,"craft":true}
- tunnel: mine a straight corridor of given width/height, args {"width":3,"height":3,"count":64}
- roommine: dig out a room near the bot, args {"size":5,"height":3}
- deposit: put carried items into the nearest chest
- status: report health, food and position
- inventory: list carried items
- surface: get out of a cave/hole back up to the surface
- explore: walk around to discover new biomes, args {"minutes":5}
- biomes: list biomes already discovered with coordinates
- trees: list remembered tree coordinates
- seed: save/read the world seed, args {"value":"-5930708049228607585"}
- slime: nearest slime chunk coordinates (seed se offline calculate)
- landmarks: list remembered villages/dungeons/portals with coordinates
- where: current biome + coordinates + nearest landmark
- gear: check weapon/pickaxe/armor, aur missing ho to khud recover karo
- auto: server khali hone par khud grind/mine on/off, args {"on":true}
- safehome: ghar/homes par safe jao (spawn camp ya low HP me)
- xpfarmer: dedicated AFK bot XpFarmer ko 703,19,1717 pe shift (crouch) me khada rakhta hai 24/7
- xpfarmerstop: xp farmer band karke normal bot pe wapas
- stay: postpone the 3-hour bot rotation, args {"hours":1}

Rules:
- If the player is just chatting, use action "none".
- "aaja", "come", "idhar aao" => come.
- "mere piche", "follow" => follow.
- "ruko", "stop", "band" => stop.
- "kood", "jump" => jump.
- "ghar", "home" => home.
- "spawn" => spawn.
- "grind", "grind karte raho", "farm karo" => grind. Default mode mobs; "grind mine" => mine; "grind farm" => farm.
- "tree tod", "wood la", "lakdi lao", "chop" => wood. If no axe, craft one; if the player drops an axe, pick it up and use it.
- "mine 3x3", "tunnel" => tunnel. "boxmine", "mine room 5", "kamra khodo" => roommine. "mine fast" => grind mine.
- "chest me rakho", "deposit" => deposit. "status" => status. "inventory", "bag" => inventory.
- "gear", "kit", "hathiyar" => gear. "slime" => slime. "kahan hai", "location" => where.
- "auto off" => auto with on false. "safe ho jao", "chhup jao", "bachao" => safehome.
- "stay 1 more hour", "1 ghanta ruko" => stay with hours.
- Agar koi player spawn par baar-baar maar raha ho, ya mob creeper/warden paas ho, to fight mat karo — safehome/flee choose karo.
- Only choose mine/drop/goto/attack if the player clearly asks.
- Do not invent coordinates or players.
- Keep reply under 150 characters. Agar task possible nahi hai (player dikh nahi raha, item nahi hai) to reply me saaf bata do.
- Kabhi jhooth mat bolo ki kaam ho gaya jab tak action liya na ho.`;
}

function buildUserPrompt(job) {
  const pos = bot && bot.entity && bot.entity.position ? bot.entity.position : null;
  const posStr = pos ? `${pos.x.toFixed(1)}, ${pos.y.toFixed(1)}, ${pos.z.toFixed(1)}` : 'unknown';
  const health = bot && typeof bot.health === 'number' ? Math.round(bot.health) : '?';
  const food = bot && typeof bot.food === 'number' ? bot.food : '?';
  const held = bot && bot.heldItem ? bot.heldItem.name : 'empty hand';
  const dim = bot && bot.game && bot.game.dimension ? bot.game.dimension : '?';
  const players = bot && bot.players
    ? Object.keys(bot.players).filter((n) => n !== bot.username).slice(0, 12)
    : [];
  const inventory = bot && bot.inventory
    ? (bot.inventory.items().slice(0, 12).map((i) => `${i.name}x${i.count}`).join(', ') || 'empty')
    : 'unknown';
  const hazards = bot && bot.entity && bot.entities
    ? Object.values(bot.entities).filter((e) =>
        e && e.type === 'mob' && HOSTILE_MOBS.has(e.name) && e.position &&
        e.position.distanceTo(bot.entity.position) <= 16)
      .length
    : 0;
  const grindStr = grindMode
    ? `${grindMode} (fights ${grindStats.kills}, mined ${grindStats.mined}, crops ${grindStats.harvested})`
    : 'off';
  const recent = chatHistory.slice(-10)
    .map((c) => `${c.name}: ${clip(c.message, 120)}`)
    .join('\n') || '(none)';
  const task = currentTask
    ? `${currentTask.type}${currentTask.target ? ' -> ' + currentTask.target : ''}`
    : 'idle';

  return [
    `Bot: ${botName()} at ${posStr} (${dim})`,
    `Health: ${health}/20, Food: ${food}/20, Holding: ${held}`,
    `Players online: ${players.length ? players.join(', ') : 'none'}`,
    `Hostile mobs within 16 blocks: ${hazards}`,
    `Gear: ${bestWeapon() ? bestWeapon().name : 'none'}, pickaxe: ${findPickaxe() ? 'yes' : 'no'}, seed: ${worldSeed || DEFAULT_SEED}, time: ${isNight() ? 'night' : 'day'}`,
    `Current task: ${task}`,
    `Grind: ${grindStr}`,
    `Inventory: ${inventory}`,
    `Recent chat:`,
    recent,
    '',
    `Player ${job.name} says: ${job.raw}`,
    'Return JSON only.',
  ].join('\n');
}

async function geminiCall(model, bodyObj) {
  const controller = new AbortController();
  const timer = setTimeout(() => controller.abort(), CONFIG.aiTimeoutMs);
  try {
    const url = `https://generativelanguage.googleapis.com/v1beta/models/${encodeURIComponent(model)}:generateContent?key=${encodeURIComponent(GEMINI_KEY)}`;
    const res = await fetch(url, {
      method: 'POST',
      headers: { 'Content-Type': 'application/json' },
      body: JSON.stringify(bodyObj),
      signal: controller.signal,
    });
    const raw = await res.text();
    if (!res.ok) return { kind: 'http', status: res.status, raw };
    try {
      return { kind: 'ok', data: JSON.parse(raw) };
    } catch (e) {
      return { kind: 'bad' };
    }
  } catch (e) {
    const isTimeout = e && e.name === 'AbortError';
    return { kind: isTimeout ? 'timeout' : 'error', message: (e && e.message) || String(e) };
  } finally {
    clearTimeout(timer);
  }
}

async function askGemini(job) {
  if (!GEMINI_KEY) return null;
  if (Date.now() < geminiCooldownUntil) return null;

  const systemPrompt = buildSystemPrompt();
  const userPrompt = buildUserPrompt(job);
  const makeBody = (thinking) => ({
    systemInstruction: { parts: [{ text: systemPrompt }] },
    contents: [{ role: 'user', parts: [{ text: userPrompt }] }],
    generationConfig: thinking
      ? { temperature: 0.9, maxOutputTokens: 512, thinkingConfig: { thinkingBudget: 0 } }
      : { temperature: 0.9, maxOutputTokens: 512 },
  });

  let quotaHit = false;
  for (const model of CONFIG.geminiModels) {
    // Kuch flash models thinkingConfig accept nahi karte (400) — bina uske dobara try karo.
    for (const thinking of [true, false]) {
      const r = await geminiCall(model, makeBody(thinking));

      if (r.kind === 'http') {
        log(`gemini ${model}${thinking ? '' : ' (plain)'} http ${r.status}: ${clip(r.raw, 160)}`);
        if (r.status === 429) { quotaHit = true; break; }
        if (r.status === 400 && thinking) continue; // same model, thinking hata ke retry
        if (r.status === 404 || r.status === 400 || r.status === 503) break;
        return null;
      }
      if (r.kind === 'timeout') { log(`gemini ${model} timeout, next model`); break; }
      if (r.kind === 'error') { log(`gemini ${model} error:`, r.message); return null; }
      if (r.kind !== 'ok') break;

      const out = (r.data.candidates?.[0]?.content?.parts || []).map((p) => p.text || '').join('');
      if (!out.trim()) {
        log(`gemini ${model} empty reply (${r.data.candidates?.[0]?.finishReason || 'no reason'}), next model`);
        break;
      }
      const parsed = parseAIJson(out);
      if (parsed) return parsed;
      log(`gemini ${model} parse failed:`, clip(out, 160));
      break;
    }
  }

  if (quotaHit) {
    geminiCooldownUntil = Date.now() + 60000;
    log('gemini quota hit, 60s fallback mode');
  }
  return null;
}

const ACTIONS = new Set([
  'none', 'come', 'follow', 'stop', 'jump', 'say', 'goto', 'mine',
  'collect', 'drop', 'guard', 'home', 'spawn', 'sethome', 'eat', 'attack', 'pvp', 'stay', 'grind', 'wood',
  'tunnel', 'roommine', 'deposit', 'status', 'inventory', 'surface', 'debug', 'explore', 'biomes', 'trees', 'seed', 'xpfarmer', 'xpfarmerstop',
  'gear', 'slime', 'landmarks', 'where', 'auto', 'safehome',
]);

function normalizeAction(action) {
  if (!action || typeof action !== 'string') return 'none';
  const s = action.trim().toLowerCase().replace(/[^a-z_]/g, '');
  return ACTIONS.has(s) ? s : 'none';
}

function parseTask(lower) {
  // minebot style: "mine 3x3" seedha tunnel, "boxmine"/"mine room 7" kamra, "mine fast" ore strip mining.
  const tunnel = lower.match(/\bmine\s+(\d+)\s*x\s*(\d+)\b/);
  if (tunnel) {
    return {
      action: 'tunnel',
      args: { width: Math.max(1, Math.min(5, +tunnel[1])), height: Math.max(2, Math.min(4, +tunnel[2])) },
    };
  }
  if (/\b(box ?mine|room ?mine|mine room|kamra)\b/.test(lower)) {
    const size = lower.match(/(?:box ?mine|room ?mine|mine room|kamra)\s*(\d+)/);
    return { action: 'roommine', args: { size: size ? +size[1] : 5 } };
  }
  if (/\b(mine (fast|ore|ores)|strip ?mine|khodo fast)\b/.test(lower)) {
    return { action: 'grind', args: { mode: 'mine', radius: 32 } };
  }
  if (/^\s*chop\b/.test(lower)) {
    return { action: 'wood', args: { count: 16, craft: true } };
  }
  if (/\b(deposit|chest me|chest mein|sandook me)\b/.test(lower)) {
    return { action: 'deposit', args: {} };
  }
  if (/\b(status|stats|report|kaisa hai|kya haal)\b/.test(lower)) {
    return { action: 'status', args: {} };
  }
  if (/\b(inventory|bag|samman)\b|\binv\b/.test(lower)) {
    return { action: 'inventory', args: {} };
  }
  if (/\b(surface|upar aao|upar aa|bahar aao|bahar nikal|nikal aa|cave se)\b/.test(lower)) {
    return { action: 'surface', args: {} };
  }
  if (/\b(debug|dump|diagnose)\b/.test(lower)) {
    return { action: 'debug', args: {} };
  }
  if (/\b(explore|discover|scan|ghoom|ghum|biome (?:dhoond|dhund|explore)|naye biome)\b/.test(lower)) {
    const m = lower.match(/(\d+)\s*(?:min|minute|mins)?/);
    return { action: 'explore', args: m ? { minutes: +m[1] } : {} };
  }
  if (/\bxp\s*farmer\b|\bxpfarmer\b/.test(lower)) {
    if (/\b(stop|off|band|bnd|rok)\b/.test(lower)) return { action: 'xpfarmerstop', args: {} };
    return { action: 'xpfarmer', args: {} };
  }
  if (/\bseed\b/.test(lower)) {
    const m = lower.match(/(-?\d{4,})/);
    return { action: 'seed', args: m ? { value: m[1] } : {} };
  }
  if (/\bslime\b/.test(lower)) {
    return { action: 'slime', args: {} };
  }
  if (/\b(landmarks?|jagah yaad|yaad jagah)\b/.test(lower)) {
    return { action: 'landmarks', args: {} };
  }
  if (/\b(where|kahan (?:ho|hai|par)|location|coords?)\b/.test(lower)) {
    return { action: 'where', args: {} };
  }
  if (/\b(gear|hathiyar|weapon|kit)\b/.test(lower) && !/\b(kitne|kitna)\b/.test(lower)) {
    return { action: 'gear', args: {} };
  }
  if (/\btrees?\b/.test(lower)) {
    return { action: 'trees', args: {} };
  }
  if (/\bbiomes?\b/.test(lower)) {
    return { action: 'biomes', args: {} };
  }

  // "sab wood drop karo" — jo wood paas hai wo saara gira do.
  if (/\b(wood|lakdi|lakar|logs?|planks?)\b/.test(lower) && /\b(drop|gira|giro|girao|fenk|fenko|de de|dedo)\b/.test(lower)) {
    return { action: 'drop', args: { item: 'wood' } };
  }

  const woodWords = /\b(wood|lakdi|lakar|laker|tree|ped|pedh)\b/.test(lower);
  const woodVerbs = /\b(la|lao|leke|le|tod|tor|tord|torde|kaat|kat|kaato|katao|kato|chop|cut|bring|kar|karo|karde|jama|collect|chahiye)\b/.test(lower);
  if (woodWords && woodVerbs) {
    const args = { count: 16, craft: true };
    const stack = lower.match(/(\d+)\s*stack/);
    if (stack) args.count = Math.min(64, Math.max(1, +stack[1]) * 64);
    else {
      const n = lower.match(/(\d+)\s*(?:wood|logs?|lakdi|lakar)/);
      if (n) args.count = Math.min(64, Math.max(1, +n[1]));
    }
    const toMatch = lower.match(/\b([a-z0-9_]{3,16})\s+ko\b/);
    if (toMatch && bot && bot.players) {
      const found = Object.keys(bot.players).find((n) => n.toLowerCase() === toMatch[1]);
      if (found) args.to = found;
    }
    return { action: 'wood', args };
  }
  if (/\bgrind\b/.test(lower)) {
    let mode = 'mobs';
    if (/\bmine|mining|ore|khodo|khan\b/.test(lower)) mode = 'mine';
    else if (/\bfarm|crop|kheti|khet\b/.test(lower)) mode = 'farm';
    const c = lower.match(/(?:at|par|pe)\s+(-?\d+)\s+(-?\d+)\s+(-?\d+)/);
    const args = { mode };
    if (c) { args.x = +c[1]; args.y = +c[2]; args.z = +c[3]; }
    return { action: 'grind', args };
  }
  if (/^\s*farm\b/.test(lower)) {
    return { action: 'grind', args: { mode: 'farm' } };
  }
  if (/\bauto\b/.test(lower)) {
    const on = !/\b(off|band|stop|mat|no|nahi)\b/.test(lower);
    return { action: 'auto', args: { on } };
  }
  if (/\b(safe|shelter|chhup|bachao|ghar jao|home jao|safe jao)\b/.test(lower)) {
    return { action: 'safehome', args: {} };
  }
  if (/\b(stop|ruko|ruk jao|band karo|chup|stay here)\b/.test(lower)) {
    return { action: 'stop', args: {} };
  }
  if (/\b(follow|mere piche|mere peeche|piche aao|peeche aao)\b/.test(lower)) {
    return { action: 'follow', args: {} };
  }
  if (/\b(come|aaja|aa ja|idhar aao|yahan aao|paas aao)\b/.test(lower)) {
    return { action: 'come', args: {} };
  }
  if (/\b(jump|kood|uchhal)\b/.test(lower)) {
    return { action: 'jump', args: {} };
  }

  const goto = lower.match(/\b(?:goto|go to|jao|chal)\s+(-?\d+(?:\.\d+)?)\s+(-?\d+(?:\.\d+)?)\s+(-?\d+(?:\.\d+)?)/);
  if (goto) return { action: 'goto', args: { x: +goto[1], y: +goto[2], z: +goto[3] } };

  // Grass / ghaas todne ka order.
  if (/\b(grass|ghaas|ghas)\b/.test(lower) && /\b(tod|todo|kaat|kat|chop|cut|clear|saaf|nikal|collect|utha|la)\b/.test(lower)) {
    return { action: 'mine', args: { block: 'grass' } };
  }
  const mine = lower.match(/\b(?:mine|khodo|todo)\s+([a-z_]+)/);
  if (mine) return { action: 'mine', args: { block: mine[1] } };

  const drop = lower.match(/\b(?:drop|girao|fenk)\s+([a-z_ ]+)/);
  if (drop) return { action: 'drop', args: { item: drop[1].trim() } };

  if (/\b(collect|items utha|utha lo|pickup)\b/.test(lower)) {
    return { action: 'collect', args: {} };
  }
  if (/\b(guard|pahra|pahara)\b/.test(lower)) {
    return { action: 'guard', args: {} };
  }
  if (/\bspawn\b/.test(lower)) {
    return { action: 'spawn', args: {} };
  }
  if (/\b(sethome|home set)\b/.test(lower)) {
    const m = lower.match(/\b(?:sethome|home set)\s*(\d+)?/);
    return { action: 'sethome', args: m && m[1] ? { name: m[1] } : {} };
  }
  if (/\b(home|ghar)\b/.test(lower)) {
    const m = lower.match(/\b(?:home|ghar)\s*(\d+)?/);
    return { action: 'home', args: m && m[1] ? { name: m[1] } : {} };
  }
  if (/\b(eat|khana|khao)\b/.test(lower)) {
    return { action: 'eat', args: {} };
  }
  const pvp = lower.match(/\b(?:pvp|1v1|duel|fight)\s+(?:with\s+|se\s+)?([a-z0-9_]{2,16})\b/);
  if (pvp) return { action: 'pvp', args: { target: pvp[1] } };
  if (/\b(attack|maar|kill)\b/.test(lower)) {
    return { action: 'attack', args: {} };
  }
  return null;
}

function getPlayerEntity(name) {
  if (!bot) return null;
  const p = bot.players && bot.players[name];
  if (p && p.entity) return p.entity;
  if (bot.entities) {
    for (const e of Object.values(bot.entities)) {
      if (e && e.type === 'player' && e.username === name) return e;
    }
  }
  return null;
}

function ensurePathfinder() {
  if (!pathfinderReady || !bot || !bot.pathfinder) {
    log('pathfinder not ready');
    return false;
  }
  return true;
}

function doCome(name) {
  if (!ensurePathfinder()) return;
  const target = getPlayerEntity(name);
  if (!target) { log(`come: player ${name} not visible`); return; }
  const { goals } = pathfinderLib;
  const p = target.position;
  bot.pathfinder.setGoal(new goals.GoalNear(p.x, p.y, p.z, 2));
  currentTask = { type: 'come', target: name, startedAt: Date.now() };
  log(`task come -> ${name} at ${p.toString()}`);
}

function doFollow(name) {
  if (!ensurePathfinder()) return;
  const target = getPlayerEntity(name);
  if (!target) { log(`follow: player ${name} not visible`); return; }
  const { goals } = pathfinderLib;
  bot.pathfinder.setGoal(new goals.GoalFollow(target, 2), true);
  currentTask = { type: 'follow', target: name, startedAt: Date.now() };
  log(`task follow -> ${name}`);
}

function doStop(stopGrindToo) {
  // Owner ka grind/wood chal raha ho to doosre players ka stop ignore karo.
  if (!stopGrindToo && (grindMode || woodBusy)) {
    log('non-owner stop ignored while grind/wood active');
    queueChat('Abhi owner ka kaam chal raha hai, main nahi ruk sakta. Thodi der baad try karo.');
    return;
  }
  fightToken++;
  try { if (bot.pathfinder) bot.pathfinder.setGoal(null); } catch (e) {}
  try { bot.clearControlStates(); } catch (e) {}
  currentTask = null;
  stopAutoWork('owner stop');
  if (stopGrindToo) {
    if (grindMode) stopGrind();
    if (woodBusy) stopWood();
    stopAreaMine();
  }
  log('task stop');
}

function doJump() {
  try {
    bot.setControlState('jump', true);
    setTimeout(() => { try { bot.setControlState('jump', false); } catch (e) {} }, 300);
    log('task jump');
  } catch (e) {}
}

function doSay(text) {
  let msg = sanitizeReply(text);
  if (!msg) return;
  // Command injection se bacho: say action sirf normal chat bole.
  if (/^[/!.]/.test(msg)) msg = msg.replace(/^[/!.]+/, '').trim();
  if (!msg) return;
  queueChat(msg, null);
  log('task say:', msg);
}

function doGoto(args, job) {
  if (!ensurePathfinder()) return;
  const { goals } = pathfinderLib;

  if (args.player) {
    const target = getPlayerEntity(String(args.player));
    if (!target) { log(`goto: player ${args.player} not visible`); return; }
    const p = target.position;
    bot.pathfinder.setGoal(new goals.GoalNear(p.x, p.y, p.z, 2));
    currentTask = { type: 'goto', target: String(args.player), startedAt: Date.now() };
    log(`task goto player ${args.player}`);
    return;
  }

  const x = Number(args.x);
  const y = Number(args.y);
  const z = Number(args.z);
  if (![x, y, z].every(Number.isFinite)) { log('goto: invalid coords'); return; }

  const p = bot.entity.position;
  const dist = Math.hypot(x - p.x, y - p.y, z - p.z);
  if (dist > 256) { log(`goto: too far (${Math.round(dist)} blocks)`); return; }

  bot.pathfinder.setGoal(new goals.GoalNear(x, y, z, 1));
  currentTask = { type: 'goto', target: `${x},${y},${z}`, startedAt: Date.now() };
  log(`task goto ${x},${y},${z}`);
}

// Mine command ke liye naam aliases (1.20+ me 'grass' ab 'short_grass' hai).
const MINE_ALIASES = {
  grass: ['short_grass', 'tall_grass', 'grass', 'fern', 'large_fern'],
  ghaas: ['short_grass', 'tall_grass', 'grass', 'fern', 'large_fern'],
  ghas: ['short_grass', 'tall_grass', 'grass', 'fern', 'large_fern'],
  wood: ['oak_log', 'birch_log', 'spruce_log', 'jungle_log', 'acacia_log', 'dark_oak_log'],
  log: ['oak_log', 'birch_log', 'spruce_log', 'jungle_log', 'acacia_log', 'dark_oak_log'],
  stone: ['stone', 'cobblestone', 'deepslate'],
};

function isPlantBlock(name) {
  return /grass|fern|flower|sapling|leaves|vine|kelp|seagrass|bush|crop|wheat|carrots|potatoes|beetroots|sugar_cane|bamboo|melon|pumpkin/.test(name);
}

function resolveBlockNames(raw) {
  return MINE_ALIASES[raw] || [raw];
}

function doMine(blockName) {
  if (!ensurePathfinder()) return;
  const raw = String(blockName || '').toLowerCase().replace(/[^a-z0-9_]/g, '');

  void (async () => {
    try {
      const mcData = require('minecraft-data')(bot.version);
      let names = resolveBlockNames(raw).filter((n) => mcData.blocksByName[n]);

      // Naam na diya ho to paas ka ore dhoondo.
      if (!names.length) names = [...ORE_NAMES].filter((n) => mcData.blocksByName[n]);
      if (!names.length) { log(`mine: unknown block ${raw}`); return; }

      const ids = new Set(names.map((n) => mcData.blocksByName[n].id));
      const positions = bot.findBlocks({
        matching: (b) => b && ids.has(b.type),
        maxDistance: 32,
        count: 24,
      }).sort((a, b) => a.distanceTo(bot.entity.position) - b.distanceTo(bot.entity.position));

      if (!positions.length) {
        log(`mine: no ${names[0]} within 32 blocks`);
        queueChat(`Paas me ${raw || 'ore'} nahi mila, thoda aage ja ke dekhta hoon.`);
        return;
      }

      // Grass/plant ho ya ore/stone — dono me kaafi blocks kaato, ek block se koi kaam nahi hota.
      const plant = positions.map((p) => bot.blockAt(p)).find((b) => b && isPlantBlock(b.name));
      const maxBlocks = 8;
      let mined = 0;

      currentTask = { type: 'mine', target: names[0], startedAt: Date.now() };

      for (const pos of positions.slice(0, maxBlocks)) {
        if (!bot || !bot.entity) break;
        const cur = bot.blockAt(pos);
        if (!cur || !ids.has(cur.type)) continue;

        if (pos.distanceTo(bot.entity.position) > 3) {
          try {
            await gotoGoal(new pathfinderLib.goals.GoalNear(pos.x, pos.y, pos.z, 1), 8000);
          } catch (e) {
            log('mine goto error:', e.message);
            blacklistGrindPos(pos);
            continue;
          }
        }

        // Tall grass/fern ke dono halves kaato.
        for (const off of [0, 1]) {
          const b = bot.blockAt(pos.offset(0, off, 0));
          if (!b || !ids.has(b.type)) continue;
          if (isProtectedPos(b.position) || isBuildBlockName(b.name)) continue;
          try {
            if (!isPlantBlock(b.name)) await equipBestTool('pickaxe');
            await bot.dig(b);
            mined++;
            await sleep(70);
          } catch (e) {
            log('mine dig error:', e.message);
          }
        }

        // Drops turant utha lo.
        await collectNearbyItems(6);
      }

      log(`mine done: ${mined} ${names[0]}(s), inventory stacks ${bot.inventory.items().length}`);
      if (plant && mined > 0) queueChat(`Grass kaat liya aur drops utha liye (${mined} blocks).`);
    } catch (e) {
      log('mine error:', e.message);
    } finally {
      if (currentTask && currentTask.type === 'mine') currentTask = null;
    }
  })();
}

function doCollect() {
  if (!ensurePathfinder()) return;

  void (async () => {
    try {
      currentTask = { type: 'collect', startedAt: Date.now() };
      const { goals } = pathfinderLib;
      for (let i = 0; i < 8; i++) {
        const item = Object.values(bot.entities)
          .filter((e) => e && e !== bot.entity && e.position)
          .filter((e) => e.name === 'item' || e.displayName === 'Item' || e.entityType === 'item')
          .filter((e) => e.position.distanceTo(bot.entity.position) < 24)
          .sort((a, b) => a.position.distanceTo(bot.entity.position) - b.position.distanceTo(bot.entity.position))[0];
        if (!item) break;
        await bot.pathfinder.goto(new goals.GoalNear(item.position.x, item.position.y, item.position.z, 0.5));
      }
      log('collect done');
    } catch (e) {
      log('collect error:', e.message);
    } finally {
      if (currentTask && currentTask.type === 'collect') currentTask = null;
    }
  })();
}

function doDrop(itemName) {
  void (async () => {
    try {
      const q = String(itemName || '').toLowerCase().trim();
      if (!q) { log('drop: no item name'); return; }

      // "sab wood drop" — saare logs ek saath gira do.
      if (/wood|log|lakdi|lakar|laker|plank/.test(q) && countLogs() > 0) {
        const given = await dropWood();
        log(`dropped all wood: ${given} logs`);
        queueChat(`Saara wood drop kar diya (${given} logs).`);
        return;
      }

      const item = bot.inventory.items().find((i) =>
        i.name.toLowerCase().includes(q) || (i.displayName || '').toLowerCase().includes(q)
      );
      if (!item) { log(`drop: no item matching ${q}`); return; }
      await bot.toss(item.type, null, 1);
      log(`dropped ${item.name}`);
    } catch (e) {
      log('drop error:', e.message);
    }
  })();
}

function doGuard() {
  try { if (bot.pathfinder) bot.pathfinder.setGoal(null); } catch (e) {}
  currentTask = { type: 'guard', startedAt: Date.now() };
  log('task guard');
}

function botHomeArg(arg) {
  const s = arg != null ? String(arg).trim() : '';
  if (!s) return '';
  // EssentialsX numeric home names reject karta hai; bot ke liye h1/h2/h3 use karo.
  if (/^\d+$/.test(s)) return 'h' + s;
  return s.replace(/[^a-zA-Z0-9_]/g, '');
}

function doCommand(cmd, arg) {
  const name = arg != null ? String(arg).replace(/[^a-zA-Z0-9_]/g, '') : '';
  const full = '/' + cmd + (name ? ' ' + name : '');
  try {
    bot.chat(full);
    log('command:', full);
  } catch (e) {
    log('command error:', e.message);
  }
}

function doEat() {
  void tryEat();
}

function doAttack() {
  if (!ensurePathfinder()) return;
  const ent = bot.nearestEntity((e) =>
    e && e.type === 'mob' && HOSTILE_MOBS.has(e.name) && e.position && e.isValid &&
    e.position.distanceTo(bot.entity.position) < 16
  );
  if (!ent) { log('attack: no hostile mob nearby'); return; }

  const id = ent.id;
  currentTask = { type: 'attack', target: ent.name, startedAt: Date.now() };
  log(`attack: fighting ${ent.name}`);
  void (async () => {
    try {
      await proFight(() => bot.entities[id], { maxMs: 30000, retreatHealth: 8 });
      await collectNearbyItems(8);
      log(`attack done: ${ent.name}`);
    } catch (e) {
      log('attack error:', e.message);
    } finally {
      if (currentTask && currentTask.type === 'attack') currentTask = null;
    }
  })();
}

const HOSTILE_MOBS = new Set([
  'zombie', 'skeleton', 'creeper', 'spider', 'enderman', 'witch', 'slime',
  'pillager', 'vindicator', 'ravager', 'phantom', 'drowned', 'husk', 'stray',
  'cave_spider', 'blaze', 'ghast', 'magma_cube', 'silverfish', 'vex', 'evoker',
  'illusioner', 'zoglin', 'hoglin', 'piglin_brute', 'warden', 'breeze', 'bogged',
]);

const ORE_NAMES = new Set([
  'coal_ore', 'deepslate_coal_ore',
  'iron_ore', 'deepslate_iron_ore',
  'copper_ore', 'deepslate_copper_ore',
  'gold_ore', 'deepslate_gold_ore',
  'redstone_ore', 'deepslate_redstone_ore',
  'lapis_ore', 'deepslate_lapis_ore',
  'diamond_ore', 'deepslate_diamond_ore',
  'emerald_ore', 'deepslate_emerald_ore',
  'nether_quartz_ore', 'nether_gold_ore', 'ancient_debris',
]);

const CROPS = { wheat: 7, carrots: 7, potatoes: 7, beetroots: 3, nether_wart: 3 };
const SEED_FOR = {
  wheat: 'wheat_seeds',
  carrots: 'carrot',
  potatoes: 'potato',
  beetroots: 'beetroot_seeds',
  nether_wart: 'nether_wart',
};

function clearGrindTimer() {
  if (grindTimer) {
    clearTimeout(grindTimer);
    grindTimer = null;
  }
}

function isGrindBlacklisted(pos) {
  const key = `${pos.x},${pos.y},${pos.z}`;
  const at = grindBlacklist.get(key);
  if (!at) return false;
  if (Date.now() - at > 60000) {
    grindBlacklist.delete(key);
    return false;
  }
  return true;
}

function blacklistGrindPos(pos) {
  grindBlacklist.set(`${pos.x},${pos.y},${pos.z}`, Date.now());
  if (grindBlacklist.size > 200) {
    const now = Date.now();
    for (const [k, t] of grindBlacklist) if (now - t > 120000) grindBlacklist.delete(k);
  }
}

async function unstick() {
  if (!bot || !bot.entity) return;
  log('unstick: trying to free bot at', bot.entity.position.toString());
  const start = bot.entity.position.clone();
  const combos = [
    ['forward'], ['left'], ['back'], ['right'],
    ['forward', 'left'], ['forward', 'right'], ['back', 'left'], ['back', 'right'],
  ];
  for (let i = 0; i < 8; i++) {
    if (!bot || !bot.entity) return;
    if (bot.entity.position.distanceTo(start) > 2.5) {
      log('unstick: moved free');
      return;
    }
    const combo = combos[i % combos.length];
    try {
      await bot.look(Math.random() * Math.PI * 2, 0, true);
      bot.setControlState('jump', true);
      for (const d of combo) bot.setControlState(d, true);
      bot.setControlState('sprint', true);
    } catch (e) {}
    await sleep(250);
    try {
      bot.setControlState('jump', false);
      for (const d of combo) bot.setControlState(d, false);
      bot.setControlState('sprint', false);
    } catch (e) {}
    // Har 3 attempt par sar/chest ka block todo (hole ya tunnel me phansa ho to).
    if (i % 3 === 2) {
      try {
        const p = bot.entity.position.floored();
        for (const dy of [1, 2]) {
          const b = bot.blockAt(p.offset(0, dy, 0));
          if (b && b.boundingBox === 'block' && b.diggable && !xpFarmerOn &&
              !isProtectedPos(b.position) && !isBuildBlockName(b.name)) await bot.dig(b);
        }
      } catch (e) {}
    }
  }
  try { bot.clearControlStates(); } catch (e) {}
  log('unstick: done');
}

async function gotoGoal(goal, timeoutMs = 16000) {
  if (!bot || !bot.pathfinder) throw new Error('pathfinder missing');
  // Custom timeout pathfinder ke apne thinkTimeout se BADA hona chahiye, warna
  // A* abhi path soch hi raha hota hai aur hum use cancel kar dete hain.
  const thinkMs = Number(bot.pathfinder.thinkTimeout) || 5000;
  timeoutMs = Math.max(Number(timeoutMs) || 0, thinkMs + 5000);
  const startedAt = Date.now();
  const run = async () => {
    const p = bot.pathfinder.goto(goal);
    p.catch(() => {});
    let timer = null;
    let guard = null;
    let abortReject = null;
    // Pathfinder kabhi "passable" path par jump-jump karta rehta hai par net
    // progress nahi hota. Goal se doori 8s tak kam na ho to abort karo.
    const aborted = new Promise((_, reject) => { abortReject = reject; });
    const gx = Number(goal && goal.x);
    const gz = Number(goal && goal.z);
    const hasGoalXZ = Number.isFinite(gx) && Number.isFinite(gz);
    let lastDist = hasGoalXZ
      ? Math.hypot(bot.entity.position.x - gx, bot.entity.position.z - gz)
      : 0;
    let lastPos = bot.entity.position.clone();
    let lastProgressAt = Date.now();
    guard = setInterval(() => {
      if (!bot || !bot.entity) return;
      try {
        if (bot.targetDigBlock || (bot.pathfinder && (bot.pathfinder.isMining() || bot.pathfinder.isBuilding())) || inWaterNow()) {
          lastPos = bot.entity.position.clone();
          if (hasGoalXZ) lastDist = Math.hypot(bot.entity.position.x - gx, bot.entity.position.z - gz);
          lastProgressAt = Date.now();
          return;
        }
        const now = Date.now();
        let progressed = false;
        if (hasGoalXZ) {
          const d = Math.hypot(bot.entity.position.x - gx, bot.entity.position.z - gz);
          if (d < lastDist - 0.35) {
            lastDist = d;
            progressed = true;
          }
        }
        // Snow/step par pathfinder kai baar jump karta hai par goal doori kam
        // nahi hoti — isliye actual movement ko bhi progress maano.
        if (bot.entity.position.distanceTo(lastPos) > 0.35) {
          lastPos = bot.entity.position.clone();
          progressed = true;
        }
        if (progressed) lastProgressAt = now;
        // 12s tak na hilna sach me stuck hai; tab fallback chalao.
        if (now - lastProgressAt > 12000) {
          try { bot.pathfinder.setGoal(null); } catch (e) {}
          abortReject(new Error('no progress'));
        }
      } catch (e) {}
    }, 500);
    try {
      await Promise.race([
        p,
        aborted,
        new Promise((_, reject) => {
          timer = setTimeout(() => reject(new Error('goto timeout')), timeoutMs);
        }),
      ]);
    } finally {
      if (timer) clearTimeout(timer);
      if (guard) clearInterval(guard);
    }
  };

  try {
    await run();
    return true;
  } catch (e) {
    const emsg = String(e && e.message);
    // Recovery ladder apna goal lagata hai — usse aaya abort error nahi, bas move ruk jata hai.
    if (/goal (was )?changed/i.test(emsg)) return false;
    // No-progress par dobara wahi path try karna bekaar hai — caller ka
    // walkToward/dig fallback zyada reliable hai.
    if (/no progress/i.test(emsg)) {
      log(`goto failed (no progress after ${Math.round((Date.now() - startedAt) / 1000)}s), fallback`);
      try { bot.pathfinder.setGoal(null); } catch (err) {}
      return false;
    }
    if (!/timeout|no path/i.test(emsg)) throw e;
    log(`goto failed (${e.name || 'Error'}: ${e.message} after ${Math.round((Date.now() - startedAt) / 1000)}s), repath try 2`);
    try { bot.pathfinder.setGoal(null); } catch (err) {}
    // Pehle sirf thoda aage-peeche hilo — khodna nahi, warna surface par hole me gir jata hai.
    if (bot && bot.entity) {
      const pos = bot.entity.position;
      await walkToward(new Vec3(pos.x + (Math.random() - 0.5) * 2, pos.y, pos.z + (Math.random() - 0.5) * 2), 500);
    }
    try {
      await run();
      return true;
    } catch (e2) {
      log(`goto give up (${e2 && e2.message ? e2.message : e2})`);
      try { bot.pathfinder.setGoal(null); } catch (err) {}
      return false;
    }
  }
}

async function collectNearbyItems(maxDist = 8, fast = false) {
  if (!bot || !bot.entity || !pathfinderReady) return;
  const { goals } = pathfinderLib;
  for (let i = 0; i < 4; i++) {
    const item = Object.values(bot.entities)
      .filter((e) => e && e !== bot.entity && e.position)
      .filter((e) => e.name === 'item' || e.displayName === 'Item' || e.entityType === 'item')
      .filter((e) => e.position.distanceTo(bot.entity.position) <= maxDist)
      .sort((a, b) => a.position.distanceTo(bot.entity.position) - b.position.distanceTo(bot.entity.position))[0];
    if (!item) break;
    const dist = item.position.distanceTo(bot.entity.position);
    try {
      // Fast mode: sirf seedha chal ke uthao, pathfinder timeout me na phanso.
      if (fast && dist > 4.5) {
        log(`collect: item ${Math.round(dist)}b door hai, skip (fast mode)`);
        continue;
      }
      if (dist < 3 || fast) {
        await walkToward(item.position, fast ? 1200 : 900);
      } else {
        await gotoGoal(new goals.GoalNear(item.position.x, item.position.y, item.position.z, 0.5), 6000);
      }
    } catch (e) {
      break;
    }
  }
}

async function tryEat() {
  if (!bot || !bot.entity || eating) return false;
  const hungry = typeof bot.food === 'number' && bot.food < 20;
  const hurt = typeof bot.health === 'number' && bot.health <= 14;
  if (!hungry && !hurt) return false;
  const normalFoods = [
    'cooked_beef', 'cooked_porkchop', 'cooked_mutton', 'cooked_chicken', 'cooked_rabbit',
    'cooked_salmon', 'cooked_cod', 'bread', 'baked_potato', 'apple', 'carrot',
    'melon_slice', 'sweet_berries', 'glow_berries',
  ];
  const items = bot.inventory.items();
  const item = (hurt ? items.find((i) => i.name === 'enchanted_golden_apple' || i.name === 'golden_apple') : null)
    || items.find((i) => normalFoods.includes(i.name));
  if (!item) return false;
  const prev = bot.heldItem ? { type: bot.heldItem.type } : null;
  eating = true;
  try {
    await bot.equip(item, 'hand');
    await bot.consume();
    log(`ate ${item.name}`);
    lastEatAt = Date.now();
    // Khane ke baad pehle wala item (axe/sword) wapas haath me lo.
    if (prev && (!bot.heldItem || bot.heldItem.type !== prev.type)) {
      const again = bot.inventory.items().find((i) => i.type === prev.type);
      if (again) { try { await bot.equip(again, 'hand'); } catch (e) {} }
    }
    return true;
  } catch (e) {
    log('eat error:', e.message);
    return false;
  } finally {
    eating = false;
  }
}

const GEAR_RANK = [
  ['netherite', 6], ['diamond', 5], ['iron', 4], ['chainmail', 3], ['golden', 2], ['leather', 1],
];

function gearRank(name) {
  for (const [mat, score] of GEAR_RANK) if (name.startsWith(mat + '_')) return score;
  return 0;
}

async function equipBestArmor() {
  if (!bot || !bot.entity) return;
  const slots = [
    ['helmet', 'head'],
    ['chestplate', 'torso'],
    ['leggings', 'legs'],
    ['boots', 'feet'],
  ];
  for (const [suffix, slot] of slots) {
    const options = bot.inventory.items()
      .filter((i) => i.name.endsWith('_' + suffix))
      .sort((a, b) => gearRank(b.name) - gearRank(a.name));
    if (!options.length) continue;
    try { await bot.equip(options[0], slot); } catch (e) {}
  }
}

function bestWeapon() {
  if (!bot) return null;
  const items = bot.inventory.items();
  const swords = items.filter((i) => /_sword$/.test(i.name))
    .sort((a, b) => gearRank(b.name) - gearRank(a.name));
  if (swords.length) return swords[0];
  const axes = items.filter((i) => /_axe$/.test(i.name))
    .sort((a, b) => gearRank(b.name) - gearRank(a.name));
  return axes[0] || null;
}

async function equipBestWeapon() {
  const weapon = bestWeapon();
  if (!weapon) return null;
  try { await bot.equip(weapon, 'hand'); return weapon; } catch (e) { return null; }
}

async function equipBestTool(kind) {
  if (!bot) return null;
  const tools = bot.inventory.items().filter((i) => i.name.endsWith('_' + kind))
    .sort((a, b) => gearRank(b.name) - gearRank(a.name));
  if (!tools.length) return null;
  try { await bot.equip(tools[0], 'hand'); return tools[0]; } catch (e) { return null; }
}

function findPickaxe() {
  if (!bot) return null;
  return bot.inventory.items().find((i) => /_pickaxe$/.test(i.name)) || null;
}

async function equipOffhand() {
  if (!bot) return;
  const items = bot.inventory.items();
  const item = items.find((i) => i.name === 'totem_of_undying')
    || items.find((i) => i.name === 'shield');
  if (!item) return;
  try {
    const cur = bot.inventory.slots[45];
    if (cur && cur.type === item.type) return;
    await bot.equip(item, 'off-hand');
  } catch (e) {}
}

function inventoryEmptyish() {
  if (!bot) return false;
  const items = bot.inventory.items();
  const total = items.reduce((n, i) => n + i.count, 0);
  return total <= 4 && !bestWeapon() && !findPickaxe();
}

// Server join par stone tools deta hai. Agar gear kho gaya to same naam se ek chhota
// reconnect karke fresh kit le lo — ye maut ke baad sabse reliable recovery hai.
async function ensureGear(manual = false, opts = {}) {
  if (!bot || !bot.entity) return false;
  if (gearBusy) return false;
  if (bestWeapon() && findPickaxe()) {
    await equipBestWeapon();
    await equipBestArmor();
    await equipOffhand();
    gearRejoinCount = 0;
    lastGearAttemptAt = 0;
    return true;
  }

  // Auto gear recovery ko har 2 minute se zyada baar mat chalao — warna bot kaam nahi karega.
  if (!manual && Date.now() - lastGearAttemptAt < 120000) return false;
  lastGearAttemptAt = Date.now();

  gearBusy = true;
  const gen = ++gearGen;
  const tag = manual ? ' (manual)' : '';
  try {
    // Crafting grid/cursor me atke items ki wajah se inventory stale ho sakti hai.
    try { if (typeof bot._syncWindow === 'function') await bot._syncWindow(bot.currentWindow || bot.inventory); } catch (e) {}
    log(`gear: missing weapon/tool${tag}, recovery start`);
    // 1. Kit commands — agar server permission de to best.
    const kits = [CONFIG.botKit, 'tools', 'starter'].filter(Boolean);
    for (const kit of kits) {
      if (gen !== gearGen || !bot || !bot.entity) return false;
      try { bot.chat(`/kit ${kit}`); } catch (e) {}
      await sleep(1300);
      if (bestWeapon() && findPickaxe()) break;
    }
    if (bestWeapon() && findPickaxe()) {
      await equipBestWeapon();
      await equipBestArmor();
      await equipOffhand();
      gearRejoinCount = 0;
      log('gear: kit mil gaya, ready');
      return true;
    }

    // 2. Ghar/paas ke chest me spare gear ho to nikaal lo (reconnect se kit dobara nahi milti).
    if (await tryChestGear(gen)) {
      await equipBestWeapon();
      await equipBestArmor();
      await equipOffhand();
      gearRejoinCount = 0;
      log('gear: chest se gear mil gaya');
      return true;
    }

    // 3. Fallback: khud wooden tools banao.
    const crafted = await craftStarterGear(gen);
    if (crafted) {
      await equipBestWeapon();
      await equipBestArmor();
      await equipOffhand();
    }
    log(`gear: recovery ${crafted ? 'crafted' : 'failed'}`);
    return crafted;
  } catch (e) {
    log('gear error:', e && e.message ? e.message : e);
    return false;
  } finally {
    gearBusy = false;
  }
}

// Paas ke chest/barrel se spare gear, khana aur blocks nikaalo.
async function tryChestGear(gen) {
  if (!bot || !bot.entity || !ensurePathfinder()) return false;
  try {
    const chestBlock = bot.findBlock({
      matching: (b) => b && /^(chest|trapped_chest|barrel)$/.test(b.name),
      maxDistance: 24,
    });
    if (!chestBlock) return false;
    log(`gear: chest mila ${chestBlock.name} @ ${chestBlock.position}`);
    if (bot.entity.position.distanceTo(chestBlock.position) > 3.5) {
      await gotoGoal(new pathfinderLib.goals.GoalNear(chestBlock.position.x, chestBlock.position.y, chestBlock.position.z, 2), 12000);
    }
    if (gen !== gearGen || !bot || !bot.entity) return false;
    if (bot.entity.position.distanceTo(chestBlock.position) > 4.5) return false;
    const chest = await bot.openContainer(chestBlock);
    const wanted = /(_sword|_pickaxe|_axe|_shovel|_helmet|_chestplate|_leggings|_boots|bread|cooked_|apple|carrot|baked_potato|torch|dirt|cobblestone)$/;
    let moved = 0;
    for (const item of chest.containerItems()) {
      if (!wanted.test(item.name)) continue;
      try {
        await chest.withdraw(item.type, null, item.count);
        moved += item.count;
      } catch (e) {}
    }
    try { chest.close(); } catch (e) {}
    log(`gear: chest se ${moved} items liye`);
    return !!(bestWeapon() || findPickaxe());
  } catch (e) {
    log('gear chest error:', e && e.message ? e.message : e);
    return false;
  }
}

// Inventory ke saare logs ko planks me badlo.
async function convertLogsToPlanks(gen) {
  if (!bot) return 0;
  const mcData = require('minecraft-data')(bot.version);
  const logs = countLogs();
  for (let i = 0; i < logs; i++) {
    if (gen !== undefined && gen !== gearGen) break;
    const log = bot.inventory.items().find((it) => isTreeLogName(it.name));
    if (!log) break;
    const plankName = log.name.replace(/(_log|_wood|_stem)$/, '_planks');
    const plankItem = mcData.itemsByName[plankName];
    if (!plankItem) break;
    const recipes = bot.recipesFor(plankItem.id, null, 1, null);
    if (!await craftFirst(recipes, 1, null)) break;
  }
  return countPlanks();
}

// Zero se basic wooden gear — sirf emergency fallback.
async function craftStarterGear(gen) {
  if (!bot || !bot.entity) return false;
  try {
    const mcData = require('minecraft-data')(bot.version);
    await convertLogsToPlanks(gen);
    let tableBlock = bot.findBlock({ matching: (b) => b && b.name === 'crafting_table', maxDistance: 48 });
    // Sticks ke liye 4 planks, pickaxe 3, sword 2 (+ naya table 4).
    const needPlanks = tableBlock ? 9 : 13;
    log(`gear craft: start planks=${countPlanks()} logs=${countLogs()} table=${tableBlock ? 'yes' : 'no'}`);
    await syncCraftWindow();

    let guard = 0;
    while (countLogs() * 4 + countPlanks() < needPlanks && guard++ < 12) {
      if (gen !== gearGen || !bot || !bot.entity) return false;
      const pos = findNearestTreeLog(48);
      if (!pos) {
        // Ghar par ped nahi? Spawn/village me try karo, warna thoda door explore.
        if (guard === 4) { log('gear: ped nahi mila, /spawn try kar raha hoon'); doCommand('spawn'); await sleep(4500); }
        else await wanderRandom(16);
        continue;
      }
      const chopped = await chopLogAt(pos);
      if (!chopped) blacklistTree(pos);
      // Fast-mode door wale drops skip kar deta hai — logs yahin girte hain.
      await collectNearbyItems(8);
      // Tree ke base par seedha chal ke drops uthane ki koshish.
      try { await walkToward(pos, 1400); } catch (e) {}
      await collectNearbyItems(6);
    }

    await convertLogsToPlanks(gen);
    await flushCraftWindows();
    await syncCraftWindow();
    if (countPlanks() < 2 && countSticks() < 2) {
      log(`gear: wood kam hai (planks=${countPlanks()}, logs=${countLogs()}), craft cancel`);
      return false;
    }

    // Sticks (2 planks = 4 sticks). 5 chahiye: pickaxe 2 + sword 1 + axe 2.
    const stickItem = mcData.itemsByName.stick;
    log(`gear craft: sticks start, planks=${countPlanks()} sticks=${countSticks()}`);
    let sticksOk = countSticks() >= 2;
    let stickGuard = 0;
    while (countSticks() < 5 && countPlanks() >= 2 && stickGuard++ < 2) {
      const had = countSticks();
      const ok = await craftAndVerify('stick', stickItem.id, null, gen, had + 1);
      if (!ok) break;
      sticksOk = true;
      await flushCraftWindows();
    }
    log(`gear craft: sticks ${sticksOk ? 'ok' : 'failed'}, inv=${invSummary()}`);

    // Pehle paas me pehle se bani crafting table dhundo (village/base me milti hai).
    if (tableBlock && bot.entity.position.distanceTo(tableBlock.position) > 3.5) {
      try {
        await gotoGoal(new pathfinderLib.goals.GoalNear(tableBlock.position.x, tableBlock.position.y, tableBlock.position.z, 2), 15000);
      } catch (e) {}
      tableBlock = bot.findBlock({ matching: (b) => b && b.name === 'crafting_table', maxDistance: 5 }) || tableBlock;
      // Table ab bhi door hai? Use chhod do — door se bot.craft windowOpen timeout
      // khaata hai. Naya table apne paas bana lenge.
      if (tableBlock && bot.entity.position.distanceTo(tableBlock.position) > 4.5) {
        log(`gear craft: table ${Math.round(bot.entity.position.distanceTo(tableBlock.position))}b door hai, naya table bana raha hoon`);
        tableBlock = null;
      }
    }
    if (tableBlock) log(`gear craft: existing table @ ${tableBlock.position}`);

    const tableItem = mcData.itemsByName.crafting_table;
    await flushCraftWindows();
    log(`gear craft: table start, planks=${countPlanks()}`);
    let tablePlaced = false;
    if (!tableBlock) {
      const tableOk = await craftAndVerify('crafting_table', tableItem.id, null, gen);
      log(`gear craft: table item ${tableOk ? 'ok' : 'failed'}, inv=${invSummary()}`);
      if (tableOk) {
        const placed = await placeBlockNear('crafting_table');
        tablePlaced = !!placed;
        if (placed) tableBlock = placed;
      }
    }
    if (!tableBlock) {
      tableBlock = bot.findBlock({ matching: (b) => b && b.name === 'crafting_table', maxDistance: 8 });
    }
    log(`gear craft: table placed=${tablePlaced}, block=${tableBlock ? 'yes' : 'no'}, inv=${invSummary()}`);
    await flushCraftWindows();

    for (const toolName of ['wooden_pickaxe', 'wooden_sword', 'wooden_axe']) {
      if (gen !== gearGen) return false;
      const item = mcData.itemsByName[toolName];
      if (!item) continue;
      // Har tool 2 sticks khaata hai — pehle se 4 the, sword ke baad 0 ho gaye.
      if (countSticks() < 2) {
        const sticksOk = await craftAndVerify('stick', stickItem.id, null, gen, 4);
        log(`gear craft: extra sticks ${sticksOk ? 'ok' : 'failed'} (${countSticks()})`);
      }
      const ok = await craftAndVerify(toolName, item.id, tableBlock || null, gen);
      log(`gear craft: ${toolName} ${ok ? 'ok' : 'failed'}, inv=${invSummary()}`);
    }

    // Second pass: kabhi-kabhi ek tool transient desync se fail ho jata hai
    // (baaki tools usi table par ban jate hain). Missing zaroori tool dobara try karo.
    if (!findPickaxe()) {
      if (countSticks() < 2) await craftAndVerify('stick', mcData.itemsByName.stick.id, null, gen, 4);
      const item = mcData.itemsByName.wooden_pickaxe;
      tableBlock = bot.findBlock({ matching: (b) => b && b.name === 'crafting_table', maxDistance: 4 }) || tableBlock;
      if (item) {
        const ok = await craftAndVerify('wooden_pickaxe', item.id, tableBlock || null, gen);
        log(`gear craft: wooden_pickaxe retry ${ok ? 'ok' : 'failed'}, inv=${invSummary()}`);
      }
    }
    if (!bestWeapon()) {
      const item = mcData.itemsByName.wooden_sword;
      tableBlock = bot.findBlock({ matching: (b) => b && b.name === 'crafting_table', maxDistance: 4 }) || tableBlock;
      if (item) {
        const ok = await craftAndVerify('wooden_sword', item.id, tableBlock || null, gen);
        log(`gear craft: wooden_sword retry ${ok ? 'ok' : 'failed'}, inv=${invSummary()}`);
      }
    }
    const ok = !!(bestWeapon() || findPickaxe());
    log(`gear: emergency craft ${ok ? 'ok' : 'failed'} (${invSummary()})`);
    return ok;
  } catch (e) {
    log('gear craft error:', e && e.message ? e.message : e);
    return false;
  }
}

function doGear() {
  const weapon = bestWeapon();
  const pick = findPickaxe();
  const armor = bot ? bot.inventory.items().filter((i) => /_(helmet|chestplate|leggings|boots)$/.test(i.name)) : [];
  const parts = [weapon ? weapon.name : 'no weapon', pick ? pick.name : 'no pickaxe', armor.length ? `${armor.length} armor` : 'no armor'];
  if (weapon && pick) {
    void equipBestWeapon();
    void equipBestArmor();
    queueChat(`Gear ready: ${parts.join(', ')}.`);
    return;
  }
  queueChat(`Gear adhoora hai (${parts.join(', ')}), khud recover kar raha hoon...`);
  void ensureGear(true);
}

function attackCooldownMs() {
  const name = bot && bot.heldItem ? bot.heldItem.name : '';
  if (/_sword$/.test(name)) return 640;
  if (/_axe$/.test(name)) return 1000;
  if (name === 'trident') return 1100;
  return 280;
}

function clearMoveControls() {
  // Xp farmer me crouch kabhi na chhoote — sneak ko clear list se bahar rakha hai.
  const states = xpFarmerOn
    ? ['forward', 'back', 'left', 'right', 'sprint', 'jump']
    : ['forward', 'back', 'left', 'right', 'sprint', 'jump', 'sneak'];
  for (const s of states) {
    try { bot.setControlState(s, false); } catch (e) {}
  }
}

// Pro melee: chase, strafe, crit-jump, attack cooldown, low-health eat/retreat.
async function proFight(getTarget, opts = {}) {
  if (!bot || !bot.entity) return false;
  if (!ensurePathfinder()) return false;
  if (fightActive) return false;
  fightActive = true;
  const maxMs = Number(opts.maxMs) || 20000;
  const retreatHealth = Number(opts.retreatHealth) || 7;
  const anchor = opts.anchor || null;
  const started = Date.now();
  const token = ++fightToken;
  let strafe = Math.random() < 0.5 ? 'left' : 'right';
  let lastStrafeAt = 0;
  let attacked = 0;

  try { if (bot.pathfinder) bot.pathfinder.setGoal(null); } catch (e) {}
  await equipBestWeapon();

  try {
    while (Date.now() - started < maxMs && token === fightToken) {
      if (!bot || !bot.entity) break;
      const target = getTarget();
      if (!target || !target.isValid || !target.position) break;
      if (typeof target.health === 'number' && target.health <= 0) break;

      const dist = target.position.distanceTo(bot.entity.position);
      if (dist > 32) break;

      if (typeof bot.health === 'number' && bot.health <= retreatHealth) {
        const ate = await tryEat();
        if (!ate) {
          try { bot.pathfinder.setGoal(null); } catch (e) {}
          if (anchor) {
            try { await gotoGoal(new pathfinderLib.goals.GoalNear(anchor.x, anchor.y, anchor.z, 2), 5000); } catch (e) {}
          } else {
            try { bot.setControlState('back', true); } catch (e) {}
            await sleep(500);
            try { bot.setControlState('back', false); } catch (e) {}
          }
        }
        continue;
      }

      try {
        await bot.lookAt(target.position.offset(0, (target.height || 1.8) * 0.85, 0), true);
      } catch (e) {}

      if (dist > 2.9) {
        try {
          bot.setControlState('forward', true);
          bot.setControlState('sprint', true);
        } catch (e) {}
        if (bot.entity.onGround && Math.random() < 0.08) {
          try { bot.setControlState('jump', true); } catch (e) {}
          setTimeout(() => { try { bot.setControlState('jump', false); } catch (e) {} }, 120);
        }
      } else {
        try {
          bot.setControlState('forward', false);
          bot.setControlState('sprint', false);
        } catch (e) {}

        if (Date.now() - lastStrafeAt > 420) {
          try { bot.setControlState(strafe, false); } catch (e) {}
          strafe = strafe === 'left' ? 'right' : 'left';
          try { bot.setControlState(strafe, true); } catch (e) {}
          lastStrafeAt = Date.now();
        }

        // Critical hit: jump ke fall me attack.
        if (bot.entity.onGround && Math.random() < 0.4) {
          try { bot.setControlState('jump', true); } catch (e) {}
          setTimeout(() => { try { bot.setControlState('jump', false); } catch (e) {} }, 110);
        }

        if (Date.now() - lastAttackAt >= attackCooldownMs()) {
          lastAttackAt = Date.now();
          try { bot.attack(target); attacked++; } catch (e) {}
        }
      }

      await sleep(50);
    }
  } finally {
    fightActive = false;
    clearMoveControls();
  }
  return attacked > 0;
}

// Paas ka sabse khatarnak hostile mob dhundo (players alag handle hote hain).
function findThreat(radius = 14, opts = {}) {
  if (!bot || !bot.entity || !bot.entities) return null;
  const p = bot.entity.position;
  const skipSleeping = opts.skipSleeping !== false;
  return bot.nearestEntity((e) =>
    e && e.type === 'mob' && HOSTILE_MOBS.has(e.name) && e.position && e.isValid &&
    (!skipSleeping || e.name !== 'enderman') &&
    e.position.distanceTo(p) <= radius
  );
}

function nearestPlayerEntity(radius = 16) {
  if (!bot || !bot.entity) return null;
  return bot.nearestEntity((e) =>
    e && e.type === 'player' && e.username && e.username !== bot.username &&
    e.position && e.position.distanceTo(bot.entity.position) <= radius
  );
}

function hasFoodItem() {
  if (!bot) return false;
  return bot.inventory.items().some((i) =>
    /cooked_|bread|baked_potato|apple|carrot|melon_slice|sweet_berries|glow_berries|beef|porkchop|mutton|chicken|rabbit|rotten_flesh/.test(i.name)
  );
}

// Khatarnak mob (creeper/warden) se door bhaago — melee me marna bewakoofi hai.
async function fleeFrom(threat, ms = 2400) {
  if (!bot || !bot.entity || !threat || !threat.position) return false;
  if (Date.now() - lastFleeAt < 2500) return false;
  lastFleeAt = Date.now();
  fightToken++;
  try { if (bot.pathfinder) bot.pathfinder.setGoal(null); } catch (e) {}
  const p = bot.entity.position;
  const dx = p.x - threat.position.x;
  const dz = p.z - threat.position.z;
  const len = Math.hypot(dx, dz) || 1;
  const target = new Vec3(p.x + (dx / len) * 12, p.y, p.z + (dz / len) * 12);
  log(`flee: ${threat.name} se door bhaag raha hoon`);
  try { await bot.lookAt(target, true); } catch (e) {}
  const end = Date.now() + ms;
  try {
    bot.setControlState('forward', true);
    bot.setControlState('sprint', true);
  } catch (e) {}
  while (Date.now() < end && bot && bot.entity) {
    // Rasta upar hai to jump, warna seedha bhaago.
    try {
      if (bot.entity.onGround && frontBlocked()) bot.setControlState('jump', true);
      else bot.setControlState('jump', false);
    } catch (e) {}
    await sleep(100);
  }
  clearMoveControls();
  if (typeof bot.health === 'number' && bot.health <= 10) await tryEat();
  return true;
}

// Bhookh lage aur khana na ho to paas ka janwar maar ke raw food khao.
async function huntFood() {
  if (!bot || !bot.entity || !ensurePathfinder()) return false;
  if (Date.now() - lastFoodHuntAt < 15000) return false;
  const animals = new Set(['cow', 'pig', 'sheep', 'chicken', 'rabbit', 'mooshroom']);
  const ent = bot.nearestEntity((e) =>
    e && e.type === 'mob' && animals.has(e.name) && e.position && e.isValid &&
    e.position.distanceTo(bot.entity.position) <= 24
  );
  if (!ent) return false;
  lastFoodHuntAt = Date.now();
  const id = ent.id;
  log(`food: hunting ${ent.name} for food`);
  await proFight(() => bot.entities[id], { maxMs: 15000, retreatHealth: 5 });
  await collectNearbyItems(6);
  return true;
}

// Ghar (EssentialsX homes h1/h2/h3) par safe jao.
async function goSafeHome(reason) {
  if (!bot || !bot.entity) return false;
  if (Date.now() - lastHomeSafeAt < 60000) return false;
  lastHomeSafeAt = Date.now();
  stopGrind();
  stopWood();
  stopAreaMine();
  log(`safehome: ${reason} (hp=${bot.health}, food=${bot.food}, pos=${bot.entity.position.toString()})`);
  // h2 = snow-free base (crafting table/chest ke paas). h1 snowy forest hai,
  // isliye use sirf fallback rakha hai.
  for (const h of ['h2', 'h1', 'h3']) {
    if (!bot || !bot.entity) return false;
    const cool = homeCooldown.get(h) || 0;
    if (Date.now() < cool) {
      log(`safehome: ${h} desync ke liye cooldown me hai, skip`);
      continue;
    }
    doCommand('home', h);
    await sleep(3500);
    if (!bot || !bot.entity) return false;
    lastHomeUsed = h;
    lastHomePos = bot.entity.position.clone();
    if (!findThreat(9) && !nearestPlayerEntity(14)) {
      await ensureGear(false, { allowRejoin: false });
      await tryEat();
      log(`safehome: safe at home ${h}`);
      return true;
    }
  }
  return false;
}

// Spawn par bar-bar maut (player/mob camp) — ghar bhaago, warna door bhaago.
async function escapeSpawnCamp(reason = 'spawn camp') {
  if (!bot || !bot.entity) return false;
  log(`spawn camp escape: ${reason}`);
  queueChat('Spawn pe camp ho raha hai, main safe jagah bhaag raha hoon...');
  if (await goSafeHome(reason)) return true;
  if (!bot || !bot.entity) return false;

  const p = bot.entity.position.clone();
  const angle = Math.random() * Math.PI * 2;
  const tx = p.x + Math.cos(angle) * 90;
  const tz = p.z + Math.sin(angle) * 90;
  log(`spawn camp escape: running to ${Math.round(tx)},${Math.round(p.y)},${Math.round(tz)}`);
  try {
    await gotoGoal(new pathfinderLib.goals.GoalNear(tx, p.y, tz, 2), 30000);
  } catch (e) {}
  if (bot && bot.entity && bot.entity.position.distanceTo(p) < 12) {
    try { await bot.lookAt(new Vec3(tx, p.y, tz), true); } catch (e) {}
    try {
      bot.setControlState('forward', true);
      bot.setControlState('sprint', true);
    } catch (e) {}
    await sleep(5000);
    clearMoveControls();
  }
  log(`spawn camp escape done at ${bot && bot.entity ? bot.entity.position.toString() : '?'}`);
  await ensureGear(false, { allowRejoin: false });
  return true;
}

function doPvp(name) {
  const targetName = String(name || '').replace(/[^a-zA-Z0-9_]/g, '');
  if (!targetName) {
    queueChat('PvP ke liye naam bolo, jaise: pvp AyaanXDeathh');
    return;
  }
  if (bot && targetName.toLowerCase() === bot.username.toLowerCase()) return;
  const target = getPlayerEntity(targetName);
  if (!target) {
    queueChat(`${targetName} dikh nahi raha, pehle paas aao.`);
    return;
  }
  if (!ensurePathfinder()) return;
  currentTask = { type: 'pvp', target: targetName, startedAt: Date.now() };
  log(`pvp: fighting ${targetName}`);
  queueChat(`PvP mode on: ${targetName}, aa ja!`);
  void (async () => {
    try {
      await proFight(() => getPlayerEntity(targetName), { maxMs: 60000, retreatHealth: 6 });
      log(`pvp ${targetName} finished`);
    } catch (e) {
      log('pvp error:', e.message);
    } finally {
      if (currentTask && currentTask.type === 'pvp') currentTask = null;
    }
  })();
}

function startGrind(mode, anchor, radius, opts = {}) {
  clearGrindTimer();
  grindGen++;
  grindMode = ['mobs', 'mine', 'farm'].includes(mode) ? mode : 'mobs';
  grindRadius = Math.max(8, Math.min(64, Number(radius) || 24));
  grindAnchor = anchor || (bot && bot.entity ? bot.entity.position.clone() : null);
  grindAuto = !!opts.auto;
  grindBusy = false;
  grindStats.kills = 0;
  grindStats.mined = 0;
  grindStats.harvested = 0;
  grindStats.dug = 0;
  saveState();
  log(`grind started: ${grindMode} anchor=${grindAnchor ? grindAnchor.toString() : '?'} radius=${grindRadius}`);
  void grindLoop(grindGen);
}

function stopGrind() {
  clearGrindTimer();
  grindGen++;
  fightToken++;
  grindMode = null;
  grindAnchor = null;
  grindBusy = false;
  grindAuto = false;
  currentTask = null;
  saveState();
  log(`grind stopped (fights ${grindStats.kills}, mined ${grindStats.mined}, crops ${grindStats.harvested}, dug ${grindStats.dug})`);
}

function resumeGrind() {
  if (!grindMode || !bot || !bot.entity) return;
  if (grindMode === 'mobs') {
    grindAnchor = bot.entity.position.clone();
  } else if (grindAnchor && grindAnchor.distanceTo(bot.entity.position) > 128) {
    log(`grind anchor too far (${Math.round(grindAnchor.distanceTo(bot.entity.position))} blocks), stopping grind`);
    stopGrind();
    return;
  }
  log(`resuming grind: ${grindMode}`);
  startGrind(grindMode, grindAnchor, grindRadius, { auto: grindAuto });
}

async function grindLoop(gen) {
  if (gen !== grindGen || !grindMode || !bot || !bot.entity) return;
  if (grindBusy) return;
  grindBusy = true;
  try {
    // Har cycle se pehle survival check.
    if (typeof bot.food === 'number' && bot.food <= 16) await tryEat();
    if (grindMode === 'mobs') await grindMobsOnce();
    else if (grindMode === 'mine') await grindMineOnce();
    else if (grindMode === 'farm') await grindFarmOnce();
    await grindAntiStuck(gen);
  } catch (e) {
    log('grind error:', e && e.message ? e.message : e);
  } finally {
    grindBusy = false;
  }
  if (gen === grindGen && grindMode && bot && bot.entity) {
    clearGrindTimer();
    grindTimer = setTimeout(() => { void grindLoop(gen); }, 80);
  }
}

// Grind me bot ek hi jagah phansa rahe to nikal do.
async function grindAntiStuck(gen) {
  if (!bot || !bot.entity) return;
  const p = bot.entity.position;
  const key = `${Math.round(p.x)},${Math.round(p.y)},${Math.round(p.z)}`;
  if (grindAntiStuck.key !== key) {
    grindAntiStuck.key = key;
    grindAntiStuck.same = 0;
    return;
  }
  grindAntiStuck.same = (grindAntiStuck.same || 0) + 1;
  if (grindAntiStuck.same >= 15) {
    grindAntiStuck.same = 0;
    grindAntiStuck.key = '';
    log('grind: stuck for a while, unsticking');
    try { bot.pathfinder.setGoal(null); } catch (e) {}
    if (gen === grindGen) await unstick();
  }
}

async function grindMobsOnce() {
  if (!ensurePathfinder() || !bot.entity) return;
  const anchor = grindAnchor || bot.entity.position;
  // Ye mobs melee me maut la sakte hain — auto-defend inhe flee karta hai.
  const AVOID_MELEE = ['creeper', 'warden', 'ravager', 'ghast', 'blaze', 'witch', 'piglin_brute', 'enderman', 'breeze'];
  const findMob = () => bot.nearestEntity((e) =>
    e && e.type === 'mob' && HOSTILE_MOBS.has(e.name) && e.position && e.isValid &&
    e.position.distanceTo(anchor) <= grindRadius &&
    !AVOID_MELEE.includes(e.name)
  );
  let ent = findMob();

  // Zameen par pada loot pehle utha lo.
  const drops = Object.values(bot.entities).filter((e) =>
    e && e !== bot.entity && e.position &&
    (e.name === 'item' || e.entityType === 'item') &&
    e.position.distanceTo(bot.entity.position) <= 12
  );
  if (drops.length >= 4) {
    await collectNearbyItems(12);
    if (!ent) ent = findMob();
  }

  if (!ent) {
    // Mob nahi mila: anchor ke paas raho ya naya area scout karo.
    if (Date.now() - (grindMobsOnce.lastWander || 0) > 6000) {
      grindMobsOnce.lastWander = Date.now();
      const distToAnchor = bot.entity.position.distanceTo(anchor);
      log(`grind: no mobs, ${distToAnchor > grindRadius * 0.7 ? 'returning to anchor' : 'scouting new spot'}`);
      try {
        if (distToAnchor > grindRadius * 0.7) {
          await gotoGoal(new pathfinderLib.goals.GoalNear(anchor.x, anchor.y, anchor.z, 4), 12000);
        } else {
          const angle = Math.random() * Math.PI * 2;
          const dist = 8 + Math.random() * 14;
          await gotoGoal(new pathfinderLib.goals.GoalNear(
            anchor.x + Math.cos(angle) * dist,
            anchor.y,
            anchor.z + Math.sin(angle) * dist,
            3
          ), 12000);
        }
      } catch (e) {}
    }
    return;
  }

  currentTask = { type: 'grind-mobs', target: ent.name, startedAt: Date.now() };
  log(`grind: attacking ${ent.name} (hp ${bot.health})`);
  try {
    await equipBestWeapon();
    const hit = await proFight(findMob, { maxMs: 25000, retreatHealth: 9, anchor });
    if (hit) grindStats.kills++;
    await collectNearbyItems(12);
  } catch (e) {
    log('grind mob error:', e.message);
  } finally {
    currentTask = null;
  }
}

// Ore ki value ke hisaab se priority (diamond/emerald pehle).
const ORE_PRIORITY = [
  'ancient_debris',
  'diamond_ore', 'deepslate_diamond_ore',
  'emerald_ore', 'deepslate_emerald_ore',
  'gold_ore', 'deepslate_gold_ore',
  'iron_ore', 'deepslate_iron_ore',
  'lapis_ore', 'deepslate_lapis_ore',
  'redstone_ore', 'deepslate_redstone_ore',
  'copper_ore', 'deepslate_copper_ore',
  'coal_ore', 'deepslate_coal_ore',
  'nether_quartz_ore', 'nether_gold_ore',
];

function oreScore(name) {
  const i = ORE_PRIORITY.indexOf(name);
  return i === -1 ? 999 : i;
}

// Andhere me torch laga do (mining grind ke liye).
async function maybePlaceTorch() {
  if (!bot || !bot.entity) return;
  const p = bot.entity.position.floored();
  const here = bot.blockAt(p);
  if (here && typeof here.light === 'number' && here.light >= 8) return;
  const torch = bot.inventory.items().find((i) => i.name === 'torch');
  if (!torch) return;
  const ground = bot.blockAt(p.offset(0, -1, 0));
  if (!ground || ground.boundingBox !== 'block') return;
  if (isProtectedPos(p)) return; // owner ke build ke andar torch nahi
  try {
    await bot.equip(torch, 'hand');
    await bot.placeBlock(ground, new Vec3(0, 1, 0));
    log('grind: placed torch');
  } catch (e) {}
}

// Ore na mile to aage 1x2 tunnel khodo, taaki naye ores expose ho.
async function grindTunnelStep() {
  if (!bot || !bot.entity) return;
  const p = bot.entity.position;
  if (!grindTunnelStep.dir || Date.now() - (grindTunnelStep.dirAt || 0) > 5 * 60 * 1000) {
    const dirs = [[1, 0], [-1, 0], [0, 1], [0, -1]];
    grindTunnelStep.dir = dirs[Math.floor(Math.random() * dirs.length)];
    grindTunnelStep.dirAt = Date.now();
    grindTunnelStep.len = 0;
  }

  await equipBestTool('pickaxe');

  const [dx, dz] = grindTunnelStep.dir;
  const feet = new Vec3(Math.floor(p.x) + dx, Math.floor(p.y), Math.floor(p.z) + dz);
  let dug = 0;
  for (const pos of [feet, feet.offset(0, 1, 0)]) {
    const b = bot.blockAt(pos);
    if (!b || b.boundingBox !== 'block') continue;
    if (!b.diggable) continue;
    if (/lava|water/.test(b.name)) continue;
    if (isProtectedPos(b.position) || isBuildBlockName(b.name)) continue;
    const below = bot.blockAt(pos.offset(0, -1, 0));
    if (below && /lava/.test(below.name)) continue;
    try {
      await bot.dig(b);
      dug++;
    } catch (e) {}
  }

  if (!dug) {
    // Deewar/bedrock/lava — direction badlo.
    grindTunnelStep.dir = null;
    await wanderRandom(6);
    return;
  }

  grindStats.dug += dug;
  grindStats.mined += dug;
  try { await walkToward(feet, 1200); } catch (e) {}
  await collectNearbyItems(5);
  await maybePlaceTorch();
}

async function grindMineOnce() {
  if (!ensurePathfinder() || !bot.entity) return;
  const anchor = grindAnchor || bot.entity.position;
  const positions = bot.findBlocks({
    matching: (b) => b && ORE_NAMES.has(b.name),
    maxDistance: grindRadius,
    count: 96,
  });
  const candidates = positions
    .filter((p) => p.distanceTo(anchor) <= grindRadius)
    .filter((p) => !isGrindBlacklisted(p))
    .map((p) => ({ p, b: bot.blockAt(p) }))
    .filter((c) => c.b && ORE_NAMES.has(c.b.name));

  if (!candidates.length) {
    if (Date.now() - (grindMineOnce.lastEmptyLog || 0) > 20000) {
      grindMineOnce.lastEmptyLog = Date.now();
      log('grind: no ores nearby, digging explore tunnel');
    }
    await grindTunnelStep();
    return;
  }

  // Pehle valuable ore (diamond/emerald/gold) within reach, warna sabse paas wala.
  const valuable = candidates.filter((c) =>
    oreScore(c.b.name) <= 4 && c.p.distanceTo(bot.entity.position) <= 32
  );
  const pool = valuable.length ? valuable : candidates;
  pool.sort((a, b) => a.p.distanceTo(bot.entity.position) - b.p.distanceTo(bot.entity.position));
  const { p: pos, b: block } = pool[0];

  currentTask = { type: 'grind-mine', target: block.name, startedAt: Date.now() };
  try {
    await gotoGoal(new pathfinderLib.goals.GoalNear(pos.x, pos.y, pos.z, 1), 15000);
    const current = bot.blockAt(pos);
    if (current && current.name === block.name && !isProtectedPos(current.position) && !isBuildBlockName(current.name)) {
      await equipBestTool('pickaxe');
      await bot.dig(current);
      grindStats.mined++;
      log(`grind mined ${block.name} at ${pos}`);
      await sleep(100);
      await collectNearbyItems(6);
      await maybePlaceTorch();
    }
  } catch (e) {
    blacklistGrindPos(pos);
    log('grind mine error:', e.message);
  } finally {
    currentTask = null;
  }
}

async function grindFarmOnce() {
  if (!ensurePathfinder() || !bot.entity) return;
  const anchor = grindAnchor || bot.entity.position;
  const positions = bot.findBlocks({
    matching: (b) => b && CROPS[b.name] != null && b.metadata >= CROPS[b.name],
    maxDistance: grindRadius,
    count: 64,
  });
  const candidates = positions
    .filter((p) => p.distanceTo(anchor) <= grindRadius)
    .filter((p) => !isGrindBlacklisted(p))
    .sort((a, b) => a.distanceTo(bot.entity.position) - b.distanceTo(bot.entity.position))
    .slice(0, 6);

  for (const pos of candidates) {
    const block = bot.blockAt(pos);
    if (!block || CROPS[block.name] == null || block.metadata < CROPS[block.name]) continue;

    currentTask = { type: 'grind-farm', target: block.name, startedAt: Date.now() };
    try {
      await gotoGoal(new pathfinderLib.goals.GoalNear(pos.x, pos.y, pos.z, 1), 15000);
      const current = bot.blockAt(pos);
      if (!current || CROPS[current.name] == null || current.metadata < CROPS[current.name]) continue;
      if (isProtectedPos(current.position) || isBuildBlockName(current.name)) continue;

      await bot.dig(current);
      grindStats.harvested++;
      log(`grind harvested ${current.name} at ${pos}`);
      await sleep(250);

      const seedName = SEED_FOR[current.name];
      const below = bot.blockAt(pos.offset(0, -1, 0));
      if (seedName && below) {
        const seed = bot.inventory.items().find((i) => i.name === seedName);
        if (seed) {
          try {
            await bot.equip(seed, 'hand');
            await bot.placeBlock(below, new Vec3(0, 1, 0));
          } catch (e) {
            log('replant error:', e.message);
          }
        }
      }
      await collectNearbyItems(5);
    } catch (e) {
      blacklistGrindPos(pos);
      log('grind farm error:', e.message);
    } finally {
      currentTask = null;
    }
  }
  await collectNearbyItems(6);
}

function doGrind(args) {
  const raw = String(args.mode || args.type || '').toLowerCase();
  let mode = 'mobs';
  if (/mine|mining|ore|khodo|khan/.test(raw)) mode = 'mine';
  else if (/farm|crop|kheti|khet/.test(raw)) mode = 'farm';
  else if (/mob|kill|fight|hostile|grind/.test(raw)) mode = 'mobs';

  const x = Number(args.x);
  const y = Number(args.y);
  const z = Number(args.z);
  const anchor = [x, y, z].every(Number.isFinite)
    ? new Vec3(x, y, z)
    : (bot && bot.entity ? bot.entity.position.clone() : null);

  startGrind(mode, anchor, Number(args.radius) || 24);
}

// ===== minebot-main style tasks: mine 3x3 / boxmine / deposit / status =====
let tunnelGen = 0;
let tunnelBusy = false;
let roomGen = 0;
let roomBusy = false;

function stopAreaMine() {
  tunnelGen++;
  roomGen++;
  tunnelBusy = false;
  roomBusy = false;
}

function canDigBlock(b) {
  if (!b || b.boundingBox !== 'block' || !b.diggable) return false;
  if (isProtectedPos(b.position)) return false;
  if (isBuildBlockName(b.name)) return false;
  return !/bedrock|obsidian|lava|water|chest|barrel|furnace|crafting_table|torch|sign|ladder|glass|door|_bed$|shulker/.test(b.name);
}

async function digColumnAt(pos, height) {
  let dug = 0;
  for (let dy = 0; dy < height; dy++) {
    if (!bot || !bot.entity) break;
    const b = bot.blockAt(pos.offset(0, dy, 0));
    if (!canDigBlock(b)) continue;
    const eye = bot.entity.position.offset(0, bot.entity.height || 1.62, 0);
    if (b.position.distanceTo(eye) > 4.2) break;
    try {
      await bot.dig(b, true);
      dug++;
    } catch (e) {}
    await sleep(25);
  }
  return dug;
}

// "mine 3x3" — seedha tunnel: cross-section saaf karo, phir aage badho.
async function doTunnel(args) {
  if (!ensurePathfinder() || !bot || !bot.entity) return;
  const width = Math.max(1, Math.min(5, Number(args.width) || 3));
  const height = Math.max(2, Math.min(4, Number(args.height) || 3));
  const steps = Math.max(4, Math.min(512, Number(args.count) || 64));
  const half = Math.floor((width - 1) / 2);

  stopGrind();
  stopWood();
  const gen = ++tunnelGen;
  tunnelBusy = true;
  currentTask = { type: 'tunnel', target: `${width}x${height}`, startedAt: Date.now() };
  log(`tunnel start: ${width}x${height}, ${steps} steps`);

  const dirs = [[1, 0], [-1, 0], [0, 1], [0, -1]];
  let dir = dirs[Math.floor(Math.random() * dirs.length)];
  let mined = 0;
  let blocked = 0;
  const startY = bot.entity.position.y;

  try {
    await equipBestTool('pickaxe');
    for (let step = 0; step < steps; step++) {
      if (gen !== tunnelGen || !bot || !bot.entity) break;

      // Tunnel ke beech me 4+ block neeche gir gaya = cave me bhatak raha hai, band karo.
      if (bot.entity.position.y < startY - 4) {
        log('tunnel: fell too deep, stopping (surface ke liye "surface" bolo)');
        break;
      }

      const p = bot.entity.position.floored();
      const perp = [-dir[1], dir[0]];
      let dug = 0;

      for (let dx = -half; dx <= half; dx++) {
        const col = new Vec3(
          p.x + dir[0] + perp[0] * dx,
          p.y,
          p.z + dir[1] + perp[1] * dx
        );
        dug += await digColumnAt(col, height);
      }

      if (!dug) {
        const front = new Vec3(p.x + dir[0], p.y, p.z + dir[1]);
        const solid = (b) => !!b && b.boundingBox === 'block';
        // Aage pehle se khula hai (cave/air) — kuch todna nahi, bas aage badho.
        if (!solid(bot.blockAt(front)) && !solid(bot.blockAt(front.offset(0, 1, 0)))) {
          const ground = bot.blockAt(front.offset(0, -1, 0));
          // Aage khadda/cliff hai to mat kudo — direction badlo, warna bot cave me gir ke bhatak jata hai.
          if (!solid(ground)) {
            blocked++;
            dir = dirs[(dirs.findIndex((d) => d[0] === dir[0] && d[1] === dir[1]) + 1) % dirs.length];
            log('tunnel: aage khadda hai, direction change');
            if (blocked > 4) { log('tunnel: jagah kharab hai, stopping'); break; }
            continue;
          }
          await walkToward(front, 450);
          if (step % 8 === 0) await maybePlaceTorch();
          continue;
        }
        blocked++;
        dir = dirs[(dirs.findIndex((d) => d[0] === dir[0] && d[1] === dir[1]) + 1) % dirs.length];
        log('tunnel: blocked, direction change');
        if (blocked > 4) { log("tunnel: can't dig further, stopping"); break; }
        continue;
      }
      blocked = 0;
      mined += dug;
      grindStats.dug += dug;

      await walkToward(new Vec3(p.x + dir[0], p.y, p.z + dir[1]), 900);
      if (step % 6 === 0) await collectNearbyItems(6);
      if (step % 8 === 0) await maybePlaceTorch();
      if (typeof bot.food === 'number' && bot.food <= 14) await tryEat();
    }
    log(`tunnel done: ${mined} blocks at ${bot && bot.entity ? bot.entity.position.toString() : '?'}`);
  } catch (e) {
    log('tunnel error:', e && e.message ? e.message : e);
  } finally {
    tunnelBusy = false;
    if (gen === tunnelGen) currentTask = null;
    await collectNearbyItems(8);
  }
}

// Pillar bana ke upar nikalo (pathfinder niche cave me upar ka rasta nahi dhoondh pata).
async function pillarUp(targetY) {
  if (!bot || !bot.entity) return false;
  const scaffold = ['dirt', 'cobblestone', 'stone', 'netherrack', 'andesite', 'diorite', 'granite', 'sand', 'gravel', 'deepslate'];
  let block = null;
  for (const n of scaffold) {
    const it = bot.inventory.items().find((i) => i.name === n);
    if (it && it.count > 0) { block = it; break; }
  }
  if (!block) { log('surface: pillar ke liye block nahi hai (dirt/cobble)'); return false; }
  try { await bot.equip(block, 'hand'); } catch (e) { return false; }

  log(`surface: pillar up from y=${Math.round(bot.entity.position.y)} to ${targetY}`);
  for (let i = 0; i < 80; i++) {
    if (!bot || !bot.entity) return false;
    if (bot.entity.position.y >= targetY - 1) return true;
    const feet = bot.entity.position.floored();
    const below = bot.blockAt(feet.offset(0, -1, 0));
    if (!below || below.boundingBox !== 'block') { log('surface: niche zameen nahi mili, stop'); return false; }

    const head2 = bot.blockAt(feet.offset(0, 2, 0));
    if (head2 && head2.boundingBox === 'block' && head2.diggable &&
        !isProtectedPos(head2.position) && !isBuildBlockName(head2.name)) {
      try { await bot.dig(head2); } catch (e) {}
    }
    // Owner ke build par block rakh ke upar nahi chadhna.
    if (isProtectedPos(feet)) { log('surface: protected build par block nahi rakhta, pillar stop'); return false; }

    try {
      bot.setControlState('jump', true);
      await sleep(240);
      await bot.placeBlock(below, new Vec3(0, 1, 0));
    } catch (e) {
      // place fail ho gaya to agli attempt
    } finally {
      try { bot.setControlState('jump', false); } catch (e) {}
    }
    await sleep(180);
    if (i % 5 === 4) {
      const it = bot.inventory.items().find((x) => x.name === block.name);
      if (!it) { log('surface: blocks khatam'); return false; }
      try { await bot.equip(it, 'hand'); } catch (e) {}
    }
  }
  return bot.entity.position.y >= targetY - 1;
}

// Spawn ke baad bot kisi hole/godown me band ho to khud nikaalo.
async function autoRescue() {
  if (!bot || !bot.entity || !pathfinderReady) return;
  const start = bot.entity.position.clone();
  let ok = false;
  try {
    ok = await gotoGoal(new pathfinderLib.goals.GoalNear(start.x + 3, start.y, start.z + 3, 1), 8000);
  } catch (e) { ok = false; }
  if (ok || start.distanceTo(bot.entity.position) > 2) return;

  // Pathfinder fail hua, par bot chal sakta hai? Seedha 2s manual walk test.
  await walkToward(new Vec3(start.x + 3, start.y, start.z + 3), 2000);
  if (!bot || !bot.entity) return;
  if (start.distanceTo(bot.entity.position) > 1.5) return;

  // Sach me boxed? Feet+head dono solid ya charo taraf 2-high deewar.
  const here = bot.entity.position.floored();
  const feet = bot.blockAt(here);
  const head = bot.blockAt(here.offset(0, 1, 0));
  const embedded = feet && head && feet.boundingBox === 'block' && head.boundingBox === 'block';
  const surrounded = [[1, 0], [-1, 0], [0, 1], [0, -1]].every(([dx, dz]) => {
    const a = bot.blockAt(here.offset(dx, 0, dz));
    const b = bot.blockAt(here.offset(dx, 1, dz));
    return a && b && a.boundingBox === 'block' && b.boundingBox === 'block';
  });
  if (!embedded && !surrounded) return;

  log(`rescue: bot boxed in at ${start.toString()}, digging out`);
  await equipBestTool('pickaxe');
  for (let i = 0; i < 3; i++) {
    if (await digAhead()) {
      await sleep(200);
      if (start.distanceTo(bot.entity.position) > 1.5) { log('rescue: free'); return; }
    }
    try { await bot.look((bot.entity.yaw || 0) + Math.PI / 2, 0, true); } catch (e) {}
  }
  log('rescue: digging nahi chala, pillar up');
  await pillarUp(start.y + 8);

  if (start.distanceTo(bot.entity.position) > 2) return;
  // Aakhri rasta: server ka /spawn — pond/hole me phansa bot yahan se pakka nikal jata hai.
  log('rescue: kuch kaam nahi aaya, /spawn bhej raha hoon');
  doCommand('spawn');
  await sleep(5000);
  log(`rescue: /spawn ke baad position ${bot && bot.entity ? bot.entity.position.toString() : '?'}`);
}

// Chunk desync se bot ek hi jagah server-teleport loop me phans jata hai.
// /spawn door jaakar chunks unload karao, phir home wapas — server fresh
// block data bhejta hai aur trap khatam ho jata hai.
async function escapeDesync(reason) {
  if (!bot || !bot.entity || desyncEscaping) return;
  desyncEscaping = true;
  const at = bot.entity.position.clone();
  lastDesyncEscapeAt = Date.now();
  try {
    log(`desync: ${reason} at ${at.toString()} — safe home par nikal raha hoon`);
    markDesyncSpot(at);
    // Jis home par ye trap hua use 10 min ke liye avoid karo.
    if (lastHomeUsed && lastHomePos && at.distanceTo(lastHomePos) < 8) {
      homeCooldown.set(lastHomeUsed, Date.now() + 600000);
      log(`desync: home ${lastHomeUsed} 10 min ke liye avoid`);
    }
    clearMoveControls();
    stopGrind();
    stopWood();
    stopAreaMine();
    stopAutoWork('desync');
    try { bot.pathfinder.setGoal(null); } catch (e) {}

    // Pehle h2 (snow-free base). Wahan bhi teleport na ho to /spawn.
    doCommand('home', 'h2');
    await sleep(5500);
    if (!bot || !bot.entity) return;
    desyncTpTimes = [];
    desyncLastY = null;
    if (at.distanceTo(bot.entity.position) < 20) {
      log('desync: h2 ne bhi nahi khola, /spawn ja raha hoon');
      doCommand('spawn');
      await sleep(6500);
      if (!bot || !bot.entity) return;
    }
    lastHomePos = bot.entity.position.clone();
    lastHomeUsed = 'h2';
    log(`desync: escaped at ${bot.entity.position.toString()}`);
  } catch (e) {
    log('desync escape error:', e && e.message ? e.message : e);
  } finally {
    setTimeout(() => { desyncEscaping = false; }, 8000);
  }
}

// "surface" — cave/hole me phansa bot ko upar zameen par le jao (pillar up).
async function doSurface() {
  if (!ensurePathfinder() || !bot || !bot.entity) return;
  const p = bot.entity.position.floored();
  if (p.y > 62) {
    log(`surface: already upar hoon (y=${Math.round(p.y)})`);
    queueChat(`Main pehle se upar hoon (y=${Math.round(p.y)}).`);
    return;
  }

  currentTask = { type: 'surface', startedAt: Date.now() };
  log(`surface: climbing from y=${Math.round(p.y)}`);
  queueChat('Upar aa raha hoon, ek minute.');
  try {
    const targetY = Math.min(140, Math.round(p.y) + 40);
    // Pehle normal path (seedhi/khaali jagah ho to), warna pillar.
    try { await gotoGoal(new pathfinderLib.goals.GoalNear(p.x, p.y + 3, p.z, 1), 6000); } catch (e) {}
    if (bot.entity.position.y < 62) await pillarUp(targetY);
    const y = bot.entity.position.y;
    log(`surface done: y=${Math.round(y)}`);
    queueChat(y > 62 ? `Upar aa gaya (y=${Math.round(y)}).` : `Sirf y=${Math.round(y)} tak aa paya, upar rasta band hai.`);
  } catch (e) {
    log('surface error:', e && e.message ? e.message : e);
  } finally {
    if (currentTask && currentTask.type === 'surface') currentTask = null;
  }
}

// "boxmine" / "mine room 7" — paas me kamra khod do.
async function doRoomMine(args) {
  if (!ensurePathfinder() || !bot || !bot.entity) return;
  const size = Math.max(3, Math.min(15, Number(args.size) || 5));
  const height = Math.max(2, Math.min(6, Number(args.height) || 3));
  stopGrind();
  stopWood();
  const gen = ++roomGen;
  roomBusy = true;
  const origin = bot.entity.position.floored();

  // Centre se bahar ki taraf khodo, taaki bot hamesha khuli jagah pe khada rahe.
  const cols = [];
  for (let dx = 0; dx < size; dx++) {
    for (let dz = 0; dz < size; dz++) {
      for (const sx of dx === 0 ? [0] : [dx, -dx]) {
        for (const sz of dz === 0 ? [0] : [dz, -dz]) cols.push([sx, sz]);
      }
    }
  }
  cols.sort((a, b) => (a[0] * a[0] + a[1] * a[1]) - (b[0] * b[0] + b[1] * b[1]));

  currentTask = { type: 'roommine', target: `${size}x${size}x${height}`, startedAt: Date.now() };
  log(`roommine start: ${size}x${size}x${height}`);

  let mined = 0;
  try {
    await equipBestTool('pickaxe');
    for (const [dx, dz] of cols) {
      if (gen !== roomGen || !bot || !bot.entity) break;
      const col = new Vec3(origin.x + dx, origin.y, origin.z + dz);
      let dug = await digColumnAt(col, height);
      if (!dug) {
        // Reach me nahi hai: paas ja ke dobara try karo.
        try { await gotoGoal(new pathfinderLib.goals.GoalNear(col.x, col.y + 1, col.z, 1), 5000); } catch (e) {}
        dug = await digColumnAt(col, height);
      }
      mined += dug;
      grindStats.dug += dug;
      if (mined && mined % 24 < dug) await collectNearbyItems(6);
      if (typeof bot.food === 'number' && bot.food <= 14) await tryEat();
    }
    log(`roommine done: ${mined} blocks`);
    queueChat(`Kamra khod diya (${size}x${size}x${height}, ${mined} blocks).`);
  } catch (e) {
    log('roommine error:', e && e.message ? e.message : e);
  } finally {
    roomBusy = false;
    if (gen === roomGen) currentTask = null;
    await collectNearbyItems(8);
  }
}

// minebot style "status" report.
function doStatus() {
  if (!bot || !bot.entity) return;
  const p = bot.entity.position;
  const hp = typeof bot.health === 'number' ? Math.round(bot.health) : '?';
  const food = typeof bot.food === 'number' ? Math.round(bot.food) : '?';
  const dim = bot.game && bot.game.dimension ? bot.game.dimension.replace('minecraft:', '') : '?';
  const grind = grindMode
    ? `${grindMode} (${grindStats.kills}k/${grindStats.mined}m/${grindStats.harvested}c)`
    : 'off';
  const doing = tunnelBusy ? 'tunnel' : roomBusy ? 'room' : (currentTask ? currentTask.type : 'idle');
  const weapon = bestWeapon();
  const gearStr = weapon ? weapon.name : 'no-gear';
  queueChat(`HP ${hp}/20, food ${food}/20, ${dim} ${Math.round(p.x)},${Math.round(p.y)},${Math.round(p.z)} | ${grind} | wood ${countLogs()} | gear ${gearStr} | ${doing}`);
  log(`status: hp=${hp} food=${food} pos=${Math.round(p.x)},${Math.round(p.y)},${Math.round(p.z)} dim=${dim} gear=${gearStr} doing=${doing} inv=${invSummary()}`);
}

// ===== Biome discovery + memory =====
function loadBiomes() {
  if (biomesLoaded) return biomes;
  biomesLoaded = true;
  try {
    if (fs.existsSync(BIOMES_FILE)) {
      const data = JSON.parse(fs.readFileSync(BIOMES_FILE, 'utf8'));
      if (data && typeof data === 'object') biomes = data;
    }
  } catch (e) {
    log('biomes load error:', e.message);
  }
  return biomes;
}

function saveBiomes() {
  try {
    fs.writeFileSync(BIOMES_FILE, JSON.stringify(biomes, null, 2), 'utf8');
  } catch (e) {
    log('biomes save error:', e.message);
  }
}

// ===== World seed + offline knowledge (slime chunks) =====
function loadSeed() {
  let saved = '';
  try { if (fs.existsSync(SEED_FILE)) saved = fs.readFileSync(SEED_FILE, 'utf8').trim(); } catch (e) {}
  if (!/^-?\d+$/.test(saved)) {
    saved = DEFAULT_SEED;
    try { fs.writeFileSync(SEED_FILE, saved + '\n', 'utf8'); } catch (e) {}
  }
  worldSeed = saved;
  return worldSeed;
}

function saveSeed(value) {
  const v = String(value || '').replace(/[^0-9-]/g, '');
  if (!/^-?\d+$/.test(v)) return false;
  worldSeed = v;
  try { fs.writeFileSync(SEED_FILE, v + '\n', 'utf8'); } catch (e) {}
  return true;
}

// Java int (32-bit) wrap — Minecraft ka slime chunk formula int overflow use karta hai.
function i32(n) {
  return Number(BigInt.asIntN(32, BigInt(Math.trunc(n))));
}

function big64(n) {
  return BigInt.asIntN(64, BigInt(n));
}

// Standard Minecraft slime chunk check (seed + chunk coords).
function slimeChunkAt(cx, cz, seedStr) {
  const seedNum = BigInt(seedStr || worldSeed || DEFAULT_SEED);
  const x = Math.trunc(cx);
  const z = Math.trunc(cz);
  // x*x*4987142 aur x*5947611 int me overflow hote hain; z*z*4392871 long hai.
  const t1 = i32(i32(x * x) * 0x4c1906);
  const t2 = i32(x * 0x5ac0db);
  const t3 = BigInt(Math.trunc(z * z)) * 0x4307a7n;
  const t4 = i32(z * 0x5f24f);
  const mixed = big64(big64(seedNum + BigInt(t1) + BigInt(t2) + t3 + BigInt(t4)) ^ 0x3ad8025fn);
  const state = (mixed ^ 0x5deece66dn) & ((1n << 48n) - 1n);
  const next = (state * 0x5deece66dn + 0xbn) & ((1n << 48n) - 1n);
  return Number((next >> 17n) % 10n) === 0;
}

function nearestSlimeChunk(maxChunks = 24) {
  const p = bot && bot.entity ? bot.entity.position : new Vec3(0, 64, 0);
  const pcx = Math.floor(p.x / 16);
  const pcz = Math.floor(p.z / 16);
  let best = null;
  for (let r = 0; r <= maxChunks; r++) {
    for (let dx = -r; dx <= r; dx++) {
      for (let dz = -r; dz <= r; dz++) {
        if (Math.max(Math.abs(dx), Math.abs(dz)) !== r) continue;
        const cx = pcx + dx;
        const cz = pcz + dz;
        if (!slimeChunkAt(cx, cz)) continue;
        const bx = cx * 16 + 8;
        const bz = cz * 16 + 8;
        const dist = Math.hypot(bx - p.x, bz - p.z);
        if (!best || dist < best.dist) best = { cx, cz, x: bx, z: bz, dist: Math.round(dist) };
      }
    }
    if (best && best.dist <= r * 16) break;
  }
  return best;
}

function doSlime() {
  if (!worldSeed) loadSeed();
  const s = nearestSlimeChunk(24);
  if (!s) {
    queueChat(`Slime chunk 24 chunks (${24 * 16} blocks) ke andar nahi mila. Thoda door jao ya seed check karo.`);
    return;
  }
  log(`slime: nearest chunk ${s.cx},${s.cz} at ${s.x},${s.z} (${s.dist} blocks)`);
  queueChat(`Nearest slime chunk: x=${s.x}, z=${s.z} (chunk ${s.cx},${s.cz}), ${s.dist} blocks door. Wahan y=40 ke paas 3x3 room banao.`);
}

// ===== Landmark memory (village / dungeon / portal) =====
const LANDMARK_SETS = {
  village: ['bell', 'composter', 'lectern', 'grindstone', 'smithing_table', 'blast_furnace', 'smoker', 'cartography_table', 'fletching_table', 'loom', 'stonecutter'],
  dungeon: ['spawner', 'mossy_cobblestone'],
  trial_chamber: ['trial_spawner', 'vault'],
  nether_portal: ['nether_portal'],
  end_portal: ['end_portal_frame', 'end_portal'],
};

function loadLandmarks() {
  if (landmarksLoaded) return landmarks;
  landmarksLoaded = true;
  try {
    if (fs.existsSync(LANDMARKS_FILE)) {
      const data = JSON.parse(fs.readFileSync(LANDMARKS_FILE, 'utf8'));
      if (data && typeof data === 'object') landmarks = data;
    }
  } catch (e) {
    log('landmarks load error:', e.message);
  }
  return landmarks;
}

function saveLandmarks() {
  try {
    fs.writeFileSync(LANDMARKS_FILE, JSON.stringify(landmarks, null, 2), 'utf8');
  } catch (e) {
    log('landmarks save error:', e.message);
  }
}

function recordLandmarks(quiet) {
  if (!bot || !bot.entity || !bot.findBlocks) return;
  const now = Date.now();
  if (!quiet && now - lastLandmarkScanAt < 15000) return;
  lastLandmarkScanAt = now;
  loadLandmarks();
  const p = bot.entity.position.floored();
  const dim = bot.game && bot.game.dimension ? bot.game.dimension.replace('minecraft:', '') : '?';
  let found = 0;
  for (const [cat, names] of Object.entries(LANDMARK_SETS)) {
    let positions = [];
    try {
      positions = bot.findBlocks({
        matching: (b) => b && names.includes(b.name),
        maxDistance: 28,
        count: 12,
      });
    } catch (e) { continue; }
    const need = cat === 'village' ? 2 : 1;
    if (positions.length < need) continue;
    const list = landmarks[cat] || (landmarks[cat] = []);
    const near = list.some((l) => Math.abs(l.x - p.x) <= 32 && Math.abs(l.z - p.z) <= 32 && l.dimension === dim);
    if (near) continue;
    list.push({ x: p.x, y: p.y, z: p.z, dimension: dim, foundAt: now });
    if (list.length > 30) list.shift();
    found++;
    log(`landmark: ${cat} at ${p.x},${p.y},${p.z} (${positions.length} blocks)`);
    if (!quiet) queueChat(`Landmark yaad mila: ${cat} @ ${p.x}, ${p.y}, ${p.z}`);
  }
  if (found) saveLandmarks();
}

function nearestLandmark() {
  loadLandmarks();
  if (!bot || !bot.entity) return null;
  const p = bot.entity.position;
  let best = null;
  for (const [cat, list] of Object.entries(landmarks)) {
    for (const l of list || []) {
      const d = Math.hypot(l.x - p.x, l.z - p.z);
      if (!best || d < best.dist) best = { cat, ...l, dist: Math.round(d) };
    }
  }
  return best;
}

function doLandmarks() {
  loadLandmarks();
  const cats = Object.keys(landmarks).filter((c) => (landmarks[c] || []).length);
  if (!cats.length) {
    queueChat('Abhi koi landmark yaad nahi hai. "explore 10" bolo, main village/dungeon scan karunga.');
    return;
  }
  const p = bot && bot.entity ? bot.entity.position : null;
  const parts = [];
  for (const cat of cats) {
    const list = landmarks[cat].slice().sort((a, b) => (p ? Math.hypot(a.x - p.x, a.z - p.z) - Math.hypot(b.x - p.x, b.z - p.z) : 0));
    const l = list[0];
    parts.push(`${cat} @ ${l.x},${l.z}${p ? ` (${Math.round(Math.hypot(l.x - p.x, l.z - p.z))}b)` : ''}`);
  }
  queueChat(`Yaad hai: ${parts.slice(0, 5).join(' | ')}`);
}

function doWhere() {
  if (!bot || !bot.entity) return;
  if (!worldSeed) loadSeed();
  const p = bot.entity.position;
  const biome = biomeNameAt(p) || 'unknown';
  const dim = bot.game && bot.game.dimension ? bot.game.dimension.replace('minecraft:', '') : '?';
  const night = isNight() ? 'raat' : 'din';
  const lm = nearestLandmark();
  const lmStr = lm ? `, nearest ${lm.cat} ${lm.dist}b` : '';
  queueChat(`Main ${biome} me hoon @ ${Math.round(p.x)},${Math.round(p.y)},${Math.round(p.z)} (${dim}, ${night})${lmStr}. Seed ${worldSeed}.`);
  log(`where: ${biome} ${p.toString()} dim=${dim}`);
}

function isNight() {
  const t = bot && bot.time ? bot.time.timeOfDay : null;
  return typeof t === 'number' && t >= 13000 && t <= 23000;
}

function onlinePlayerNames() {
  if (!bot || !bot.players) return [];
  const isBotName = (n) =>
    /^(ayaanxbot\d*|xpfarmer|ayaanxcloudtest\d*|ayaanxki?t?test\d*)$/i.test(n) ||
    CONFIG.botNames.some((b) => b.toLowerCase() === n.toLowerCase());
  return Object.keys(bot.players).filter((n) => n && n !== bot.username && !isBotName(n));
}


function biomeNameAt(pos) {
  const bp = pos.floored();
  try {
    const b = bot.blockAt(bp);
    const bi = b && b.biome;
    if (bi) {
      const raw = typeof bi === 'string' ? bi : (bi.name || bi.displayName || '');
      if (raw) return String(raw).replace('minecraft:', '');
      if (typeof bi === 'object' && typeof bi.id === 'number' && bot.registry && bot.registry.biomes) {
        const entry = bot.registry.biomes[bi.id];
        const nm = entry && (entry.name || entry.displayName);
        if (nm) return String(nm).replace('minecraft:', '');
      }
    }
    // Fallback: chunk column se biome id nikaalo.
    const col = bot.world && bot.world.getColumnAt ? bot.world.getColumnAt(bp) : null;
    if (col && typeof col.getBiome === 'function' && bot.registry && bot.registry.biomes) {
      let id = null;
      try { id = col.getBiome(bp.x & 15, bp.y, bp.z & 15); } catch (e) { id = null; }
      if (typeof id === 'number') {
        const entry = bot.registry.biomes[id] || (bot.registry.biomesArray || [])[id];
        const nm = entry && (entry.name || entry.displayName);
        if (nm) return String(nm).replace('minecraft:', '');
      }
    }
  } catch (e) {}
  return null;
}

// Naya biome mile to file me coords ke sath yaad rakho. Naya mila to true.
function recordBiome(quiet) {
  loadBiomes();
  if (!bot || !bot.entity) return false;
  const p = bot.entity.position.floored();
  const name = biomeNameAt(p);
  if (!name || name === 'unknown' || name === 'the_void') return false;
  if (biomes[name]) return false;
  const dim = bot.game && bot.game.dimension ? bot.game.dimension.replace('minecraft:', '') : '?';
  biomes[name] = { x: p.x, y: p.y, z: p.z, dimension: dim, foundAt: Date.now() };
  saveBiomes();
  const count = Object.keys(biomes).length;
  log(`biome discovered: ${name} at ${p.x},${p.y},${p.z} (${dim}) total=${count}`);
  if (!quiet) queueChat(`Naya biome mila: ${name} @ ${p.x},${p.y},${p.z} (${count} biomes yaad hai)`);
  return true;
}

// "explore" / "biome dhoondo" — ghoom ke naye biome discover karo aur coords yaad rakho.
async function doExplore(args, job) {
  if (!ensurePathfinder() || !bot || !bot.entity) return;
  const minutes = Math.max(1, Math.min(60, Number(args.minutes) || 5));
  stopGrind();
  stopWood();
  exploreGen++;
  const gen = exploreGen;
  exploreBusy = true;
  currentTask = { type: 'explore', startedAt: Date.now() };
  const until = Date.now() + minutes * 60000;
  log(`explore start: ${minutes} min tak ghoomunga (biomes: ${Object.keys(loadBiomes()).length})`);
  queueChat(`Chal biome dhoondne nikalta hoon (${minutes} min).`);

  let found = 0;
  try {
    recordBiome(true);
    recordTreesNearby(32);
    let rounds = 0;
    while (gen === exploreGen && Date.now() < until) {
      if (!bot || !bot.entity) {
        await sleep(2000);
        continue;
      }
      rounds++;
      const p = bot.entity.position;
      const angle = Math.random() * Math.PI * 2;
      const dist = 14 + Math.random() * 14;
      const target = new Vec3(p.x + Math.cos(angle) * dist, p.y, p.z + Math.sin(angle) * dist);
      let moved = false;
      if (inWaterNow()) {
        await swimToward(target, 2200);
        moved = true;
      } else {
        try {
          moved = await gotoGoal(new pathfinderLib.goals.GoalNear(target.x, target.y, target.z, 3), 15000);
        } catch (e) {
          log('explore move error:', e && e.message ? e.message : e);
        }
      }
      if (!moved && gen === exploreGen) {
        // Path fail hua to manual short walk — phir bhi naya area dekhne ko mile.
        await walkToward(new Vec3(target.x, target.y, target.z), 1400);
        await sleep(400);
      }
      if (gen !== exploreGen) break;
      if (!bot || !bot.entity) {
        await sleep(2000);
        continue;
      }
      const hereNow = bot.entity.position.floored();
      log(`explore pos ${hereNow.x},${hereNow.y},${hereNow.z} biome=${biomeNameAt(hereNow) || '?'}`);
      if (recordBiome()) found++;
      recordTreesNearby(48);
      await collectNearbyItems(6);
      if (typeof bot.food === 'number' && bot.food <= 16) await tryEat();
      if (rounds % 3 === 0) log(`explore: ${Math.round((until - Date.now()) / 1000)}s left, ${Object.keys(biomes).length} biomes, ${Object.keys(loadTrees()).length} trees`);
    }
    log(`explore done: ${found} naye biomes, total ${Object.keys(loadBiomes()).length} biomes / ${Object.keys(loadTrees()).length} trees`);
    queueChat(`Ghoom ke ${found} naye biome mile. Total ${Object.keys(loadBiomes()).length} biomes, ${Object.keys(loadTrees()).length} trees yaad hain.`);
  } catch (e) {
    log('explore error:', e && e.message ? e.message : e);
  } finally {
    exploreBusy = false;
    if (gen === exploreGen) currentTask = null;
  }
}

// "biomes" — kahan kahan ghooma, coords batao.
function doBiomes() {
  loadBiomes();
  const names = Object.keys(biomes);
  if (!names.length) {
    queueChat('Abhi tak koi biome yaad nahi hai — "explore" bolo.');
    return;
  }
  const list = names.slice(-6).map((n) => `${n}(${biomes[n].x},${biomes[n].z})`).join(', ');
  queueChat(`Biomes (${names.length}): ${list}${names.length > 6 ? ' ...' : ''}`);
  log(`biomes list: ${names.join(', ')}`);
}

// ===== Tree memory =====
function loadTrees() {
  if (treesLoaded) return trees;
  treesLoaded = true;
  try {
    if (fs.existsSync(TREES_FILE)) {
      const data = JSON.parse(fs.readFileSync(TREES_FILE, 'utf8'));
      if (data && typeof data === 'object') trees = data;
    }
  } catch (e) {
    log('trees load error:', e.message);
  }
  return trees;
}

function saveTrees() {
  try {
    fs.writeFileSync(TREES_FILE, JSON.stringify(trees, null, 2), 'utf8');
  } catch (e) {
    log('trees save error:', e.message);
  }
}

// Aas-paas ke tree (base log) yaad karo. Naye mile to count return.
function recordTreesNearby(radius = 24) {
  if (!bot || !bot.entity) return 0;
  loadTrees();
  let added = 0;
  let positions = [];
  try {
    positions = bot.findBlocks({
      matching: (b) => b && isTreeLogName(b.name),
      maxDistance: radius,
      count: 96,
    });
  } catch (e) {
    return 0;
  }
  for (const pos of positions) {
    const b = bot.blockAt(pos);
    if (!b) continue;
    const below = bot.blockAt(pos.offset(0, -1, 0));
    if (below && isTreeLogName(below.name)) continue; // sirf base log
    const key = `${pos.x},${pos.y},${pos.z}`;
    if (trees[key]) continue;
    trees[key] = { x: pos.x, y: pos.y, z: pos.z, type: b.name, seenAt: Date.now() };
    added++;
  }
  if (added) {
    saveTrees();
    log(`trees: ${added} naye tree yaad kiye (total ${Object.keys(trees).length})`);
  } else if (radius >= 32) {
    log(`trees: is radius (${radius}) me naya tree nahi mila (total ${Object.keys(trees).length})`);
  }
  return added;
}

// "trees" — yaad kiye hue trees ke coords batao.
function doTrees() {
  loadTrees();
  const list = Object.values(trees);
  if (!list.length) {
    queueChat('Abhi tak koi tree yaad nahi hai — "explore 5" bolo, main ghoom ke yaad rakhta hoon.');
    return;
  }
  if (!bot || !bot.entity) return;
  const p = bot.entity.position;
  const near = list
    .map((t) => ({ t, d: Math.hypot(t.x - p.x, t.z - p.z) }))
    .sort((a, b) => a.d - b.d)
    .slice(0, 6)
    .map((o) => o.t);
  const msg = near.map((t) => `${t.type.replace(/_log$/, '')} ${t.x},${t.y},${t.z}`).join(' | ');
  queueChat(`Trees (${list.length} yaad, paas ke 6): ${msg}`);
  log(`trees list: ${near.map((t) => `${t.x},${t.y},${t.z}`).join(' ')}`);
}

// ===== XpFarmer: ek jagah sneak me 24/7 =====
// Door ke target tak chalna: pathfinder unloaded chunks pe path nahi deta,
// isliye 40-50 block ke chhote steps me chalte hain (chunks khud load hote hain).
async function marchTo(target, gen) {
  let lastLog = 0;
  while (gen === xpFarmerGen && xpFarmerOn && bot && bot.entity) {
    const p = bot.entity.position;
    const d = Math.hypot(target.x - p.x, target.z - p.z);
    const dy = Math.abs(target.y - p.y);
    if (d < 3 && dy < 2.5) return true;
    // Spot ke bilkul upar/neeche khada hoon — seedha y tak rasta dhoondo.
    if (d < 3 && dy >= 2.5) {
      if (ensurePathfinder()) {
        try {
          const okY = await gotoGoal(new pathfinderLib.goals.GoalNear(target.x, target.y, target.z, 2), 45000);
          if (okY && Math.abs(bot.entity.position.y - target.y) < 2.5) return true;
        } catch (e) {}
      }
      if (!marchTo.askedTpAt || Date.now() - marchTo.askedTpAt > 300000) {
        marchTo.askedTpAt = Date.now();
        log(`xp farmer: spot ke ${Math.round(dy)}y ${p.y > target.y ? 'upar' : 'neeche'} hoon, rasta nahi mila — owner se /tp maang raha hoon`);
        queueChat(`Ayaan bhai, ${XP_FARMER.name} ko ${Math.round(XP_FARMER.x)} ${Math.round(XP_FARMER.y)} ${Math.round(XP_FARMER.z)} par /tp kar do — neeche jaane ka rasta nahi mil raha.`);
      }
      await sleep(4000);
      continue;
    }
    const step = Math.min(44, d);
    const t = new Vec3(p.x + ((target.x - p.x) / d) * step, p.y, p.z + ((target.z - p.z) / d) * step);
    let ok = false;
    if (inWaterNow()) {
      // Pani me doob ke marna nahi hai — pehle upar (surface) aao, phir aage.
      await swimToward(new Vec3(t.x, p.y + 2.5, t.z), 2000);
      ok = true;
    } else if (ensurePathfinder()) {
      try {
        ok = await gotoGoal(new pathfinderLib.goals.GoalNear(t.x, t.y, t.z, 3), 20000);
      } catch (e) {
        ok = false;
      }
    }
    if (!ok) await walkToward(t, 2400);
    if (Date.now() - lastLog > 60000) {
      lastLog = Date.now();
      const np = bot.entity.position;
      log(`xp farmer: ${Math.round(Math.hypot(target.x - np.x, target.z - np.z))} blocks baaki (at ${np.x.toFixed(0)},${np.y.toFixed(0)},${np.z.toFixed(0)})`);
    }
    await sleep(300);
  }
  return false;
}

function atFarmerSpot(pos, h = 2.5, v = 2.5) {
  if (!pos) return false;
  return Math.hypot(pos.x - XP_FARMER.x, pos.z - XP_FARMER.z) <= h && Math.abs(pos.y - XP_FARMER.y) <= v;
}

// Spot par pahunch kar /sethome — iske baad har death/restart par /home se seedha yahin.
function askSetFarmerHome() {
  if (!xpFarmerOn || xpHomeReady || !bot || !bot.entity) return;
  if (!atFarmerSpot(bot.entity.position, 3, 3)) return;
  if (Date.now() - xpHomeAskedAt < 60000) return;
  xpHomeAskedAt = Date.now();
  log('xp farmer: spot par hoon — /sethome bhej raha hoon');
  try { bot.chat('/sethome'); } catch (e) { return; }
  setTimeout(() => {
    if (!xpFarmerOn || xpHomeReady || !bot || !bot.entity) return;
    if (!atFarmerSpot(bot.entity.position, 4, 4)) return;
    if (xpHomeFailedAt > xpHomeAskedAt) {
      log('xp farmer: /sethome fail hua — home ke bina hi spot par rahunga');
      return;
    }
    xpHomeReady = true;
    xpHomeSetAt = Date.now();
    saveState();
    log('xp farmer: /home ready — agli baar seedha spot par aayega');
  }, 4000);
}

async function goFarmerHome(gen) {
  if (!xpHomeReady || !bot || !bot.entity) return false;
  if (atFarmerSpot(bot.entity.position, 3, 3)) return true;
  log('xp farmer: /home se spot par ja raha hoon');
  try { bot.chat('/home'); } catch (e) { return false; }
  const t0 = Date.now();
  while (Date.now() - t0 < 9000) {
    await sleep(400);
    if (!bot || !bot.entity || gen !== xpFarmerGen || !xpFarmerOn) return false;
    if (atFarmerSpot(bot.entity.position, 5, 3)) {
      log(`xp farmer: /home se spot par pahunch gaya at ${bot.entity.position.floored()}`);
      return true;
    }
  }
  log('xp farmer: /home ne spot par nahi bheja — chal kar ja raha hoon');
  xpHomeReady = false;
  saveState();
  return false;
}

async function runXpFarmer(gen) {
  if (!bot || !bot.entity) return;
  startSneakKeeper();
  const target = new Vec3(XP_FARMER.x, XP_FARMER.y, XP_FARMER.z);
  log(`xp farmer: ${XP_FARMER.name} ko ${XP_FARMER.x},${XP_FARMER.y},${XP_FARMER.z} pe le ja raha hoon`);
  queueChat(`Xp farmer on: ${XP_FARMER.name} ${Math.round(XP_FARMER.x)},${XP_FARMER.y},${Math.round(XP_FARMER.z)} pe shift (crouch) me khada rahega.`);
  let arrived = atFarmerSpot(bot.entity.position);
  if (arrived) log('xp farmer: pehle se spot par hoon');
  if (!arrived) arrived = await goFarmerHome(gen);
  if (!arrived && gen === xpFarmerGen && xpFarmerOn) await marchTo(target, gen);
  if (gen !== xpFarmerGen || !xpFarmerOn) return;
  const p0 = bot.entity.position;
  const near = atFarmerSpot(p0);
  log(`xp farmer: loop start (spot pe ${near ? 'pahunch gaya' : 'nahi pahunch paya, wahin se loop'})`);
  if (near) askSetFarmerHome();

  let lastLook = 0;
  while (gen === xpFarmerGen && xpFarmerOn) {
    // Death/respawn ke baad bhi loop chalta rahe (24/7 ka asli matlab).
    if (!bot || !bot.entity) {
      await sleep(2000);
      continue;
    }
    try {
      const p = bot.entity.position;
      const away = Math.hypot(p.x - XP_FARMER.x, p.z - XP_FARMER.z);
      const dy = Math.abs(p.y - XP_FARMER.y);
      // Sirf tab chalo jab koi dhakka/knockback spot se hata de (x/z ya y).
      if (away > 8 || dy > 8) {
        log(`xp farmer: spot se ${Math.round(away)} blocks / ${Math.round(dy)} y door hoon, wapas chal raha hoon`);
        await marchTo(new Vec3(XP_FARMER.x, XP_FARMER.y, XP_FARMER.z), gen);
      } else if ((away > 1.6 || dy > 2) && ensurePathfinder()) {
        try {
          await gotoGoal(new pathfinderLib.goals.GoalNear(XP_FARMER.x, XP_FARMER.y, XP_FARMER.z, 1), 15000);
        } catch (e) {}
      }

      // Spot par: bas crouch pakde khada raho. Aage-peeche nahi chalna.
      bot.setControlState('forward', false);
      bot.setControlState('back', false);
      bot.setControlState('left', false);
      bot.setControlState('right', false);
      bot.setControlState('jump', false);
      bot.setControlState('sprint', false);
      bot.setControlState('sneak', true);

      // Paas ka mob khud maaro (bina hilne) — farm par zinda rehne ke liye.
      try {
        if (Date.now() - farmerAttackAt > 600) {
          const mob = Object.values(bot.entities)
            .filter((e) => e && e !== bot.entity && e.position)
            .filter((e) => /^(zombie|skeleton|stray|husk|drowned|spider|cave_spider|witch|slime|magma_cube|blaze|piglin)$/.test(e.name || ''))
            .map((e) => ({ e, d: e.position.distanceTo(bot.entity.position) }))
            .filter((x) => x.d < 3.2)
            .sort((a, b) => a.d - b.d)[0];
          if (mob) {
            farmerAttackAt = Date.now();
            if (!bestWeapon()) void equipBestWeapon();
            bot.lookAt(mob.e.position.offset(0, 1.2, 0), true).catch(() => {});
            bot.attack(mob.e);
          }
        }
      } catch (e) {}
      if (atFarmerSpot(bot.entity.position, 3, 3)) askSetFarmerHome();

      // Anti-AFK: position badle bina sirf gardan ghumao + haath hilao.
      if (Date.now() - lastLook > 25000 + Math.random() * 10000) {
        lastLook = Date.now();
        try { bot.look((bot.entity.yaw || 0) + (Math.random() - 0.5) * 1.2, 0, false); } catch (e) {}
        try { bot.swingArm('right'); } catch (e) {}
      }

      if (!runXpFarmer.lastLog || Date.now() - runXpFarmer.lastLog > 60000) {
        runXpFarmer.lastLog = Date.now();
        const pp = bot.entity.position;
        log(`xp farmer: spot par sneak me khada hoon at ${pp.x.toFixed(1)},${pp.y.toFixed(1)},${pp.z.toFixed(1)}`);
      }
    } catch (e) {}
    await sleep(1500 + Math.random() * 1000);
  }
  clearMoveControls();
  log('xp farmer: loop band');
}

async function startXpFarmer() {
  if (xpFarmerOn) {
    queueChat('Xp farmer already on hai.');
    return;
  }
  xpFarmerOn = true;
  xpFarmerGen++;
  stopGrind();
  stopWood();
  clearRotationTimer();
  try { if (bot && bot.pathfinder && bot.pathfinder.movements) bot.pathfinder.movements.canDig = false; } catch (e) {}
  currentTask = { type: 'xp-farmer', startedAt: Date.now() };
  if (bot && bot.username && bot.username !== XP_FARMER.name) {
    CONFIG.username = XP_FARMER.name;
    saveState();
    log(`xp farmer: naam badal ke ${XP_FARMER.name}, reconnect kar raha hoon`);
    try { bot.quit('xp-farmer'); } catch (e) {}
    return;
  }
  CONFIG.username = XP_FARMER.name;
  saveState();
  if (bot && bot.entity) void runXpFarmer(++xpFarmerGen);
  else queueChat('Connect hote hi xp farmer start ho jayega.');
}

function stopXpFarmer() {
  if (!xpFarmerOn) {
    queueChat('Xp farmer on hi nahi hai.');
    return;
  }
  xpFarmerOn = false;
  xpFarmerGen++;
  currentTask = null;
  try { if (bot && bot.pathfinder && bot.pathfinder.movements) bot.pathfinder.movements.canDig = true; } catch (e) {}
  clearMoveControls();
  CONFIG.username = CONFIG.botNames[0];
  saveState();
  log('xp farmer: off');
  queueChat(`Xp farmer band. ${CONFIG.username} pe wapas jaaunga.`);
  if (bot && bot.username !== CONFIG.username) {
    try { bot.quit('xp-farmer-off'); } catch (e) {}
  }
}

// "seed <number>" — world seed save/padho.
function doSeed(args) {
  const value = String((args && args.value) || '').replace(/[^0-9-]/g, '');
  if (!value) {
    loadSeed();
    const s = nearestSlimeChunk(8);
    const lm = nearestLandmark();
    const extra = `${s ? ` Nearest slime chunk x=${s.x}, z=${s.z} (${s.dist}b).` : ''}${lm ? ` Nearest ${lm.cat} ${lm.dist}b.` : ''}`;
    queueChat(`Seed: ${worldSeed}.${extra}`);
    return;
  }
  if (!saveSeed(value)) {
    queueChat('Seed galat lag raha hai, sahi number bolo.');
    return;
  }
  log(`seed saved: ${value}`);
  queueChat(`Seed yaad hai: ${value}. Ab "slime" aur "landmarks" bhi poochh sakte ho.`);
}

// "debug" — bot ke aas-paas ke blocks log me dump karo (diagnostics).
function doDebug() {
  if (!bot || !bot.entity) return;
  const p = bot.entity.position.floored();
  const lines = [];
  for (let dy = -1; dy <= 2; dy++) {
    const row = [];
    for (let dx = -2; dx <= 2; dx++) {
      const b = bot.blockAt(p.offset(dx, dy, 0));
      row.push(b ? b.name.replace('minecraft:', '') : '?');
    }
    lines.push(`y${dy >= 0 ? '+' : ''}${dy}: ${row.join(' | ')}`);
  }
  log(`debug at ${p} hp=${Math.round(bot.health)} food=${bot.food} yaw=${(bot.entity.yaw || 0).toFixed(2)}`);
  for (const l of lines) log(`debug ${l}`);
  log(`debug inventory: ${bot.inventory.items().map((i) => `${i.name}x${i.count}`).join(', ') || 'empty'}`);
  log(`debug goal=${bot.pathfinder && bot.pathfinder.goal ? 'set' : 'none'} onGround=${bot.entity.onGround}`);
}

// "inventory" — minebot style list.
function doInventory() {
  if (!bot || !bot.inventory) return;
  const items = bot.inventory.items();
  if (!items.length) { queueChat('Bag khali hai bhai.'); return; }
  const list = items.slice(0, 8).map((i) => `${i.name}x${i.count}`).join(', ');
  queueChat(`Bag: ${list}${items.length > 8 ? ` +${items.length - 8} aur` : ''}`);
  log(`task inventory: ${items.map((i) => `${i.name}x${i.count}`).join(', ')}`);
}

// "deposit" — paas ke chest me saaman rakh do.
async function doDeposit() {
  if (!ensurePathfinder() || !bot || !bot.entity) return;
  const chest = bot.findBlock({
    matching: (b) => b && /^(chest|trapped_chest|barrel)$/.test(b.name),
    maxDistance: 16,
  });
  if (!chest) {
    queueChat('Paas me koi chest nahi mila (16 blocks me).');
    log('deposit: no chest within 16 blocks');
    return;
  }

  const keep = (n) =>
    /_pickaxe$|_axe$|_shovel$|_sword$|_hoe$|helmet$|chestplate$|leggings$|boots$|shield$|torch$|bread$|cooked_|apple$|golden_apple|crafting_table$/.test(n) ||
    n === 'dirt' || n === 'cobblestone';

  currentTask = { type: 'deposit', startedAt: Date.now() };
  let stored = 0;
  try {
    await gotoGoal(new pathfinderLib.goals.GoalNear(chest.position.x, chest.position.y, chest.position.z, 2), 12000);
    const container = await bot.openContainer(chest);
    try {
      for (const item of bot.inventory.items()) {
        if (keep(item.name)) continue;
        try {
          await container.deposit(item.type, null, item.count);
          stored += item.count;
        } catch (e) {}
      }
    } finally {
      container.close();
    }
    log(`deposit: stored ${stored} items in chest at ${chest.position}`);
    queueChat(`Chest me ${stored} items rakh diye.`);
  } catch (e) {
    log('deposit error:', e && e.message ? e.message : e);
    queueChat('Chest khol nahi paya, shayad locked hai.');
  } finally {
    if (currentTask && currentTask.type === 'deposit') currentTask = null;
  }
}

function isTreeLogName(name) {
  return /(_log|_wood|_stem)$/.test(name) && !name.startsWith('stripped_');
}

function countLogs() {
  if (!bot) return 0;
  return bot.inventory.items()
    .filter((i) => isTreeLogName(i.name))
    .reduce((n, i) => n + i.count, 0);
}

function countPlanks() {
  if (!bot) return 0;
  return bot.inventory.items()
    .filter((i) => /_planks$/.test(i.name))
    .reduce((n, i) => n + i.count, 0);
}

function countSticks() {
  if (!bot) return 0;
  return bot.inventory.items()
    .filter((i) => i.name === 'stick')
    .reduce((n, i) => n + i.count, 0);
}

function invSummary() {
  if (!bot) return '?';
  return bot.inventory.items().map((i) => `${i.name}x${i.count}`).join(', ') || 'empty';
}

function findAxe() {
  if (!bot) return null;
  return bot.inventory.items().find((i) => /_axe$/.test(i.name)) || null;
}

function hasLeavesNear(pos) {
  if (!bot) return false;
  for (let dx = -3; dx <= 3; dx += 1) {
    for (let dy = -2; dy <= 5; dy += 1) {
      for (let dz = -3; dz <= 3; dz += 1) {
        const b = bot.blockAt(pos.offset(dx, dy, dz));
        if (b && (/_leaves$/.test(b.name) || b.name === 'leaves')) return true;
      }
    }
  }
  return false;
}

function findNearestTreeLog(maxDist = 64) {
  if (!bot || !bot.entity) return null;
  const positions = bot.findBlocks({
    matching: (b) => b && isTreeLogName(b.name),
    maxDistance: maxDist,
    count: 128,
  });
  if (!positions.length) return null;
  // Sirf trunk ka sabse neeche wala log lo (warna upar wala log unreachable hota hai).
  const bases = positions.filter((p) => {
    const below = bot.blockAt(p.offset(0, -1, 0));
    return !below || !isTreeLogName(below.name);
  });
  const pool = bases.length ? bases : positions;
  // Sirf apne level ke aas-paas wale base logs lo. Warna upar se trunk kaate
  // bina, bacha hua top log "naya base" ban jata hai aur bot us tak na pahunch
  // kar 40s waste karta hai (y=70 wala floating log).
  const botY = bot.entity.position.y;
  const reachable = pool.filter((p) => Math.abs(p.y - botY) <= 4);
  const basePool = reachable.length ? reachable : pool;
  // Pehle leaves wale (asli tree) dhundo, na mile to koi bhi base log chalega.
  const withLeaves = basePool.filter((p) => hasLeavesNear(p));
  const finalPool = (withLeaves.length ? withLeaves : basePool)
    .filter((p) => !isTreeBlacklisted(p));
  finalPool.sort((a, b) => a.distanceTo(bot.entity.position) - b.distanceTo(bot.entity.position));
  return finalPool[0] || null;
}

async function wanderRandom(dist = 12) {
  if (!bot || !bot.entity || !pathfinderReady) return;
  try {
    const angle = Math.random() * Math.PI * 2;
    const d = 6 + Math.random() * dist;
    const p = bot.entity.position;
    await gotoGoal(new pathfinderLib.goals.GoalNear(
      p.x + Math.cos(angle) * d,
      p.y,
      p.z + Math.sin(angle) * d,
      2
    ), 12000);
  } catch (e) {}
}

function waterAt(pos) {
  if (!bot) return false;
  const b = bot.blockAt(pos.floored());
  return !!b && /water/.test(b.name);
}

function inWaterNow() {
  if (!bot || !bot.entity) return false;
  return waterAt(bot.entity.position);
}

// Paani ke paas ka sabse nazdeek dry kinara dhundo (feet/head khali, niche solid).
function findShoreTarget(here) {
  if (!bot) return null;
  const offsets = [];
  for (let r = 2; r <= 9; r++) {
    for (let dx = -r; dx <= r; dx++) {
      for (let dz = -r; dz <= r; dz++) {
        if (Math.max(Math.abs(dx), Math.abs(dz)) !== r) continue;
        offsets.push([dx, dz, r]);
      }
    }
  }
  offsets.sort((a, b) => a[2] - b[2]);
  for (const [dx, dz] of offsets) {
    const under = bot.blockAt(here.offset(dx, -1, dz));
    const feet = bot.blockAt(here.offset(dx, 0, dz));
    const head = bot.blockAt(here.offset(dx, 1, dz));
    if (!under || under.boundingBox !== 'block') continue;
    if (/water|lava/.test(under.name)) continue;
    if (!feet || feet.boundingBox !== 'empty' || /water|lava/.test(feet.name)) continue;
    if (!head || head.boundingBox !== 'empty' || /water|lava/.test(head.name)) continue;
    return new Vec3(here.x + dx + 0.5, here.y, here.z + dz + 0.5);
  }
  return null;
}

// Pani me tairaana: shift se neeche doobna, jump se upar aana, warna walk.
async function swimToward(target, ms = 2500) {
  if (!bot || !bot.entity) return;
  try { bot.pathfinder.setGoal(null); } catch (e) {}
  try { bot.setControlState('sprint', false); } catch (e) {}
  const end = Date.now() + ms;
  let lastLog = 0;
  while (Date.now() < end && bot && bot.entity) {
    const p = bot.entity.position;
    const dx = (target.x + 0.5) - p.x;
    const dz = (target.z + 0.5) - p.z;
    const flat = Math.hypot(dx, dz);
    try { await bot.look(Math.atan2(-dx, -dz), 0, true); } catch (e) {}
    try {
      bot.setControlState('forward', flat > 0.8);
      const dy = target.y - p.y;
      // Neeche jaana hai -> shift (doobna). Upar jaana hai -> jump (tairna).
      bot.setControlState('sneak', dy < -0.4);
      bot.setControlState('jump', dy > 0.4);
    } catch (e) {}
    if (Date.now() - lastLog > 5000) {
      lastLog = Date.now();
      log(`swim: (${p.x.toFixed(0)},${p.y.toFixed(0)},${p.z.toFixed(0)}) -> y ${Number(target.y).toFixed(0)}`);
    }
    await sleep(80);
  }
  clearMoveControls();
}

// Samne 1 block ka step hai (chadhna hai) ya khadda? Jump sirf tab jab zaroorat ho.
function stepAhead() {
  if (!bot || !bot.entity) return null;
  const p = bot.entity.position.floored();
  const yaw = bot.entity.yaw || 0;
  const dx = Math.round(-Math.sin(yaw));
  const dz = Math.round(-Math.cos(yaw));
  if (!dx && !dz) return null;
  const solid = (b) => !!b && b.boundingBox === 'block';
  const feet = bot.blockAt(p.offset(dx, 0, dz));
  const above = bot.blockAt(p.offset(dx, 1, dz));
  const above2 = bot.blockAt(p.offset(dx, 2, dz));
  const belowNext = bot.blockAt(p.offset(dx, -1, dz));
  return {
    stepUp: solid(feet) && !solid(above) && !solid(above2),
    wall: solid(above) || solid(above2),
    gap: !solid(feet) && !solid(belowNext),
  };
}

async function walkToward(target, ms = 3000, allowJump = true) {
  if (!bot || !bot.entity) return;
  try { bot.pathfinder.setGoal(null); } catch (e) {}
  if (inWaterNow()) {
    await swimToward(target, ms);
    return;
  }
  const end = Date.now() + ms;
  const teleportAt = lastServerTeleportAt;
  let stuckMark = bot.entity.position.clone();
  let stuckAt = Date.now();
  let digs = 0;
  while (Date.now() < end && bot && bot.entity) {
    // Server ne beech me teleport kar diya (/tp, /home) — purani walk rok do.
    if (lastServerTeleportAt !== teleportAt) break;
    try {
      const dx = (target.x + 0.5) - bot.entity.position.x;
      const dz = (target.z + 0.5) - bot.entity.position.z;
      const yaw = Math.atan2(-dx, -dz);
      await bot.look(yaw, 0, true);
      bot.setControlState('forward', true);
      bot.setControlState('sprint', true);
      // Gurhutv kaam karta hai: sirf 1-block step ya gap pe jump, warna zameen pe chalte raho.
      const st = allowJump && bot.entity.onGround ? stepAhead() : null;
      if (st && (st.stepUp || st.gap)) {
        bot.setControlState('jump', true);
        setTimeout(() => { try { bot.setControlState('jump', false); } catch (e) {} }, 160);
      }
      // Deewar/leaves/fence me atak gaya? Seedha samne ka block kaat ke raasta banao.
      if (bot.entity.position.distanceTo(stuckMark) > 0.4) {
        stuckMark = bot.entity.position.clone();
        stuckAt = Date.now();
      } else if (Date.now() - stuckAt > 900 && bot.entity.onGround) {
        stuckAt = Date.now();
        await clearFrontPocket(1, 2);
        digs++;
        if (digs % 3 === 2) await clearFrontPocket(2, 2);
      }
    } catch (e) {}
    await sleep(60);
  }
  clearMoveControls();
}

async function chopLogAt(pos) {
  if (!bot || !bot.entity) return false;
  const inReach = () => {
    if (!bot || !bot.entity) return false;
    const eye = bot.entity.position.offset(0, bot.entity.height || 1.62, 0);
    const b = bot.blockAt(pos);
    return !!b && isTreeLogName(b.name) && b.position.distanceTo(eye) <= 4.4;
  };

  try {
    if (!inReach()) {
      const { goals } = pathfinderLib;
      const dTree = bot.entity.position.distanceTo(pos);
      if (dTree > 6) log(`wood: goto tree base ${pos} (${Math.round(dTree)}b)`);
      // Staged path: pehle 6 block paas, phir 3. Seedha GoalNear(1) bade ilaake me timeout kha jata hai.
      try { await gotoGoal(new goals.GoalNear(pos.x, pos.y, pos.z, 6), 10000); } catch (e) {}
      if (!inReach()) {
        try { await gotoGoal(new goals.GoalNear(pos.x, pos.y, pos.z, 3), 15000); } catch (e) { log('wood chop error:', e.message); }
      }
      // Path fail ho gaya to seedha tree ki taraf bhaago (distance ke hisaab se).
      if (!inReach()) await walkToward(pos, Math.min(10000, Math.max(2500, Math.round(dTree * 350))));
    }

    let block = bot.blockAt(pos);
    if (!block || !isTreeLogName(block.name)) return false;

    if (!inReach()) {
      await walkToward(pos, 1800);
      block = bot.blockAt(pos);
      if (!block || !isTreeLogName(block.name)) return false;
      if (!inReach()) {
        log('wood: tree still out of reach');
        return false;
      }
    }

    let chopped = 0;
    const eye = bot.entity.position.offset(0, bot.entity.height || 1.62, 0);
    // Seedha trunk upar tak kaato (reach ke andar, max 8).
    for (let i = 0; i < 8; i++) {
      const b = bot.blockAt(pos.offset(0, i, 0));
      if (!b || !isTreeLogName(b.name)) break;
      if (b.position.distanceTo(eye) > 4.2) break;
      if (isProtectedPos(b.position)) {
        log(`wood: ${b.name} player-placed/build area ka hai, nahi kata (${posKey(b.position)})`);
        break;
      }
      try {
        await bot.dig(b);
        chopped++;
        log(`wood: chopped ${b.name} at ${b.position}`);
        await sleep(80);
      } catch (e) {
        log('wood chop error:', e.message);
        break;
      }
    }
    return chopped > 0;
  } catch (e) {
    log('wood chop error:', e.message);
    return false;
  }
}

async function placeBlockNear(itemName) {
  if (!bot || !bot.entity) return null;

  // Agar paas me pehle se crafting table hai to use karo (reach me ho tabhi).
  if (itemName === 'crafting_table') {
    const existing = bot.findBlock({
      matching: (b) => b && b.name === 'crafting_table',
      maxDistance: 4,
    });
    if (existing) return existing;
  }

  const item = bot.inventory.items().find((i) => i.name === itemName);
  if (!item) return null;
  try { await bot.equip(item, 'hand'); } catch (e) { return null; }

  const p = bot.entity.position;
  const offsets = [];
  for (const r of [2, 3, 1]) {
    for (const [dx, dz] of [[r, 0], [-r, 0], [0, r], [0, -r], [r, r], [-r, r], [r, -r], [-r, -r]]) {
      offsets.push([dx, dz]);
    }
  }

  for (const [dx, dz] of offsets) {
    const targetPos = new Vec3(Math.floor(p.x + dx), Math.floor(p.y), Math.floor(p.z + dz));
    const basePos = targetPos.offset(0, -1, 0);
    const target = bot.blockAt(targetPos);
    const base = bot.blockAt(basePos);
    if (!target || !base) continue;
    if (target.boundingBox !== 'empty') continue;
    if (base.boundingBox !== 'block') continue;
    // Bot khud target block me na aaye.
    const center = targetPos.offset(0.5, 0, 0.5);
    if (bot.entity.position.distanceTo(center) < 1.3) continue;
    // Koi aur entity bhi target block me na ho.
    const blocked = Object.values(bot.entities).some((e) =>
      e && e !== bot.entity && e.position &&
      Math.abs(e.position.x - center.x) < 0.8 &&
      Math.abs(e.position.z - center.z) < 0.8 &&
      Math.abs(e.position.y - targetPos.y) < 1.5
    );
    if (blocked) continue;
    if (isProtectedPos(targetPos)) continue; // owner ke build par block nahi

    try {
      await bot.lookAt(center.offset(0, 0.5, 0), true);
      await bot.placeBlock(base, new Vec3(0, 1, 0));
      const placed = bot.blockAt(targetPos);
      if (placed && placed.name === itemName) {
        log(`placed ${itemName} at ${targetPos}`);
        return placed;
      }
    } catch (e) {
      log('place block error:', e.message);
    }
  }
  return null;
}

// Mineflayer 4.39 ka known issue: result slot click ke baad updateSlot:0 kabhi
// fire nahi hota jab output slot khali ho jata hai (exactly-enough ingredients).
// Click server tak pahunch chuka hota hai — isliye timeout ko hard fail mat maano,
// window sync karke item/cursor check karo aur grid saaf karo.
async function syncCraftWindow() {
  if (!bot || typeof bot._syncWindow !== 'function') return;
  try {
    await bot._syncWindow(bot.currentWindow || bot.inventory);
  } catch (e) {}
}

async function flushCraftWindows() {
  if (!bot || !bot.entity) return;
  const win = bot.currentWindow || bot.inventory;
  if (!win) return;
  try { await syncCraftWindow(); } catch (e) {}
  // Grid me bache ingredients wapas inventory me daalo.
  const gridEnd = win.type === 'minecraft:crafting' ? 10 : 5;
  for (let slot = 1; slot < gridEnd; slot++) {
    if (!win.slots[slot]) continue;
    try {
      await Promise.race([bot.clickWindow(slot, 0, 0), sleep(800)]);
      const empty = win.firstEmptySlotRange(win.inventoryStart, win.inventoryEnd);
      if (empty !== null) await Promise.race([bot.clickWindow(empty, 0, 0), sleep(800)]);
    } catch (e) {}
  }
  // Cursor par pada crafted item bhi inventory me daalo.
  if (win.selectedItem) {
    const empty = win.firstEmptySlotRange(win.inventoryStart, win.inventoryEnd);
    if (empty !== null) {
      try { await Promise.race([bot.clickWindow(empty, 0, 0), sleep(800)]); } catch (e) {}
    }
  }
  try { await syncCraftWindow(); } catch (e) {}
}

async function craftSafe(recipe, count, table) {
  if (!bot || !bot.entity || !recipe) return false;
  try {
    await syncCraftWindow();
    await bot.craft(recipe, count, table || null);
    return true;
  } catch (e) {
    const msg = e && e.message ? e.message : String(e);
    // Sirf crafting-result desync ko success maano. windowOpen/did-not-fire jaise
    // asli errors chhupao mat, warna 3x20s waste hota hai.
    if (!/updateSlot:\d+ did not fire within timeout/i.test(msg)) {
      log('craft error:', msg);
      return false;
    }
    // Desync timeout: click apply ho chuka hota hai, sirf confirmation nahi aayi.
    await sleep(650);
    await flushCraftWindows();
    return true;
  }
}

async function craftFirst(recipes, count, table) {
  for (const recipe of recipes || []) {
    if (await craftSafe(recipe, count, table)) return true;
  }
  return false;
}

// Craft + verify: kabhi-kabhi server desync se craft "pass" hota hai par item nahi aata.
async function craftAndVerify(itemName, itemId, table, gen, minCount = 1) {
  if (!bot || !bot.entity) return false;
  if (table && bot.entity.position.distanceTo(table.position) > 4.5) {
    log(`craft ${itemName}: table ${Math.round(bot.entity.position.distanceTo(table.position))}b door hai, skip`);
    return false;
  }
  const have = () => bot
    ? bot.inventory.items().filter((i) => i.name === itemName).reduce((n, i) => n + i.count, 0)
    : 0;
  if (have() >= minCount) return true;
  for (let attempt = 1; attempt <= 3; attempt++) {
    if (gen !== undefined && gen !== gearGen) return false;
    const recipes = bot.recipesFor(itemId, null, 1, table || null);
    if (!recipes.length) return false;
    for (const recipe of recipes) {
      await craftSafe(recipe, 1, table);
      await sleep(450);
      if (!bot || !bot.entity) return false;
      let got = have();
      if (got < minCount) {
        // Server update thodi der se aati hai — sync se sach pata karo.
        await syncCraftWindow();
        got = have();
      }
      if (got >= minCount) {
        log(`craft ${itemName}: ok (attempt ${attempt}, have ${got})`);
        return true;
      }
      // Failed attempt ke baad grid/cursor saaf karo, warna agla craft block ho jata hai.
      await flushCraftWindows();
    }
    log(`craft ${itemName}: verify fail (attempt ${attempt}, have ${have()}), retry`);
  }
  return false;
}

async function craftWoodenAxe(gen) {
  if (!bot || !bot.entity) return null;
  try {
    const mcData = require('minecraft-data')(bot.version);

    // 3 logs chahiye: table + sticks + axe ke liye.
    let guard = 0;
    while (countLogs() < 3 && guard < 12) {
      if (gen !== woodGen) return null;
      guard++;
      const pos = findNearestTreeLog(64);
      if (!pos) {
        await wanderRandom(16);
        continue;
      }
      const ok = await chopLogAt(pos);
      // Reach na ho payi to is tree ko kuch der blacklist karo, warna same
      // trap tree par 8 baar wahi fail hota rehta hai.
      if (!ok) blacklistTree(pos);
      await collectNearbyItems(8);
    }
    if (countLogs() < 1) return null;

    // Saare logs ko planks me badlo.
    const totalLogs = countLogs();
    for (let i = 0; i < totalLogs; i++) {
      if (gen !== woodGen) return null;
      const log = bot.inventory.items().find((it) => isTreeLogName(it.name));
      if (!log) break;
      const plankName = log.name.replace(/(_log|_wood|_stem)$/, '_planks');
      const plankItem = mcData.itemsByName[plankName];
      if (!plankItem) break;
      const recipes = bot.recipesFor(plankItem.id, null, 1, null);
      if (!await craftFirst(recipes, 1, null)) break;
    }

    // Crafting table.
    const tableItem = mcData.itemsByName.crafting_table;
    let recipes = bot.recipesFor(tableItem.id, null, 1, null);
    if (!await craftFirst(recipes, 1, null)) return null;
    let tableBlock = await placeBlockNear('crafting_table');
    if (!tableBlock) {
      await wanderRandom(4);
      tableBlock = await placeBlockNear('crafting_table');
    }
    if (!tableBlock) return null;

    // Sticks.
    const stickItem = mcData.itemsByName.stick;
    recipes = bot.recipesFor(stickItem.id, null, 1, null);
    if (!await craftFirst(recipes, 1, null)) return null;

    // Wooden axe.
    const axeItem = mcData.itemsByName.wooden_axe;
    recipes = bot.recipesFor(axeItem.id, null, 1, tableBlock);
    if (!await craftFirst(recipes, 1, tableBlock)) return null;

    const axe = bot.inventory.items().find((i) => i.name === 'wooden_axe');
    log(axe ? 'wood: crafted wooden axe' : 'wood: axe craft failed');
    return axe || null;
  } catch (e) {
    log('wood craft error:', e.message);
    return null;
  }
}

async function dropWood() {
  if (!bot) return 0;
  const logs = bot.inventory.items().filter((i) => isTreeLogName(i.name));
  let given = 0;
  for (const log of logs) {
    try {
      await bot.toss(log.type, null, log.count);
      given += log.count;
    } catch (e) {
      log('wood toss error:', e.message);
    }
  }
  return given;
}

async function returnWoodTo(playerName, isWhisper, fallbackPos) {
  if (!bot || !bot.entity) return;
  let target = getPlayerEntity(playerName);
  const targetPos = target ? target.position.clone() : (fallbackPos ? fallbackPos.clone() : null);

  if (targetPos) {
    try {
      await gotoGoal(new pathfinderLib.goals.GoalNear(targetPos.x, targetPos.y, targetPos.z, 2), 30000);
    } catch (e) {
      log('wood return error:', e.message);
    }
  }

  target = getPlayerEntity(playerName);
  const nearPlayer = target && target.position.distanceTo(bot.entity.position) <= 6;
  const nearFallback = targetPos && bot.entity.position.distanceTo(targetPos) <= 6;

  if (nearPlayer || nearFallback) {
    const given = await dropWood();
    if (given > 0) {
      queueChat(`Ye lo ${playerName}, ${given} wood. Aur chahiye to bolo.`, isWhisper ? playerName : null);
      log(`wood: gave ${given} logs to ${playerName}`);
    } else {
      queueChat(`Wood nahi bacha ${playerName}.`, isWhisper ? playerName : null);
    }
  } else {
    queueChat(`Wood mil gaya ${playerName}, par tum tak pahunch nahi paya. Mere paas ${countLogs()} logs hain.`, isWhisper ? playerName : null);
  }
}

function stopWood() {
  woodGen++;
  fightToken++;
  woodBusy = false;
  woodReq = null;
  currentTask = null;
  try { if (bot && bot.pathfinder) bot.pathfinder.setGoal(null); } catch (e) {}
  try { if (bot && bot.pathfinder && bot.pathfinder.movements) bot.pathfinder.movements.canDig = false; } catch (e) {}
  log('wood stopped');
}

function doWood(job, args) {
  if (woodBusy) stopWood();
  woodReq = null;
  const gen = ++woodGen;
  woodBusy = true;
  void woodTask(job, args, gen);
}

async function woodTask(job, args, gen) {
  if (!ensurePathfinder()) {
    woodBusy = false;
    return;
  }
  // Wood task me pathfinder leaves/dirt khol sakta hai (tree tak pahunchne ke liye).
  try { if (bot.pathfinder && bot.pathfinder.movements) bot.pathfinder.movements.canDig = true; } catch (e) {}
  const want = Math.max(1, Math.min(64, Number(args.count) || 16));
  const recipient = args.to && bot.players && bot.players[args.to] ? args.to : job.name;
  woodReq = { want, recipient, mined: 0, startedAt: Date.now(), done: false };
  const requester = getPlayerEntity(recipient) || getPlayerEntity(job.name);
  const fallbackPos = requester ? requester.position.clone() : null;
  currentTask = { type: 'wood', target: recipient, startedAt: Date.now() };
  queueChat(`Chalo ${job.name}, tree dhoond raha hoon...`, job.isWhisper ? job.name : null);

  try {
    // Agar player ne axe drop kiya hai to pehle utha lo (door wale items skip).
    await collectNearbyItems(16, true);
    if (gen !== woodGen) return;

    let axe = findAxe();
    if (!axe) {
      queueChat('Axe nahi hai, khud bana raha hoon...', job.isWhisper ? job.name : null);
      axe = await craftWoodenAxe(gen);
    }
    if (gen !== woodGen) return;

    if (axe) {
      try {
        await bot.equip(axe, 'hand');
        log(`wood: using ${axe.name}`);
      } catch (e) {
        log('equip axe error:', e.message);
      }
    } else {
      queueChat('Axe nahi bana, haath se tree todunga.', job.isWhisper ? job.name : null);
    }

    let mined = 0;
    let emptySearches = 0;
    for (let round = 0; round < 80 && countLogs() < want; round++) {
      if (gen !== woodGen) return;
      const pos = findNearestTreeLog(96);
      if (!pos) {
        emptySearches++;
        if (emptySearches === 3) {
          queueChat(`Tree dhoond raha hoon ${job.name}, thoda door ja raha hoon...`, job.isWhisper ? job.name : null);
        }
        if (emptySearches > 12) {
          log('wood: no trees found after wandering');
          break;
        }
        await wanderRandom(28);
        if (gen !== woodGen) return;
        continue;
      }
      emptySearches = 0;
      const ok = await chopLogAt(pos);
      if (ok) {
        mined++;
        if (woodReq) woodReq.mined = mined;
      } else {
        // Ye tree reach nahi ho raha — kuch der skip karo warna wahi loop chalega.
        blacklistTree(pos);
      }
      await collectNearbyItems(8);
    }

    if (gen !== woodGen) return;
    log(`wood: mined ${mined} logs, inventory ${countLogs()}`);
    await returnWoodTo(recipient, job.isWhisper, fallbackPos);
  } catch (e) {
    log('wood task error:', e.message);
    queueChat(`Wood task me error aa gaya ${job.name}.`, job.isWhisper ? job.name : null);
  } finally {
    try { if (bot && bot.pathfinder && bot.pathfinder.movements) bot.pathfinder.movements.canDig = false; } catch (e) {}
    if (gen === woodGen) {
      woodBusy = false;
      if (woodReq) { woodReq.done = true; woodReq.finishedAt = Date.now(); }
      if (currentTask && currentTask.type === 'wood') currentTask = null;
    }
  }
}

async function executeAction(action, args, job) {
  if (!bot || !bot.entity) return;
  action = normalizeAction(action);
  if (action === 'none') return;
  args = args && typeof args === 'object' ? args : {};

  const ownerOnly = new Set(['mine', 'collect', 'drop', 'goto', 'home', 'sethome', 'spawn', 'eat', 'attack', 'pvp', 'stay', 'grind', 'wood', 'tunnel', 'roommine', 'deposit', 'surface', 'explore', 'seed', 'xpfarmer', 'xpfarmerstop', 'gear', 'auto', 'safehome']);
  if (ownerOnly.has(action) && !job.isOwner) {
    log(`task ${action} from ${job.name} skipped (owner only)`);
    return;
  }

  // Owner ka naya order aaya to auto-grind chhod do (info commands chhod ke).
  if (job.isOwner && autoWorkKind && !['status', 'inventory', 'seed', 'slime', 'landmarks', 'where', 'auto', 'biomes', 'trees', 'debug', 'gear'].includes(action)) {
    stopAutoWork('owner command');
  }

  // Grind chal raha ho to owner ka movement/task command pehle grind rok de.
  const movementTasks = new Set(['come', 'follow', 'goto', 'mine', 'collect', 'guard', 'home', 'spawn', 'sethome', 'attack', 'pvp', 'wood', 'tunnel', 'roommine', 'deposit', 'gear', 'safehome']);
  if (grindMode && movementTasks.has(action)) {
    if (!job.isOwner) {
      log(`task ${action} from ${job.name} ignored while grind active (owner only override)`);
      return;
    }
    stopGrind();
  }
  if (woodBusy && movementTasks.has(action)) {
    if (!job.isOwner) {
      log(`task ${action} from ${job.name} ignored while wood task active (owner only override)`);
      return;
    }
    stopWood();
  }
  // Gear recovery background me chal rahi ho aur owner naya task de to
  // dono ek saath bot ko chalane lagte hain — recovery cancel karo.
  if (gearBusy && movementTasks.has(action) && action !== 'gear' && job.isOwner) {
    gearGen++;
    gearBusy = false;
    log(`gear recovery cancelled (naya task: ${action})`);
  }

  try {
    switch (action) {
      case 'come': return doCome(job.name);
      case 'follow': return doFollow(job.name);
      case 'stop': return doStop(job.isOwner);
      case 'jump': return doJump();
      case 'say': return doSay(args.text);
      case 'goto': return doGoto(args, job);
      case 'mine': return doMine(args.block);
      case 'collect': return doCollect();
      case 'drop': return doDrop(args.item);
      case 'guard': return doGuard();
      case 'home': return doCommand('home', botHomeArg(args.name));
      case 'spawn': return doCommand('spawn');
      case 'sethome': return doCommand('sethome', botHomeArg(args.name));
      case 'eat': return doEat();
      case 'attack': return doAttack();
      case 'pvp': return doPvp(args.target || args.name);
      case 'grind': return doGrind(args);
      case 'wood': return doWood(job, args);
      case 'tunnel': return doTunnel(args);
      case 'roommine': return doRoomMine(args);
      case 'deposit': return doDeposit();
      case 'status': return doStatus();
      case 'inventory': return doInventory();
      case 'surface': return doSurface();
      case 'debug': return doDebug();
      case 'explore': return doExplore(args, job);
      case 'biomes': return doBiomes();
      case 'trees': return doTrees();
      case 'seed': return doSeed(args);
      case 'slime': return doSlime();
      case 'landmarks': return doLandmarks();
      case 'where': return doWhere();
      case 'gear': return doGear();
      case 'auto': return doAuto(args);
      case 'safehome': return void goSafeHome('manual');
      case 'xpfarmer': return startXpFarmer();
      case 'xpfarmerstop': return stopXpFarmer();
      case 'stay': return postponeRotation(Number(args.hours) || 1, job.name, job.isWhisper);
      default: return;
    }
  } catch (e) {
    log(`action ${action} error:`, e && e.message ? e.message : e);
  }
}

function setupPathfinder() {
  pathfinderReady = false;
  if (!pathfinderLib || !bot || !bot.pathfinder) return;
  try {
    const movements = new pathfinderLib.Movements(bot);
    const byName = bot.registry && bot.registry.blocksByName ? bot.registry.blocksByName : {};

    // Pro movement: sprint + parkour, safe drops, zaroorat par khud khod ke nikalna.
    // canDig=true matlab deewar/hole me phansa to pathfinder khud rasta bana lega.
    // Xp farmer me digging bilkul band — owner ka farm/build safe.
    movements.canDig = !xpFarmerOn;
    movements.digCost = 40;
    movements.allow1by1towers = true;
    movements.allowParkour = true;
    movements.allowSprinting = true;
    movements.allowFreeMotion = false;
    movements.dontMineUnderFallingBlock = true;
    movements.dontCreateFlow = true;
    movements.maxDropDown = 4;
    movements.infiniteLiquidDropdownDistance = false;
    // Pani avoid nahi karo (warna river pe "no path"), bas mehnga rakho — swim code sambhal lega.
    movements.liquidCost = 10;
    movements.entityCost = 4;
    movements.canOpenDoors = true;

    // Hole se nikalne ke liye blocks (pillar escape).
    for (const name of ['dirt', 'cobblestone', 'stone', 'andesite', 'diorite', 'granite', 'netherrack', 'sand']) {
      if (bot.registry && bot.registry.itemsByName && bot.registry.itemsByName[name]) {
        movements.scafoldingBlocks.push(bot.registry.itemsByName[name].id);
      }
    }

    // Khatarnak blocks se door raho.
    for (const name of ['cactus', 'magma_block', 'sweet_berry_bush', 'powder_snow', 'lava', 'fire', 'campfire', 'soul_campfire']) {
      if (byName[name]) movements.blocksToAvoid.add(byName[name].id);
    }

    // Build protection: player ke banaye blocks pathfinder kabhi na tode.
    for (const name of Object.keys(byName)) {
      if (isBuildBlockName(name)) movements.blocksCantBreak.add(byName[name].id);
    }
    // Player-placed blocks aur home/farm areas ke andar breaking band.
    movements.exclusionAreasBreak.push((block) => {
      if (!block || !block.position) return 0;
      return isProtectedPos(block.position) ? 1000 : 0;
    });
    // Build par block rakhna bhi band (scaffold/pillar se build kharab na ho).
    movements.exclusionAreasPlace.push((block) => {
      if (!block || !block.position) return 0;
      return isProtectedPos(block.position) ? 1000 : 0;
    });
    // Physics/gurhutv on hona chahiye — warna bot hawa me latak jata hai.
    try { if (bot.physics) bot.physics.enabled = true; } catch (e) {}

    bot.pathfinder.setMovements(movements);
    // 40ms se zyada sochne par physics tick late hota hai aur bot 'stuck' lagta hai.
    bot.pathfinder.thinkTimeout = 8000;
    bot.pathfinder.tickTimeout = 40;
    // Dense forest me A* poora loaded world explore karta tha — radius limit se
    // jaldi NoPath milta hai aur goto timeout nahi khata.
    bot.pathfinder.searchRadius = 128;
    pathfinderReady = true;
    log('pathfinder ready (dig+parkour+pillar escape, 8s think)');
  } catch (e) {
    log('pathfinder setup error:', e.message);
  }
}

function enqueueAI(job) {
  if (aiQueue.length >= 40) aiQueue.shift();
  aiQueue.push(job);
  void pumpAI();
}

async function pumpAI() {
  if (aiBusy) return;
  aiBusy = true;
  try {
    while (aiQueue.length) {
      const job = aiQueue.shift();
      if (!bot || !bot.entity) continue;
      try {
        await processChat(job);
      } catch (e) {
        log('chat process error:', e && e.message ? e.message : e);
      }
      await sleep(120);
    }
  } finally {
    aiBusy = false;
  }
}

function isAddressedToBot(lower, isWhisper) {
  if (isWhisper) return true;
  const compact = lower.replace(/[^a-z0-9]/g, '');
  const uname = String((bot && bot.username) || '').toLowerCase().replace(/[^a-z0-9]/g, '');
  if (uname && compact.includes(uname)) return true;
  if (/afk[ _-]?bot\d*/i.test(lower)) return true;
  return /\bbot\b/.test(lower);
}

function isProgressQuestion(lower) {
  return /\b(kitn[aeiou]?|kitna|kitni|kitne|how many|progress|kya hua|hua kya|hogi|ho gi|ho gyi|ho gaya|complete|done|status|update|report)\b/.test(lower);
}

function busyProgressReply(name) {
  if (woodReq) {
    const state = woodReq.done ? 'task khatam' : 'chal raha hai';
    return `Abhi ${woodReq.mined}/${woodReq.want} logs ho chuke hain ${name}, ${state}.`;
  }
  if (grindMode) return `Abhi ${grindMode} grind chal raha hai ${name}.`;
  if (tunnelBusy) return `Abhi tunnel kaam chal raha hai ${name}.`;
  if (roomBusy) return `Abhi room mining chal rahi hai ${name}.`;
  if (exploreBusy) return `Abhi explore chal raha hai ${name}.`;
  return null;
}

async function processChat(job) {
  let result = null;

  const busy = !!grindMode || woodBusy || tunnelBusy || roomBusy || exploreBusy || gearBusy ||
    (currentTask && ['come', 'follow', 'goto', 'mine', 'collect', 'attack', 'pvp', 'wood', 'grind-mobs', 'grind-mine', 'grind-farm', 'tunnel', 'roommine', 'deposit', 'explore'].includes(currentTask.type));

  // Busy task ke beech progress/sawaal par AI ka naya action start na ho.
  if (busy && isProgressQuestion(job.lower)) {
    const info = busyProgressReply(job.name);
    if (info) {
      log(`chat from ${job.name}${job.isWhisper ? ' (dm)' : ''}: ${job.raw} -> ${info} (progress)`);
      await queueChat(info, job.isWhisper ? job.name : null);
      return;
    }
  }

  if (GEMINI_KEY) result = await askGemini(job);

  const rule = parseTask(job.lower);
  // High-confidence tasks: AI ka galat action/reply ho to bhi rule jeetega.
  if (rule && ['wood', 'grind', 'pvp'].includes(rule.action)) {
    result = result || {};
    result.action = rule.action;
    result.args = { ...(result.args || {}), ...rule.args };
    result.reply = makeReply(job.name, job.lower);
  }
  if (!result || normalizeAction(result.action) === 'none') {
    if (rule) {
      result = result || {};
      result.action = rule.action;
      result.args = rule.args;
      if (!result.reply) result.reply = makeReply(job.name, job.lower);
    }
  }

  if (!result || !result.reply) {
    result = result || {};
    result.reply = makeReply(job.name, job.lower);
  }

  const reply = sanitizeReply(result.reply) || makeReply(job.name, job.lower);
  const action = normalizeAction(result.action);
  log(`chat from ${job.name}${job.isWhisper ? ' (dm)' : ''}: ${job.raw} -> ${reply}${action !== 'none' ? ` [${action}]` : ''}`);

  await queueChat(reply, job.isWhisper ? job.name : null);
  if (action !== 'none') await executeAction(action, result.args, job);
}

function handleChat(username, message, isWhisper) {
  if (!bot || !bot.entity) return;
  if (!username || username === bot.username) return;

  const raw = String(message || '').trim();
  if (!raw) return;

  // Xp farmer kisi se baat nahi karta aur koi kaam nahi karta - bas sneak me khada rehta hai.
  if (xpFarmerOn) return;

  // ClearLag/Server jaise plugin messages ko ignore karo.
  if (/^(clearlag|server|console|system)$/i.test(username)) return;
  if (!bot.players || !bot.players[username]) {
    log(`ignored chat from non-player ${username}`);
    return;
  }

  const name = username;
  const lower = raw.toLowerCase();
  const now = Date.now();

  // Same message chat + whisper dono se aa sakta hai; duplicate ignore.
  const key = name + '|' + lower;
  if (seenMessages.has(key) && now - seenMessages.get(key) < 2500) return;
  seenMessages.set(key, now);
  if (seenMessages.size > 300) {
    for (const [k, t] of seenMessages) if (now - t > 60000) seenMessages.delete(k);
  }

  rememberChat(name, raw);

  const isOwner = /^(ayaanxdeathh|ayaanwarrior0)$/i.test(name);

  // Owner ka "stay 1 more hour" order: rotation postpone karo.
  if (isOwner) {
    const stay = parseStayOrder(lower);
    if (stay) {
      postponeRotation(stay.hours, name, isWhisper);
      return;
    }
  }

  // Testing/manual rotation: owner "bot change" / "rotate now".
  if (isOwner && /\b(rotate now|bot change|change bot|naya bot)\b/.test(lower)) {
    queueChat(`Theek hai ${name}, naya bot la raha hoon...`, isWhisper ? name : null);
    setTimeout(() => rotateBot('owner-order'), 1500);
    return;
  }

  // Sirf tab jawab do jab koi bot ko bulaye (naam/"bot") ya whisper kare.
  if (!isAddressedToBot(lower, isWhisper)) return;

  if (isSpam(name, now)) return;

  const last = lastReplyAt.get(name) || 0;
  if (now - last < CONFIG.chatCooldownMs) return;
  lastReplyAt.set(name, now);

  enqueueAI({ name, raw, lower, isWhisper, isOwner, at: now });
}

// cmd.txt se command uthao (game ke bahar se bot ko kaam dene ke liye).
function startCommandFileWatcher() {
  if (cmdFileTimer) { clearInterval(cmdFileTimer); cmdFileTimer = null; }
  cmdFileTimer = setInterval(() => {
    if (!bot || !bot.entity) return;
    let raw = '';
    try {
      if (!fs.existsSync(CMD_FILE)) return;
      raw = fs.readFileSync(CMD_FILE, 'utf8').trim();
      fs.unlinkSync(CMD_FILE);
    } catch (e) {
      return;
    }
    if (!raw) return;

    const lower = raw.toLowerCase();
    // Xp farmer mode me sirf ek hi command maani jati hai: bannd karna.
    if (xpFarmerOn && !/\b(xp\s*farmer|xpfarmer)\b[^.]*\b(off|stop|band|rok)\b/.test(lower)) {
      log(`command ignored (xp farmer mode): ${clip(raw, 60)}`);
      return;
    }
    const owner = 'AyaanXDeathh';
    const job = { name: owner, raw, lower, isWhisper: false, isOwner: true, at: Date.now() };
    log(`file command: ${clip(raw, 80)}`);

    const rule = parseTask(lower);
    if (rule) {
      void executeAction(rule.action, rule.args, job);
    } else if (GEMINI_KEY) {
      // Rule se samajh na aaye to AI se poochho (natural language commands bhi chalenge).
      log('file command: rule nahi mila, AI se poochh raha hoon');
      enqueueAI(job);
    } else {
      log('file command: kuch samajh nahi aaya');
      queueChat(`Command samajh nahi aaya: ${clip(raw, 40)}`);
    }
  }, 2000);
}

// Jis taraf bot dekh raha hai us taraf ka block tod ke rasta kholo.
async function digAhead() {
  if (!bot || !bot.entity) return false;
  // Xp farmer mode me kuch bhi na toda jaye — farm/build safe rahe.
  if (xpFarmerOn) return false;
  const p = bot.entity.position.floored();
  const yaw = bot.entity.yaw || 0;
  const dx = Math.round(-Math.sin(yaw));
  const dz = Math.round(-Math.cos(yaw));
  if (!dx && !dz) return false;
  await equipBestTool('pickaxe');
  let dug = false;
  for (const dy of [0, 1]) {
    const b = bot.blockAt(new Vec3(p.x + dx, p.y + dy, p.z + dz));
    if (!b || b.boundingBox !== 'block' || !b.diggable) continue;
    if (/bedrock|obsidian|water|lava/.test(b.name)) continue;
    if (isProtectedPos(b.position) || isBuildBlockName(b.name)) {
      log(`movement: ${b.name} build ka hai, nahi toda (${posKey(b.position)})`);
      continue;
    }
    try {
      await bot.dig(b);
      dug = true;
    } catch (e) {}
  }
  if (dug) log('movement: cleared block ahead');
  return dug;
}

async function jumpFor(ms) {
  try { bot.setControlState('jump', true); } catch (e) {}
  await sleep(ms);
  try { bot.setControlState('jump', false); } catch (e) {}
}

async function pressFor(dir, ms, jump) {
  try {
    if (jump) bot.setControlState('jump', true);
    bot.setControlState(dir, true);
    bot.setControlState('sprint', true);
  } catch (e) {}
  await sleep(ms);
  try {
    if (jump) bot.setControlState('jump', false);
    bot.setControlState(dir, false);
  } catch (e) {}
}

async function jumpForward(ms) {
  await pressFor('forward', ms, true);
}

async function clearBlocksAt(pos, height) {
  let dug = 0;
  for (let dy = 0; dy < height; dy++) {
    const b = bot.blockAt(pos.offset(0, dy, 0));
    if (!b || b.boundingBox !== 'block' || !b.diggable) continue;
    if (/bedrock|obsidian|lava|water/.test(b.name)) continue;
    if (isProtectedPos(b.position) || isBuildBlockName(b.name)) {
      log(`movement: ${b.name} build ka hai, nahi toda (${posKey(b.position)})`);
      continue;
    }

    // Aas-paas lava ho to ye block na todo — warna lava nikal ke bot mar jata hai.
    const nearLava = [[1, 0, 0], [-1, 0, 0], [0, 1, 0], [0, -1, 0], [0, 0, 1], [0, 0, -1]].some(([ax, ay, az]) => {
      const n = bot.blockAt(b.position.offset(ax, ay, az));
      return !!n && /lava/.test(n.name);
    });
    if (nearLava) continue;

    try {
      await bot.dig(b, true);
      dug++;
    } catch (e) {}
  }
  return dug;
}

// Samne ki deewar me depth tak 3-high raasta kholo.
async function clearFrontPocket(depth, height) {
  if (!bot || !bot.entity) return 0;
  if (xpFarmerOn) return 0;
  const p = bot.entity.position.floored();
  const yaw = bot.entity.yaw || 0;
  let dx = Math.round(-Math.sin(yaw));
  let dz = Math.round(-Math.cos(yaw));
  if (!dx && !dz) { dx = 1; dz = 0; }
  try { await equipBestTool('pickaxe'); } catch (e) {}
  let dug = 0;
  for (let d = 1; d <= depth; d++) {
    dug += await clearBlocksAt(new Vec3(p.x + dx * d, p.y, p.z + dz * d), height);
  }
  return dug;
}

// Samne deewar/solid block hai?
function frontBlocked() {
  if (!bot || !bot.entity) return false;
  const p = bot.entity.position.floored();
  const yaw = bot.entity.yaw || 0;
  const dx = Math.round(-Math.sin(yaw));
  const dz = Math.round(-Math.cos(yaw));
  if (!dx && !dz) return false;
  const a = bot.blockAt(p.offset(dx, 0, dz));
  const b = bot.blockAt(p.offset(dx, 1, dz));
  return (a && a.boundingBox === 'block') || (b && b.boundingBox === 'block');
}

// Bagal me 1-2 block neeche khula ledge hai? Wahan target position do.
function findDropTarget() {
  if (!bot || !bot.entity) return null;
  const p = bot.entity.position.floored();
  for (const [dx, dz] of [[1, 0], [-1, 0], [0, 1], [0, -1]]) {
    const feetN = bot.blockAt(p.offset(dx, 0, dz));
    if (feetN && feetN.boundingBox === 'block') continue;
    const belowN = bot.blockAt(p.offset(dx, -1, dz));
    const below2 = bot.blockAt(p.offset(dx, -2, dz));
    const open1 = !belowN || belowN.boundingBox !== 'block';
    const open2 = !below2 || below2.boundingBox !== 'block';
    if (open1 && open2) return new Vec3(p.x + dx + 0.5, p.y - 1, p.z + dz + 0.5);
    if (open1) return new Vec3(p.x + dx + 0.5, p.y - 1, p.z + dz + 0.5);
  }
  return null;
}

// Pro movement assist: fast sprint, block se nikalo, atakne par jump/dig.
// Pro bridging: aage 1-block khadda ho to haath se block laga ke pul bana do.
async function tryBridge() {
  if (!bot || !bot.entity || !bot.entity.onGround) return false;
  if (Date.now() - lastBridgeAt < 700) return false;
  const block = bot.inventory.items().find((i) =>
    /^(dirt|cobblestone|stone|andesite|diorite|granite|deepslate|tuff|sand|gravel|netherrack|.*_planks)$/.test(i.name)
  );
  if (!block) return false;
  const p = bot.entity.position.floored();
  const yaw = bot.entity.yaw || 0;
  const dx = Math.round(-Math.sin(yaw));
  const dz = Math.round(-Math.cos(yaw));
  if (!dx && !dz) return false;
  const ahead = bot.blockAt(p.offset(dx, 0, dz));
  const aheadHead = bot.blockAt(p.offset(dx, 1, dz));
  const aheadDown = bot.blockAt(p.offset(dx, -1, dz));
  const below = bot.blockAt(p.offset(0, -1, 0));
  if (!ahead || !below || !aheadDown) return false;
  if (below.boundingBox !== 'block') return false;
  // Aage feet/head khali hona chahiye, aur niche bhi khadda ho (warna normal step hai).
  if (ahead.boundingBox !== 'empty' || aheadHead.boundingBox !== 'empty') return false;
  if (aheadDown.boundingBox !== 'empty') return false;
  if (/water|lava/.test(ahead.name) || /water|lava/.test(aheadDown.name)) return false;
  if (isProtectedPos(p.offset(dx, -1, dz))) return false; // owner ke build se chipka block nahi
  lastBridgeAt = Date.now();
  try {
    await bot.equip(block, 'hand');
    await bot.placeBlock(below, new Vec3(dx, 0, dz));
    log(`bridge: placed ${block.name} at ${p.x + dx},${p.y - 1},${p.z + dz}`);
    return true;
  } catch (e) {
    return false;
  }
}

async function proMovementTick() {
  if (!bot || !bot.entity || !bot.entity.position) return;
  if (proMovementTick.busy) return;
  proMovementTick.busy = true;
  try {
    const p = bot.entity.position;
    const here = p.floored();
    const feet = bot.blockAt(here);
    const head = bot.blockAt(here.offset(0, 1, 0));

    // Void me gir gaya — /spawn se wapas.
    if (p.y < -50 && Date.now() - lastVoidWarpAt > 20000) {
      lastVoidWarpAt = Date.now();
      log('movement: void me gir gaya, /spawn bhej raha hoon');
      doCommand('spawn');
      return;
    }

    // Oxygen khatam ho raha hai — surface par aao.
    if (typeof bot.oxygenLevel === 'number' && bot.oxygenLevel <= 5 &&
        (bot.entity.isInWater || (feet && /water/.test(feet.name)))) {
      log('movement: oxygen low, upar aa raha hoon');
      await swimToward(new Vec3(p.x, p.y + 8, p.z), 2000);
      return;
    }

    // Pani me hai? Shift se neeche, jump se upar — pathfinder pani me bhram jata hai.
    // Xp farmer apni spot pe hai to chhedo mat, wahan uska apna shift-loop chalta hai.
    const atFarmerSpot = xpFarmerOn && Math.hypot(here.x - XP_FARMER.x, here.z - XP_FARMER.z) < 4;
    if (inWaterNow() && !atFarmerSpot) {
      const gp = bot.pathfinder && bot.pathfinder.goal ? bot.pathfinder.goal : null;
      let target = gp && typeof gp.x === 'number' ? new Vec3(gp.x, gp.y, gp.z) : null;
      // Goal nahi ya goal yahin hai — kinara dhundo, warna bot pool me hamesha tairta rahega.
      if (!target || Math.hypot(target.x - here.x, target.z - here.z) < 2) {
        target = findShoreTarget(here);
        if (target) log(`movement: kinara mila ${Math.round(target.x)},${Math.round(target.z)} — bahar nikal raha hoon`);
      }
      if (!target) {
        proMovementTick.waterSince = proMovementTick.waterSince || Date.now();
        if (Date.now() - proMovementTick.waterSince > 10000 && Date.now() - lastVoidWarpAt > 20000) {
          lastVoidWarpAt = Date.now();
          log('movement: paani me 10s se phansa hoon, /spawn bhej raha hoon');
          doCommand('spawn');
          proMovementTick.waterSince = 0;
          return;
        }
        if (!proMovementTick.swimUntil || Date.now() > proMovementTick.swimUntil) {
          proMovementTick.swimUntil = Date.now() + 5000;
          log('movement: pani me hoon, kinara dhoondh raha hoon');
        }
        await swimToward(new Vec3(here.x + 0.5, here.y + 1, here.z + 0.5), 800);
        return;
      }
      proMovementTick.waterSince = 0;
      if (!proMovementTick.swimUntil || Date.now() > proMovementTick.swimUntil) {
        proMovementTick.swimUntil = Date.now() + 5000;
        log('movement: pani me hoon, shift/jump se taira raha hoon');
      }
      await swimToward(target, 1200);
      return;
    }

    // Hawa me latak gaya (server desync)? Sneak + jump se resync karo.
    const vy = bot.entity.velocity ? Math.abs(bot.entity.velocity.y || 0) : 0;
    if (!bot.entity.onGround && vy < 0.03) {
      airSince = airSince || Date.now();
      if (Date.now() - airSince > 2500) {
        log('movement: hawa me atka hua hoon, resync kar raha hoon');
        try { bot.setControlState('sneak', true); } catch (e) {}
        await sleep(300);
        try { bot.setControlState('sneak', false); bot.setControlState('jump', true); } catch (e) {}
        await sleep(220);
        try { bot.setControlState('jump', false); } catch (e) {}
        airSince = 0;
        return;
      }
    } else {
      airSince = 0;
    }

    // Bot sach me block ke andar hai? Sirf tab jab feet AUR head dono solid ho.
    // (Pehle 0.9/1.7 probe har cheez "inside" maan leta tha aur bot khud ke niche hole khod ke gir jata tha.)
    const insideSolid = feet && head && feet.boundingBox === 'block' && head.boundingBox === 'block';
    const safeToDig = feet && feet.diggable && !xpFarmerOn && !isProtectedPos(feet.position) && !isBuildBlockName(feet.name) && /^(stone|cobblestone|deepslate|dirt|grass_block|sand|gravel|netherrack|andesite|diorite|granite|tuff|calcite|coal_ore|iron_ore|copper_ore|deepslate_.*)$/.test(feet.name);
    if (insideSolid && safeToDig) {
      log(`movement: embedded in ${feet.name}, digging out`);
      try {
        await equipBestTool('pickaxe');
        await bot.dig(feet);
      } catch (e) {}
      if (currentTask && /pvp|attack|grind-mobs/.test(currentTask.type)) void equipBestWeapon();
      return;
    }

    const isDanger = (b) => !!b && /lava|fire|magma_block|cactus|sweet_berry_bush|powder_snow/.test(b.name);
    if (isDanger(feet) || isDanger(head)) {
      const bad = feet && isDanger(feet) ? feet.name : (head ? head.name : '?');
      log(`movement: escaping ${bad}`);
      const dirs = ['forward', 'left', 'right', 'back'];
      const d = dirs[Math.floor(Math.random() * dirs.length)];
      try {
        bot.setControlState('jump', true);
        bot.setControlState(d, true);
      } catch (e) {}
      await sleep(250);
      try {
        bot.setControlState('jump', false);
        bot.setControlState(d, false);
      } catch (e) {}
      return;
    }

    // Xp farmer ko bilkul standing-still chahiye. Stuck-recovery, jump, dig,
    // pillar-escape — kuch mat karo, warna bot apne farm spot se chala jata hai.
    if (xpFarmerOn) {
      try { bot.setControlState('sneak', true); } catch (e) {}
      try { bot.setControlState('forward', false); } catch (e) {}
      try { bot.setControlState('back', false); } catch (e) {}
      try { bot.setControlState('left', false); } catch (e) {}
      try { bot.setControlState('right', false); } catch (e) {}
      try { bot.setControlState('jump', false); } catch (e) {}
      try { bot.setControlState('sprint', false); } catch (e) {}
      moveSample = { key: '', at: 0, stuck: 0, stuckSince: 0 };
      return;
    }

    // Paani me phansa hai? Pathfinder paani se nahi nikal pata — kinare ka block tod ke bahar jao.
    const inWater = (feet && /water/.test(feet.name)) || (head && /water/.test(head.name));
    if (inWater) {
      const waterDirs = [[1, 0], [-1, 0], [0, 1], [0, -1]];
      // Kinare par jo bhi solid block hai (feet ya head level) — dono tod ke rasta banao.
      const out = waterDirs.find(([dx, dz]) => {
        const atFeet = bot.blockAt(here.offset(dx, 0, dz));
        const atHead = bot.blockAt(here.offset(dx, 1, dz));
        const solidFeet = atFeet && atFeet.boundingBox === 'block' && atFeet.diggable;
        const solidHead = atHead && atHead.boundingBox === 'block' && atHead.diggable;
        return solidFeet || solidHead;
      });
      if (out) {
        const [dx, dz] = out;
        proMovementTick.waterTries = (proMovementTick.waterTries || 0) + 1;
        const wall = bot.blockAt(here.offset(dx, 0, dz));
        const headWall = bot.blockAt(here.offset(dx, 1, dz));
        try { if (headWall && headWall.boundingBox === 'block' && headWall.diggable && !isProtectedPos(headWall.position) && !isBuildBlockName(headWall.name)) await bot.dig(headWall); } catch (e) {}
        try { if (wall && wall.boundingBox === 'block' && wall.diggable && !isProtectedPos(wall.position) && !isBuildBlockName(wall.name)) await bot.dig(wall); } catch (e) {}

        const target = new Vec3(here.x + dx + 0.5, here.y, here.z + dz + 0.5);
        try { await bot.lookAt(target, true); } catch (e) {}
        try {
          bot.setControlState('jump', true);
          bot.setControlState('forward', true);
          bot.setControlState('sprint', true);
        } catch (e) {}
        await sleep(800);
        try {
          bot.setControlState('jump', false);
          bot.setControlState('forward', false);
          bot.setControlState('sprint', false);
        } catch (e) {}

        if (!proMovementTick.waterLogAt || Date.now() - proMovementTick.waterLogAt > 5000) {
          proMovementTick.waterLogAt = Date.now();
          log(`movement: paani se bahar nikal raha hoon (try ${proMovementTick.waterTries}, ${wall ? wall.name : '?'} hataya)`);
        }
        return;
      }
      if ((proMovementTick.waterTries = (proMovementTick.waterTries || 0) + 1) > 40) {
        // Charo taraf paani hi paani — hilna bekaar, log me saaf likh do.
        if (!proMovementTick.waterLogAt || Date.now() - proMovementTick.waterLogAt > 20000) {
          proMovementTick.waterLogAt = Date.now();
          log('movement: paani me phansa hoon, kinara nahi mil raha — "surface" ya /tp chahiye');
        }
        return;
      }
    }

    const goal = bot.pathfinder ? bot.pathfinder.goal : null;
    // Recovery sirf tab jab bot kuch kar raha ho (goal ya koi task) — idle bot ko chedna nahi.
    const taskActive = !!(goal || woodBusy || grindMode || tunnelBusy || roomBusy || currentTask);

    // Aage khadda ho to pul bana do (pathfinder gaps se darta hai).
    if (taskActive && bot.entity.onGround && !bot.targetDigBlock) {
      const bridged = await tryBridge();
      if (bridged) return;
    }

    // Fast speed: sprint hamesha on.
    try { if (!bot.controlState.sprint) bot.setControlState('sprint', true); } catch (e) {}

    // Chopping/digging ke waqt bot jaan-boojh ke khada hota hai — usko stuck na samjho.
    if (bot.targetDigBlock) {
      moveSample = { key: '', at: 0, stuck: 0 };
      return;
    }
    // Idle bot (koi goal/task nahi) ko recover mat karo — warna /spawn bhej dega.
    if (!taskActive) {
      moveSample = { key: '', at: 0, stuck: 0, stuckSince: 0 };
      return;
    }

    // Pathfinder khud movement manage kar raha hai — uska goal/path chedein mat.
    // Warna jump/repath//spawn pathfinder se ladte hain aur dono fail hote hain.
    if (goal) {
      moveSample = { key: '', at: 0, stuck: 0, stuckSince: 0 };
      return;
    }

    // Stuck detection: kaunse block me khada hai + kitni der se hil nahi raha.
    // (Pathfinder soch raha ho to bhi keys nahi dabti, isliye keys ka intezaar nahi.)
    const now = Date.now();
    const key = `${Math.floor(p.x)},${Math.floor(p.y)},${Math.floor(p.z)}`;
    if (moveSample.key !== key) {
      moveSample = { key, at: now, stuck: 0, stuckSince: 0 };
      return;
    }
    // Pathfinder abhi path soch raha hai (goal set, par path empty) — usko time do.
    if (goal && bot.pathfinder && !bot.pathfinder.isMoving()) {
      if (!moveSample.thinkSince) moveSample.thinkSince = now;
      if (now - moveSample.thinkSince < 15000) {
        moveSample.at = now;
        moveSample.stuck = 0;
        moveSample.stuckSince = 0;
        return;
      }
    } else {
      moveSample.thinkSince = 0;
    }
    moveSample.stuck = moveSample.stuck || 0;
    if (!moveSample.stuckSince) moveSample.stuckSince = now;
    if (now - moveSample.at < 1800) return;
    moveSample.at = now;
    moveSample.stuck++;
    // Pathfinder ko saans lene do — turant goal cancel karna hi "bot hilta nahi" ka reason tha.
    if (moveSample.stuckSince && now - moveSample.stuckSince < 3200) return;

    // Ek 1x1 pillar ke upar khada hai? Pathfinder 5+ block drop refuse karta hai —
    // isliye khud neeche utro. (Yahi wajah thi ki bot hilta hi nahi tha.)
    const belowFeet = bot.blockAt(here.offset(0, -1, 0));
    const neighboursEmpty = [[1, 0], [-1, 0], [0, 1], [0, -1]].every(([dx, dz]) => {
      const b = bot.blockAt(here.offset(dx, -1, dz));
      return !b || b.boundingBox !== 'block';
    });
    if (belowFeet && belowFeet.boundingBox === 'block' && neighboursEmpty) {
      log('movement: 1-block pillar pe hoon, neeche utar raha hoon');
      try { bot.pathfinder.setGoal(null); } catch (e) {}
      await pressFor('forward', 900, false);
      await sleep(600);
      return;
    }

    // Sar par block hai? Jump kaam nahi karega — pehle sar kholo.
    const head2 = bot.blockAt(here.offset(0, 2, 0));
    if (head2 && head2.boundingBox === 'block' && head2.diggable) {
      log(`movement: sar par ${head2.name} hai, jump ke liye jagah bana raha hoon`);
      await clearBlocksAt(here.offset(0, 1, 0), 2);
    }

    // Ladder: ledge se neeche utro -> deewar ho to jump -> side step -> deewar tod -> pocket -> /spawn.
    // (Pehle ye seedha jump karta tha, isliye ledge pe khada bekaar uchhalta rehta tha.)
    if (moveSample.stuck === 1) {
      const drop = findDropTarget();
      if (drop) {
        log('movement: ledge hai, neeche utar raha hoon');
        try { bot.pathfinder.setGoal(null); } catch (e) {}
        await walkToward(drop, 900, false);
        await sleep(500);
        return;
      }
      if (frontBlocked()) {
        log('movement: deewar hai, jump');
        await jumpFor(220);
        return;
      }
      const d = Math.random() < 0.5 ? 'left' : 'right';
      await pressFor(d, 420, false);
      return;
    }
    if (moveSample.stuck === 2) {
      if (frontBlocked()) await jumpForward(480);
      else await pressFor(Math.random() < 0.5 ? 'left' : 'right', 500, false);
      return;
    }
    if (moveSample.stuck === 4) {
      const dug = await clearFrontPocket(1, 3);
      log(`movement: deewar thi, ${dug} block toda`);
      await jumpForward(500);
      return;
    }
    if (moveSample.stuck === 5) {
      const dug = await clearFrontPocket(2, 3);
      log(`movement: 2 block andar tak raasta khoda (${dug} blocks)`);
      await jumpForward(600);
      return;
    }

    moveSample.stuck = 0;
    const stuckFor = now - moveSample.stuckSince;

    // Bahut der se atka hua: goal clear karke server ke /spawn se nikal jao.
    if (stuckFor > 20000) {
      log(`movement: ${Math.round(stuckFor / 1000)}s se atka hoon — /spawn bhej raha hoon`);
      try { bot.pathfinder.setGoal(null); } catch (e) {}
      doCommand('spawn');
      moveSample = { key: '', at: 0, stuck: 0, stuckSince: 0 };
      await sleep(4000);
      return;
    }

    log('movement: stuck, repathing');
    try { bot.pathfinder.setGoal(goal); } catch (e) {}
  } catch (e) {
  } finally {
    proMovementTick.busy = false;
  }
}

function stopAutoWork(reason = '') {
  if (!autoWorkKind && !(grindMode && grindAuto)) return;
  const kind = autoWorkKind || (grindMode ? `grind-${grindMode}` : 'auto');
  autoWorkKind = null;
  autoWorkUntil = 0;
  if (grindMode && grindAuto) stopGrind();
  if (woodBusy) stopWood();
  log(`auto: ${kind} band (${reason})`);
}

function doAuto(args) {
  const on = args && typeof args.on === 'boolean' ? args.on : !CONFIG.autoMode;
  CONFIG.autoMode = on;
  if (!on) stopAutoWork('owner ne off kiya');
  else autoWorkCooldownUntil = 0;
  log(`auto mode ${on ? 'on' : 'off'}`);
  queueChat(on
    ? 'Auto mode on: server khali ho to khud grind/mine/gear sambhalunga.'
    : 'Auto mode off: ab sirf orders par kaam karunga.');
}

// Server khali ho to bot khud kaam dhoondhe — mob grind, mining, gear, food.
async function autoWorkTick() {
  if (!CONFIG.autoMode || !bot || !bot.entity || xpFarmerOn || rotating || connecting) return;
  if (autoWorkKind && Date.now() > autoWorkUntil) {
    stopAutoWork('time complete');
    autoWorkCooldownUntil = Date.now() + 45000;
    return;
  }
  // Koi asli player online hai? Uska kaam priority, auto band.
  const humans = onlinePlayerNames();
  if (humans.length) {
    if (grindMode && grindAuto) stopGrind();
    if (autoWorkKind) stopAutoWork('player online');
    return;
  }
  if (Date.now() < autoWorkCooldownUntil) return;
  if (fightActive || gearBusy || grindMode || woodBusy || tunnelBusy || roomBusy || currentTask) return;
  if (Date.now() - lastAutoWorkAt < 15000) return;
  lastAutoWorkAt = Date.now();

  // Gear kho gaya? Pehle wapas lao.
  const woodReady = countLogs() > 0 || countPlanks() >= 5;
  if (!bestWeapon() || (!findPickaxe() && woodReady)) {
    log('auto: gear missing, recovery start');
    await ensureGear(false, { allowRejoin: false });
    return;
  }
  await equipBestWeapon();
  await equipBestArmor();

  // Bhookh/HP low — pehle khao ya shikaar karo.
  if ((typeof bot.food === 'number' && bot.food <= 12) || (typeof bot.health === 'number' && bot.health <= 14)) {
    if (hasFoodItem()) { if (await tryEat()) return; }
    else if (await huntFood()) return;
  }

  // Raat ya kam HP: mob grind (XP + loot). Din: mining.
  const mode = isNight() || bot.health < 14 ? 'mobs' : 'mine';
  startGrind(mode, bot.entity.position.clone(), mode === 'mobs' ? 20 : 24, { auto: true });
  autoWorkKind = `grind-${mode}`;
  autoWorkUntil = Date.now() + (mode === 'mobs' ? 6 : 8) * 60 * 1000;
  log(`auto: server khali hai, ${mode} grind ${Math.round((autoWorkUntil - Date.now()) / 60000)}m ke liye`);
}

function startActions() {
  clearTimers();
  lastTick = Date.now();

  actionTimer = setInterval(() => {
    if (!bot || !bot.entity) return;
    try {
      if (Date.now() - lastLandmarkScanAt > 45000) recordLandmarks(true);
      const busy = !!grindMode || woodBusy || tunnelBusy || roomBusy || gearBusy || (currentTask && ['come', 'follow', 'goto', 'mine', 'collect', 'attack', 'pvp', 'wood', 'grind-mobs', 'grind-mine', 'grind-farm', 'tunnel', 'roommine', 'deposit'].includes(currentTask.type));

      // Pathfinding ke waqt jump/look interfere karega, sirf arm swing.
      if (busy) {
        bot.swingArm('right');
        return;
      }

      // Xp farmer ko koi anti-afk jump/swing nahi — uska apna shift-loop chalta hai.
      if (xpFarmerOn) return;

      // Small anti-AFK actions: jump in place, swing arm, look around.
      bot.setControlState('jump', true);
      setTimeout(() => { try { bot.setControlState('jump', false); } catch (e) {} }, 250);
      bot.swingArm('right');
      const yaw = (bot.entity.yaw || 0) + (Math.random() - 0.5) * 0.8;
      bot.look(yaw, bot.entity.pitch || 0, false).catch(() => {});
      log('anti-afk action at', bot.entity.position ? bot.entity.position.toString() : '?');
    } catch (e) {
      log('action error:', e.message);
    }
  }, CONFIG.actionInterval);

  // Pro survival loop: auto-armor, auto-eat, auto-defend, flee, food hunt.
  combatTimer = setInterval(() => {
    if (!bot || !bot.entity) return;
    try {
      if (Date.now() - lastArmorAt > 30000) {
        lastArmorAt = Date.now();
        void equipBestArmor();
        void equipOffhand();
        const woodReady = countLogs() > 0 || countPlanks() >= 5;
        if (!xpFarmerOn && (!bestWeapon() || (!findPickaxe() && woodReady))) void ensureGear();
      }

      if ((typeof bot.food === 'number' && bot.food <= 14) || (typeof bot.health === 'number' && bot.health <= 14)) {
        if (Date.now() - lastEatAt > 6000) void tryEat();
      }

      // Xp farmer ko spot par hi khada rehna hai — fight/flee/food-hunt nahi.
      if (xpFarmerOn) return;

      // Khana khatam aur bhookh zyada — paas ka janwar shikaar karo.
      if (typeof bot.food === 'number' && bot.food <= 10 && !hasFoodItem() && !fightActive && Date.now() - lastFoodHuntAt > 20000) {
        void huntFood();
      }

      const hp = typeof bot.health === 'number' ? bot.health : 20;
      const grace = Date.now() < spawnGraceUntil;
      if (grace) return;
      const threat = findThreat(hp <= 16 ? 16 : 12);
      if (threat && !fightActive && (!currentTask || currentTask.type !== 'pvp')) {
        const dist = threat.position.distanceTo(bot.entity.position);
        const dangerous = /^(creeper|warden|ravager|ghast|blaze|witch|piglin_brute|breeze)$/.test(threat.name);
        if (dangerous && dist <= 8) {
          void fleeFrom(threat, 2800);
        } else if (hp <= 6 && !hasFoodItem() && dist <= 6) {
          void fleeFrom(threat, 2400);
        } else if (dist <= 10 && Date.now() - lastAutoDefendAt > 2500) {
          lastAutoDefendAt = Date.now();
          const id = threat.id;
          log(`auto-defend: ${threat.name} (hp ${hp}, ${dist.toFixed(1)}b)`);
          proFight(() => bot.entities[id], { maxMs: 15000, retreatHealth: 8, anchor: null }).catch(() => {});
        }
      }

      // Health bahut kam aur koi mob nahi — ghar par safe ho jao.
      if (hp <= 8 && !findThreat(10) && !fightActive && Date.now() - lastHomeSafeAt > 120000) {
        void goSafeHome('HP low');
      }
    } catch (e) {
      log('combat timer error:', e.message);
    }
  }, 1500);

  // Auto mode: server khali ho to khud kaam dhoondo.
  autoWorkTimer = setInterval(() => {
    void autoWorkTick();
  }, 30000);

  // Pro movement assist timer.
  moveTimer = setInterval(() => {
    void proMovementTick();
  }, 120);

  watchdogTimer = setInterval(() => {
    if (!bot || !bot.entity) return;
    const silentFor = Date.now() - lastTick;
    if (silentFor > CONFIG.watchdogTimeout) {
      log(`watchdog: no server tick for ${Math.round(silentFor / 1000)}s, reconnecting`);
      try { bot.quit('watchdog'); } catch (e) {}
      setTimeout(() => {
        if (!bot || !bot.entity) scheduleReconnect(5000, 'watchdog fallback');
      }, 3000);
    }
  }, 30000);
}

// Spawn/respawn ke baad pro recovery: seed/landmarks load, gear, spawn-camp check.
function onSpawnPro() {
  loadSeed();
  loadLandmarks();
  fightActive = false;
  autoWorkCooldownUntil = 0;
  // Server spawn pe teleport karta hai aur health/food packets thodi der se aate hain.
  // Is window me low-HP logic chalega to bot bewajah home bhaag jata hai.
  spawnGraceUntil = Date.now() + 8000;
  setTimeout(async () => {
    if (!bot || !bot.entity) return;
    recordLandmarks(true);
    regearPending = false;

    // Pehle jaan bachao: spawn par player/mob camp ho to ghar bhaago, gear baad me.
    const recent = deathHistory.filter((d) => Date.now() - d.at < 240000);
    const killer = nearestPlayerEntity(12);
    if (recent.length >= 2 || (killer && typeof bot.health === 'number' && bot.health <= 12)) {
      log(`spawn: repeat death (${recent.length}) / player paas — escaping spawn first`);
      await escapeSpawnCamp(killer ? 'player near spawn' : 'repeat death');
      if (!bot || !bot.entity) return;
    } else if (isNight() && typeof bot.health === 'number' && bot.health > 0 && bot.health <= 12) {
      await goSafeHome('night low hp');
      if (!bot || !bot.entity) return;
    }

    if (!bestWeapon() || !findPickaxe()) {
      // Spawn hub par ped/chest nahi hote — pehle ghar jao, wahan gear/chest/trees milte hain.
      await goSafeHome('gear recovery');
      if (!bot || !bot.entity) return;
      if (!bestWeapon() || !findPickaxe()) {
        await ensureGear(false, { allowRejoin: false });
      }
    } else {
      await equipBestWeapon();
      await equipBestArmor();
      await equipOffhand();
      gearRejoinCount = 0;
    }
    if (!bot || !bot.entity) return;
    // Gear ready hone ke baad purana grind resume karo.
    if (grindMode) resumeGrind();
  }, 3200);
}

// ===== Owner gate =====
// Farmer mode me join karne se pehle server ping se dekh lete hain ke owner online hai ya nahi.
function getPingLib() {
  if (mcPingLib) return mcPingLib;
  try {
    mcPingLib = require('minecraft-protocol');
  } catch (e) {
    log('owner gate: minecraft-protocol nahi mila — bina gate join karunga:', e.message);
  }
  return mcPingLib;
}

function pingServerPlayers() {
  const lib = getPingLib();
  if (!lib) return Promise.resolve('noping');
  return new Promise((resolve) => {
    try {
      lib.ping(
        { host: CONFIG.host, port: CONFIG.port, version: CONFIG.version, closeTimeout: 8000 },
        (err, res) => {
          if (err || !res || !res.players) {
            resolve(null);
            return;
          }
          const names = (res.players.sample || []).map((p) => String(p && p.name ? p.name : '').toLowerCase());
          resolve({ online: res.players.online || 0, names });
        }
      );
    } catch (e) {
      resolve(null);
    }
  });
}

// Game ke andar player list se owner check (leave karne ke liye).
function ownerInGame() {
  if (!bot || !bot.players) return false;
  return Object.keys(bot.players).some(isOwnerGateName);
}

async function ownerSeenOnServer() {
  const info = await pingServerPlayers();
  if (info === 'noping') return true; // check hi nahi kar sakte — purana behaviour
  if (!info) return false; // server band/sleep — owner bhi join nahi kar sakta
  return info.names.some(isOwnerGateName);
}

// Farmer mode me join se pehle owner ka intezaar.
async function connectIfOwnerOnline() {
  if (!xpFarmerOn) {
    connect();
    return;
  }
  if (ownerPollBusy) return;
  ownerPollBusy = true;
  try {
    const online = await ownerSeenOnServer();
    if (!online) {
      if (!ownerLastLogAt || Date.now() - ownerLastLogAt > 300000) {
        ownerLastLogAt = Date.now();
        log(`owner gate: ${OWNER_GATE_NAME} game me nahi hai — bot bahar rahega (${Math.round(OWNER_POLL_MS / 1000)}s me dubara check)`);
      }
      scheduleReconnect(OWNER_POLL_MS, 'owner offline');
      return;
    }
    log(`owner gate: ${OWNER_GATE_NAME} online hai — bot join kar raha hai`);
    connect();
  } finally {
    ownerPollBusy = false;
  }
}

// Game me rehte hue owner nikal gaya to bot bhi leave kare.
// Crouch pakad ke rakho: pathfinder/unstick controls clear karte hain, isliye
// har 500ms me sneak dubara on karte hain aur ek baar server pose verify karte hain.
let sneakKeeperTimer = null;
function startSneakKeeper() {
  if (sneakKeeperTimer) return;
  sneakKeeperTimer = setInterval(() => {
    if (!xpFarmerOn || !bot || !bot.entity) return;
    try {
      bot.setControlState('sneak', true);
    } catch (e) {}
  }, 500);
  setTimeout(() => {
    if (!bot || !bot.entity) return;
    const md = bot.entity.metadata;
    const flags = md && typeof md === 'object' ? md[0] : null;
    log(
      `xp farmer: crouch ${
        typeof flags === 'number' ? ((flags & 0x02) ? 'ON (server pose sneak)' : 'OFF (server pose standing)') : 'set'
      }`
    );
  }, 4000);
}

function startOwnerWatcher() {
  if (ownerWatchTimer) return;
  ownerWatchTimer = setInterval(() => {
    if (!xpFarmerOn || !bot || !bot.entity) return;
    if (Date.now() - ownerJoinedAt < 30000) return; // player list load hone do
    if (ownerInGame()) return;
    log(`owner gate: ${OWNER_GATE_NAME} game me nahi hai — bot leave kar raha hoon`);
    clearMoveControls();
    xpFarmerGen++;
    try {
      bot.quit('owner-offline');
    } catch (e) {}
  }, 10000);
}

function connect() {
  if (connecting) return;
  connecting = true;
  log(`connecting to ${CONFIG.host}:${CONFIG.port} as ${CONFIG.username} ...`);

  try {
    bot = mineflayer.createBot({
      host: CONFIG.host,
      port: CONFIG.port,
      username: CONFIG.username,
      auth: CONFIG.auth,
      version: CONFIG.version,
    });
  } catch (e) {
    connecting = false;
    log('createBot failed:', e.message);
    scheduleReconnect(CONFIG.reconnectDelay, 'createBot failed');
    return;
  }

  if (pathfinderLib) {
    try {
      bot.loadPlugin(pathfinderLib.pathfinder);
    } catch (e) {
      log('pathfinder load error:', e.message);
    }
  }

  bot.on('login', () => {
    log('logged in');
    const n = patchSnowCollision();
    if (n) log(`snow collision patch: ${n} states`);
  });

  // Paper "moved wrongly" loop ka signature: server bot ko baar-baar wahi
  // fractional Y par correct karta hai (snow layer) aur bot airborne rehta hai.
  // Normal walking par bhi position packets aate hain, isliye sirf Y-pattern dekho.
  try {
    bot._client.on('position', (p) => {
      if (!bot || !bot.entity || desyncEscaping) return;
      const now = Date.now();
      const frac = Math.abs(p.y - Math.round(p.y));
      const airborne = bot.entity.onGround === false;
      if (frac > 0.15 && airborne && Math.abs(p.y) > 1) {
        if (desyncLastY !== null && Math.abs(p.y - desyncLastY) < 0.05) {
          desyncTpTimes.push(now);
        } else {
          desyncTpTimes = [now];
        }
        desyncLastY = p.y;
        while (desyncTpTimes.length && now - desyncTpTimes[0] > 4000) desyncTpTimes.shift();
        if (desyncTpTimes.length >= 6) {
          desyncTpTimes = [];
          desyncLastY = null;
          void escapeDesync(`server y=${p.y.toFixed(2)} teleport loop`);
        }
      } else {
        desyncTpTimes = [];
        desyncLastY = null;
      }
    });
  } catch (e) {}

  bot.on('spawn', () => {
    connecting = false;
    rotating = false;
    lastTick = Date.now();
    desyncTpTimes = [];
    desyncLastY = null;
    patchSnowCollision();
    // Health/food packets spawn ke turant baad 0 aa sakte hain — false low-HP actions rok do.
    spawnGraceUntil = Date.now() + 8000;
    loadBiomes();
    loadTrees();
    recordBiome(true);
    recordTreesNearby(24);
    const dim = bot.game && bot.game.dimension ? bot.game.dimension : '?';
    log('spawned at', bot.entity && bot.entity.position ? bot.entity.position.toString() : '?', 'dimension=' + dim);
    ownerJoinedAt = Date.now();
    startBuildProtector();
    setupPathfinder();
    startActions();
    startCommandFileWatcher();
    if (xpFarmerOn) {
      // Xp farmer mode me rotation/grind/auto-rescue band - bas shift me spot par khada rehna.
      startOwnerWatcher();
      startSneakKeeper();
      void runXpFarmer(++xpFarmerGen);
      return;
    }
    onSpawnPro();
    scheduleRotation();
    setTimeout(() => {
      if (bot && bot.entity && !gearBusy && !fightActive && !currentTask) void autoRescue();
    }, 9000);
  });

  // Server ne khud teleport kiya (/tp, /home, respawn) — pathfinder purane goal
  // ki taraf wapas na bhage, warna spot par aaya bot chala jata hai.
  bot.on('forcedMove', () => {
    lastServerTeleportAt = Date.now();
    try { if (bot && bot.pathfinder) bot.pathfinder.setGoal(null); } catch (e) {}
    clearMoveControls();
    if (bot && bot.entity) {
      bot.entity.velocity = new Vec3(0, 0, 0);
      // Jahan bhi server ne bheja (/home, /tp, spawn) wahan ke aas-paas build safe rakho.
      protectArea(bot.entity.position.x, bot.entity.position.y, bot.entity.position.z, 6, 4, 6, 'teleport');
    }
    if (xpFarmerOn) setTimeout(() => askSetFarmerHome(), 1500);
  });

  bot.on('chat', (username, message) => handleChat(username, message, false));
  bot.on('whisper', (username, message) => handleChat(username, message, true));

  // Owner ne leave kiya to farmer ko turant bahar karo (20s watcher ka wait nahi).
  bot.on('playerLeave', (player) => {
    try {
      if (!xpFarmerOn || !player || !player.username) return;
      if (!isOwnerGateName(player.username)) return;
      log(`owner gate: ${OWNER_GATE_NAME} ne leave kiya — farmer abhi leave kar raha hoon`);
      clearMoveControls();
      xpFarmerGen++;
      setTimeout(() => {
        if (!xpFarmerOn || ownerInGame()) return;
        try { if (bot) bot.quit('owner-offline'); } catch (e) {}
      }, 1200);
    } catch (e) {}
  });

  // /sethome /home ke server jawab log karo (farmer ko debug karna aasan ho).
  bot.on('message', (m) => {
    if (!xpFarmerOn) return;
    const s = m.toString().trim();
    if (!s || !/home|sethome/i.test(s)) return;
    log(`xp farmer: server msg: ${s.slice(0, 140)}`);
    if (/(permission|not allowed|cannot|can't|can not|no home|not found|invalid|maximum|limit|already|unknown)/i.test(s)) {
      xpHomeFailedAt = Date.now();
    }
  });

  bot.on('goal_reached', () => {
    if (currentTask) log(`task ${currentTask.type} goal reached`);
    currentTask = null;
  });

  bot.on('path_update', (r) => {
    if (r && r.status === 'noPath') {
      log('pathfinder: no path found');
      currentTask = null;
    }
  });

  // Track server ticks to detect zombie connections.
  bot.on('physicsTick', () => { lastTick = Date.now(); });

  bot.on('death', () => {
    const pos = bot && bot.entity ? bot.entity.position.toString() : '?';
    log(`died; respawning (at ${pos}, hp ${bot && bot.health}, food ${bot && bot.food})`);
    if (bot && bot.entity) {
      deathHistory.push({
        x: bot.entity.position.x,
        y: bot.entity.position.y,
        z: bot.entity.position.z,
        at: Date.now(),
      });
      deathHistory = deathHistory.filter((d) => Date.now() - d.at < 300000).slice(-12);
      const here = bot.entity.position.floored();
      const around = [];
      for (const [dx, dy, dz] of [[1, 0, 0], [-1, 0, 0], [0, 1, 0], [0, -1, 0], [0, 0, 1], [0, 0, -1], [0, -2, 0]]) {
        const b = bot.blockAt(here.offset(dx, dy, dz));
        if (b && b.name !== 'air') around.push(b.name);
      }
      log(`death context: around=[${around.join(', ')}] velocity=${bot.entity.velocity ? bot.entity.velocity.toString() : '?'}`);
    }
    fightToken++;
    fightActive = false;
    woodGen++;
    woodBusy = false;
    currentTask = null;
    clearGrindTimer();
    grindBusy = false;
    stopAutoWork('death');
    if (onlinePlayerNames().length) queueChat('Main mar gaya, respawn ho raha hoon...');
    try { bot.respawn(); } catch (e) { log('respawn error:', e.message); }
  });

  bot.on('kicked', (reason) => {
    log('kicked:', typeof reason === 'string' ? reason : JSON.stringify(reason));
  });

  bot.on('error', (err) => {
    const msg = err && err.message ? err.message : String(err);
    log('error:', msg);
    const offline = /ECONNREFUSED|ETIMEDOUT|ENOTFOUND|ECONNRESET|socket closed/i.test(msg);
    if (!bot || !bot.entity) {
      connecting = false;
      clearTimers();
      scheduleReconnect(offline ? CONFIG.offlineRetryDelay : CONFIG.reconnectDelay, 'connection error');
    }
  });

  bot.on('end', (reason) => {
    log('disconnected:', reason || 'unknown');
    const wasRotating = rotating;
    const wasRegear = regearPending;
    connecting = false;
    rotating = false;
    clearTimers();
    clearRotationTimer();
    clearGrindTimer();
    grindBusy = false;
    gearGen++;
    gearBusy = false;
    fightActive = false;
    autoWorkKind = null;
    autoWorkUntil = 0;
    woodGen++;
    woodBusy = false;
    bot = null;
    pathfinderReady = false;
    currentTask = null;

    if (wasRotating && reconnectTimer) {
      clearTimeout(reconnectTimer);
      reconnectTimer = null;
    }
    scheduleReconnect(
      wasRegear ? 2500 : (wasRotating ? CONFIG.rotationReconnectDelay : CONFIG.reconnectDelay),
      wasRegear ? 'regear' : (wasRotating ? 'rotation' : 'disconnected')
    );
  });
}

process.on('uncaughtException', (e) => log('uncaughtException:', e && e.stack ? e.stack : e));
process.on('unhandledRejection', (e) => log('unhandledRejection:', e && e.stack ? e.stack : e));
process.on('SIGINT', () => { log('SIGINT, shutting down'); try { if (bot) bot.quit('shutdown'); } catch (e) {} process.exit(0); });
process.on('SIGTERM', () => { log('SIGTERM, shutting down'); try { if (bot) bot.quit('shutdown'); } catch (e) {} process.exit(0); });

try {
  pathfinderLib = require('mineflayer-pathfinder');
} catch (e) {
  log('pathfinder module missing:', e.message);
}

// Ek hi instance chale — do bot same naam se Aternos kick karta hai.
function acquireLock() {
  return new Promise((resolve) => {
    const srv = net.createServer();
    srv.once('error', (e) => {
      if (e && e.code === 'EADDRINUSE') {
        log('another afk.js instance already running — exiting');
        process.exit(0);
      }
      resolve(); // koi doosri error ho to bhi bot chalne do
    });
    srv.listen(33917, '127.0.0.1', () => {
      srv.unref();
      resolve();
    });
  });
}

(async () => {
  await acquireLock();
  loadState();
  loadSeed();
  loadLandmarks();
  GEMINI_KEY = loadGeminiKey();

  log('=== Aternos AFK keeper starting ===');
  log(`bot=${CONFIG.username} ai=${GEMINI_KEY ? `gemini(${CONFIG.geminiModels.join(' -> ')})` : 'rule-based only'} rotation=${Math.round(CONFIG.rotationIntervalMs / 60000)}m`);
  if (!GEMINI_KEY) log('ai: gemini key nahi mili — bot sirf rule-based reply dega');
  connectIfOwnerOnline();

  // GitHub Actions job limit se pehle clean exit (naya job turant reconnect karega).
  if (CONFIG.maxRuntimeMin > 0) {
    const ms = Math.max(0.05, CONFIG.maxRuntimeMin) * 60 * 1000;
    log(`runtime limit: ${CONFIG.maxRuntimeMin} min, phir clean shutdown`);
    setTimeout(() => {
      log('runtime limit reached — clean shutdown');
      try { if (bot) bot.quit('runtime-limit'); } catch (e) {}
      setTimeout(() => process.exit(0), 4000);
    }, ms);
  }
})();
