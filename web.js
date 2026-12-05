// AyaanXBot control panel — bot ko web se on rakhta hai (supervisor + dashboard).
// Zero dependency: sirf Node ka built-in http. Run: node web.js
const http = require('http');
const fs = require('fs');
const net = require('net');
const path = require('path');
const { spawn } = require('child_process');

const ROOT = __dirname;
const LOG_FILE = path.join(ROOT, 'logs', 'afk.log');
const CMD_FILE = path.join(ROOT, 'cmd.txt');
const STATE_FILE = path.join(ROOT, 'state.json');
const BOT_ENTRY = path.join(ROOT, 'afk.js');
const LOCK_PORT = 33917;

const PORT = Number(process.env.PORT) || 8090;
// Hosting (Render etc.) par HOST=0.0.0.0 chahiye; local par sirf 127.0.0.1.
const HOST = process.env.HOST || (process.env.PORT ? '0.0.0.0' : '127.0.0.1');

let child = null;
let startedAt = 0;
let restarts = 0;
let wantRunning = true;
let lastExit = null;

function stamp() {
  return new Date().toISOString().replace('T', ' ').slice(0, 19);
}

function panelLog(msg) {
  console.log(`[panel ${stamp()}] ${msg}`);
}

function readState() {
  try {
    if (!fs.existsSync(STATE_FILE)) return {};
    return JSON.parse(fs.readFileSync(STATE_FILE, 'utf8')) || {};
  } catch (e) {
    return {};
  }
}

let serverHost = '?';
try {
  const src = fs.readFileSync(BOT_ENTRY, 'utf8');
  const m = src.match(/host:\s*['"]([^'"]+)['"]/);
  if (m) serverHost = m[1];
} catch (e) {}

function readLogTail(maxLines = 90) {
  try {
    if (!fs.existsSync(LOG_FILE)) return [];
    const size = fs.statSync(LOG_FILE).size;
    const start = Math.max(0, size - 160 * 1024);
    const fd = fs.openSync(LOG_FILE, 'r');
    const buf = Buffer.alloc(size - start);
    fs.readSync(fd, buf, 0, buf.length, start);
    fs.closeSync(fd);
    const lines = buf.toString('utf8').split('\n');
    if (start > 0) lines.shift();
    return lines.filter((l) => l.trim()).slice(-maxLines);
  } catch (e) {
    return [`[panel] log read error: ${e.message}`];
  }
}

function probeLock() {
  return new Promise((resolve) => {
    const sock = net.connect({ host: '127.0.0.1', port: LOCK_PORT });
    let done = false;
    const finish = (v) => {
      if (done) return;
      done = true;
      try { sock.destroy(); } catch (e) {}
      resolve(v);
    };
    sock.setTimeout(900, () => finish(false));
    sock.once('connect', () => finish(true));
    sock.once('error', () => finish(false));
  });
}

let probeCache = { at: 0, value: false };
async function lockBusy() {
  if (Date.now() - probeCache.at < 1200) return probeCache.value;
  const value = await probeLock();
  probeCache = { at: Date.now(), value };
  return value;
}

function spawnBot() {
  startedAt = Date.now();
  const c = spawn(process.execPath, [BOT_ENTRY], {
    cwd: ROOT,
    stdio: ['ignore', 'pipe', 'pipe'],
  });
  child = c;
  panelLog(`afk.js started (pid ${c.pid})`);
  c.stdout.on('data', (d) => process.stdout.write(d));
  c.stderr.on('data', (d) => process.stderr.write(d));
  c.on('exit', (code, signal) => {
    child = null;
    lastExit = { code, signal, at: Date.now() };
    panelLog(`afk.js exited code=${code} signal=${signal}`);
    if (wantRunning) {
      restarts++;
      panelLog(`restarting afk.js in 10s (restart #${restarts})`);
      setTimeout(() => { if (wantRunning && !child) spawnBot(); }, 10000);
    }
  });
}

async function startBot() {
  if (child) return { ok: true, msg: 'Bot pehle se chal raha hai.' };
  if (await lockBusy()) {
    return { ok: false, msg: 'Bot pehle se on hai (PC startup/loop wale process se). Panel usse band nahi kar sakta — pehle wo band karo.' };
  }
  wantRunning = true;
  spawnBot();
  return { ok: true, msg: 'Bot start kar diya.' };
}

function stopBot() {
  wantRunning = false;
  if (!child) {
    return { ok: false, msg: 'Ye bot panel ne start nahi kiya, isliye panel se band nahi ho sakta.' };
  }
  try {
    child.kill();
    panelLog('afk.js stopped by panel');
    return { ok: true, msg: 'Bot band kar diya.' };
  } catch (e) {
    return { ok: false, msg: `Stop fail: ${e.message}` };
  }
}

async function restartBot() {
  if (!child) {
    if (await lockBusy()) {
      return { ok: false, msg: 'Bot PC ke doosre process se chal raha hai. Pehle wo band karo, phir panel se start.' };
    }
    wantRunning = true;
    spawnBot();
    return { ok: true, msg: 'Bot restart kar diya.' };
  }
  wantRunning = true;
  try {
    child.kill();
  } catch (e) {}
  setTimeout(() => { if (wantRunning && !child) spawnBot(); }, 2500);
  return { ok: true, msg: 'Bot restart ho raha hai...' };
}

function queueCommand(text) {
  const clean = String(text || '').replace(/[\r\n]+/g, ' ').trim().slice(0, 200);
  if (!clean) return { ok: false, msg: 'Command khali hai.' };
  try {
    fs.writeFileSync(CMD_FILE, clean + '\n', 'utf8');
    panelLog(`command queued: ${clean}`);
    return { ok: true, msg: `Command bheja: ${clean}` };
  } catch (e) {
    return { ok: false, msg: `Command write fail: ${e.message}` };
  }
}

function readBiomes() {
  try {
    const p = path.join(ROOT, 'biomes.json');
    if (!fs.existsSync(p)) return {};
    const data = JSON.parse(fs.readFileSync(p, 'utf8'));
    return data && typeof data === 'object' ? data : {};
  } catch (e) {
    return {};
  }
}

async function statusPayload() {
  const busy = await lockBusy();
  const state = readState();
  return {
    online: busy || !!child,
    mode: child ? 'managed' : busy ? 'external' : 'stopped',
    bot: state.username || 'AyaanXBot1',
    server: serverHost,
    rotationDueAt: state.rotationDueAt || 0,
    grind: state.grind || null,
    restarts,
    uptimeMs: child ? Date.now() - startedAt : 0,
    lastExit,
    logs: readLogTail(90),
    biomes: readBiomes(),
    now: Date.now(),
  };
}

function authorized(req, url) {
  const pw = process.env.PANEL_PASSWORD;
  if (!pw) return true;
  const given = req.headers['x-panel-key'] || url.searchParams.get('key');
  return given === pw;
}

function sendJson(res, code, data) {
  const body = JSON.stringify(data);
  res.writeHead(code, {
    'content-type': 'application/json; charset=utf-8',
    'cache-control': 'no-store',
  });
  res.end(body);
}

function readBody(req, limit = 4096) {
  return new Promise((resolve) => {
    let data = '';
    req.on('data', (c) => {
      data += c;
      if (data.length > limit) {
        data = data.slice(0, limit);
        req.destroy();
      }
    });
    req.on('end', () => resolve(data));
    req.on('error', () => resolve(data));
  });
}

const PAGE = `<!DOCTYPE html>
<html lang="hi">
<head>
<meta charset="utf-8" />
<meta name="viewport" content="width=device-width, initial-scale=1" />
<title>AyaanXBot Panel</title>
<style>
  :root { --bg:#0a0f0c; --card:#111a14; --line:#1f3327; --txt:#d7f5e2; --dim:#7da48c; --green:#38f28b; --red:#ff5f6d; --amber:#ffc857; }
  * { box-sizing: border-box; }
  body { margin:0; background:radial-gradient(1200px 600px at 20% -10%, #12291c 0%, var(--bg) 60%); color:var(--txt); font-family:"Segoe UI",system-ui,sans-serif; min-height:100vh; }
  .wrap { max-width:1060px; margin:0 auto; padding:28px 20px 60px; }
  header { display:flex; align-items:center; justify-content:space-between; gap:16px; flex-wrap:wrap; margin-bottom:22px; }
  h1 { font-size:22px; margin:0; letter-spacing:.4px; }
  h1 span { color:var(--green); }
  .pill { display:inline-flex; align-items:center; gap:8px; padding:8px 14px; border-radius:999px; font-weight:700; font-size:14px; border:1px solid var(--line); background:#0d1712; }
  .dot { width:9px; height:9px; border-radius:50%; background:var(--dim); box-shadow:0 0 10px currentColor; }
  .on .dot { background:var(--green); color:var(--green); animation:pulse 1.6s infinite; }
  .off .dot { background:var(--red); color:var(--red); }
  @keyframes pulse { 50% { opacity:.35; } }
  .grid { display:grid; grid-template-columns:repeat(auto-fit,minmax(180px,1fr)); gap:12px; margin-bottom:18px; }
  .card { background:var(--card); border:1px solid var(--line); border-radius:14px; padding:14px 16px; }
  .k { font-size:11px; text-transform:uppercase; letter-spacing:1.2px; color:var(--dim); margin-bottom:6px; }
  .v { font-size:16px; font-weight:600; word-break:break-word; }
  .row { display:flex; gap:10px; flex-wrap:wrap; margin-bottom:18px; }
  button { cursor:pointer; border:1px solid var(--line); background:#13251a; color:var(--txt); padding:10px 18px; border-radius:10px; font-weight:600; font-size:14px; transition:.15s; }
  button:hover { border-color:var(--green); color:#fff; transform:translateY(-1px); }
  button.danger:hover { border-color:var(--red); }
  .logs { background:#070c09; border:1px solid var(--line); border-radius:14px; padding:14px; height:340px; overflow:auto; font-family:"Cascadia Mono",Consolas,monospace; font-size:12.5px; line-height:1.55; white-space:pre-wrap; }
  .logs .err { color:var(--red); }
  .logs .ok { color:var(--green); }
  form { display:flex; gap:10px; margin:14px 0 18px; }
  input { flex:1; background:#0d1712; border:1px solid var(--line); border-radius:10px; color:var(--txt); padding:11px 14px; font-size:14px; font-family:inherit; }
  input:focus { outline:none; border-color:var(--green); }
  .toast { position:fixed; left:50%; bottom:26px; transform:translateX(-50%); background:#13251a; border:1px solid var(--green); color:var(--txt); padding:10px 18px; border-radius:10px; opacity:0; transition:.25s; font-size:14px; pointer-events:none; }
  .toast.show { opacity:1; }
  .note { color:var(--dim); font-size:12.5px; line-height:1.6; margin-top:14px; }
  .login { max-width:360px; margin:80px auto; }
</style>
</head>
<body>
<div class="wrap">
  <header>
    <h1>Ayaan<span>X</span>Bot Panel</h1>
    <div id="pill" class="pill off"><span class="dot"></span><span id="pillText">checking...</span></div>
  </header>

  <div id="app">
    <div class="grid">
      <div class="card"><div class="k">Bot name</div><div class="v" id="botName">—</div></div>
      <div class="card"><div class="k">Server</div><div class="v" id="server">—</div></div>
      <div class="card"><div class="k">Uptime</div><div class="v" id="uptime">—</div></div>
      <div class="card"><div class="k">Restarts</div><div class="v" id="restarts">0</div></div>
      <div class="card"><div class="k">Rotation (naam badlega)</div><div class="v" id="rotation">—</div></div>
      <div class="card"><div class="k">Grind</div><div class="v" id="grind">off</div></div>
    </div>

    <div class="row">
      <button id="btnStart">Start</button>
      <button id="btnRestart">Restart</button>
      <button id="btnStop" class="danger">Stop</button>
    </div>

    <form id="cmdForm">
      <input id="cmdInput" placeholder="Command likho: explore 10 / biomes / mine 3x3 / tree tor" maxlength="200" />
      <button type="submit">Bhejo</button>
    </form>

    <div class="card" style="margin-bottom:18px">
      <div class="k">Biomes (yaad kiye hue coords)</div>
      <div id="biomes" style="font-size:13px;line-height:1.8">—</div>
    </div>

    <div class="logs" id="logs">loading...</div>
    <p class="note">Panel bot ko apne hi process me chalata hai — bot band ho to 10s me apne aap restart. PC band hone par ye panel bhi band ho jayega, 24x7 ke liye is folder ko kisi always-on host (VPS ya Node hosting) par chalana padega.</p>
  </div>

  <div id="login" class="login card" style="display:none">
    <div class="k">Password</div>
    <form id="loginForm">
      <input type="password" id="pwInput" placeholder="Panel password" />
      <button type="submit">Login</button>
    </form>
  </div>
</div>
<div class="toast" id="toast"></div>

<script>
  let key = localStorage.getItem('panelKey') || '';
  const $ = (id) => document.getElementById(id);

  function toast(msg) {
    const t = $('toast');
    t.textContent = msg;
    t.classList.add('show');
    clearTimeout(t._t);
    t._t = setTimeout(() => t.classList.remove('show'), 2600);
  }

  function fmtTime(ms) {
    if (!ms || ms < 0) return '—';
    const s = Math.floor(ms / 1000);
    const d = Math.floor(s / 86400), h = Math.floor((s % 86400) / 3600), m = Math.floor((s % 3600) / 60);
    if (d) return d + 'd ' + h + 'h';
    if (h) return h + 'h ' + m + 'm';
    if (m) return m + 'm ' + (s % 60) + 's';
    return s + 's';
  }

  async function api(path, opts) {
    const res = await fetch(path, Object.assign({}, opts, {
      headers: Object.assign({ 'x-panel-key': key }, (opts && opts.headers) || {}),
    }));
    if (res.status === 401) {
      $('login').style.display = 'block';
      $('app').style.display = 'none';
      throw new Error('unauthorized');
    }
    return res.json();
  }

  async function refresh() {
    try {
      const s = await api('/api/status');
      $('login').style.display = 'none';
      $('app').style.display = 'block';
      $('pill').className = 'pill ' + (s.online ? 'on' : 'off');
      $('pillText').textContent = s.online ? (s.mode === 'external' ? 'Online (PC loop)' : 'Online') : 'Offline';
      $('botName').textContent = s.bot;
      $('server').textContent = s.server;
      $('uptime').textContent = s.uptimeMs ? fmtTime(s.uptimeMs) : '—';
      $('restarts').textContent = s.restarts;
      $('rotation').textContent = s.rotationDueAt ? fmtTime(s.rotationDueAt - s.now) + ' baad' : '—';
      $('grind').textContent = s.grind ? (s.grind.mode + ' @ ' + s.grind.x + ',' + s.grind.y + ',' + s.grind.z) : 'off';
      const bm = s.biomes || {};
      const bn = Object.keys(bm);
      $('biomes').textContent = bn.length
        ? bn.map((n) => n + ' @ ' + bm[n].x + ',' + bm[n].y + ',' + bm[n].z + ' (' + (bm[n].dimension || '?') + ')').join('  ·  ')
        : 'Abhi koi biome yaad nahi — command box me "explore 10" bhejo.';
      const box = $('logs');
      const atBottom = box.scrollTop + box.clientHeight >= box.scrollHeight - 30;
      box.innerHTML = s.logs.map((l) => {
        const cls = /error|fail|exited|kick|death/i.test(l) ? 'err' : /spawned|logged in|ready|chopped|dropped|crafted/i.test(l) ? 'ok' : '';
        const esc = l.replace(/&/g, '&amp;').replace(/</g, '&lt;');
        return '<div class="' + cls + '">' + esc + '</div>';
      }).join('');
      if (atBottom) box.scrollTop = box.scrollHeight;
    } catch (e) {}
  }

  async function action(name) {
    try {
      const r = await api('/api/' + name, { method: 'POST' });
      toast(r.msg || 'done');
      refresh();
    } catch (e) {}
  }

  $('btnStart').onclick = () => action('start');
  $('btnRestart').onclick = () => action('restart');
  $('btnStop').onclick = () => action('stop');

  $('cmdForm').onsubmit = async (e) => {
    e.preventDefault();
    const text = $('cmdInput').value.trim();
    if (!text) return;
    try {
      const r = await api('/api/command', {
        method: 'POST',
        headers: { 'content-type': 'application/json' },
        body: JSON.stringify({ text }),
      });
      toast(r.msg || 'sent');
      $('cmdInput').value = '';
      setTimeout(refresh, 1500);
    } catch (e) {}
  };

  $('loginForm').onsubmit = (e) => {
    e.preventDefault();
    key = $('pwInput').value.trim();
    localStorage.setItem('panelKey', key);
    refresh();
  };

  refresh();
  setInterval(refresh, 3000);
</script>
</body>
</html>`;

const server = http.createServer(async (req, res) => {
  const url = new URL(req.url, `http://${req.headers.host || 'localhost'}`);

  // Public health check (Render/UptimeRobot ke liye; panel password bypass nahi hota).
  if (url.pathname === '/healthz') {
    res.writeHead(200, { 'content-type': 'text/plain; charset=utf-8', 'cache-control': 'no-store' });
    res.end(`ok bot=${child ? 'running' : 'stopped'}`);
    return;
  }

  if (!authorized(req, url)) {
    if (url.pathname === '/' || url.pathname === '/index.html') {
      res.writeHead(401, { 'content-type': 'text/html; charset=utf-8' });
      res.end(PAGE.replace('<div id="app">', '<div id="app" style="display:none">')
        .replace('<div id="login" class="login card" style="display:none">', '<div id="login" class="login card">'));
      return;
    }
    sendJson(res, 401, { ok: false, msg: 'unauthorized' });
    return;
  }

  if (url.pathname === '/' || url.pathname === '/index.html') {
    res.writeHead(200, { 'content-type': 'text/html; charset=utf-8', 'cache-control': 'no-store' });
    res.end(PAGE);
    return;
  }

  if (url.pathname === '/api/status') {
    sendJson(res, 200, await statusPayload());
    return;
  }

  if (url.pathname === '/api/start' && req.method === 'POST') {
    sendJson(res, 200, await startBot());
    return;
  }

  if (url.pathname === '/api/stop' && req.method === 'POST') {
    sendJson(res, 200, stopBot());
    return;
  }

  if (url.pathname === '/api/restart' && req.method === 'POST') {
    sendJson(res, 200, await restartBot());
    return;
  }

  if (url.pathname === '/api/command' && req.method === 'POST') {
    const raw = await readBody(req);
    let text = '';
    try { text = JSON.parse(raw || '{}').text || ''; } catch (e) { text = ''; }
    sendJson(res, 200, queueCommand(text));
    return;
  }

  sendJson(res, 404, { ok: false, msg: 'not found' });
});

server.listen(PORT, HOST, async () => {
  panelLog(`panel on http://${HOST}:${PORT}`);
  // Bot on rakhna hi panel ka kaam hai: agar koi instance nahi chal raha to khud start karo.
  setTimeout(async () => {
    if (!(await lockBusy())) {
      panelLog('no bot running, starting afk.js');
      spawnBot();
    } else {
      panelLog('bot already running elsewhere, panel will only monitor');
    }
  }, 1500);
});

// Watchdog: bot gir jaye to panel khud utha de (24x7 on rakhne ka asli kaam).
setInterval(async () => {
  if (child || !wantRunning) return;
  if (await lockBusy()) return;
  panelLog('bot missing, auto-starting afk.js');
  spawnBot();
}, 15000);

process.on('SIGINT', () => {
  wantRunning = false;
  try { if (child) child.kill(); } catch (e) {}
  process.exit(0);
});
process.on('SIGTERM', () => {
  wantRunning = false;
  try { if (child) child.kill(); } catch (e) {}
  process.exit(0);
});
