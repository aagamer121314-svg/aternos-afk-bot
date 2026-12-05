# AyaanXBot — 24/7 Aternos AFK Bot

Minecraft AFK bot (mineflayer) jo Aternos server ko online rakhta hai, chat ka jawab deta hai,
grind/wood/mine tasks karta hai aur har 3 ghante naam rotate karta hai.

## Render par deploy (free)

1. Render account verify karo (email link).
2. New > Web Service > Public Git repository:
   `https://github.com/aagamer121314-svg/aternos-afk-bot`
3. Settings:
   - Runtime: Node
   - Build Command: `npm install`
   - Start Command: `npm start`
   - Health Check Path: `/healthz`
   - Instance Type: Free
4. Environment variables:
   | Key | Value |
   | --- | --- |
   | `HOST` | `0.0.0.0` |
   | `MC_HOST` | `LoLSmpReunited.aternos.me` |
   | `MC_PORT` | `24464` |
   | `MC_AUTH` | `offline` |
   | `MC_VERSION` | `1.21.11` |
   | `GEMINI_API_KEY` | (Gemini key) |
   | `PANEL_PASSWORD` | (koi strong password) |
5. Deploy. `https://<service>.onrender.com/healthz` par `ok bot=running` aana chahiye.

## Keep-alive (free service sleep na ho)

GitHub repo me `.github/workflows/keepalive.yml` hai. Usme `RENDER_URL` ko apne service URL se
update karo. Workflow har 5 minute me `/healthz` ping karega, isliye Render free instance sleep nahi hoga.

## Local run

```bash
npm install
npm start
```

Panel: `http://127.0.0.1:8090` (agar `PANEL_PASSWORD` set hai to wahi password).

## Files

- `afk.js` — main bot (chat AI, tasks, pathfinder, rotation, grind)
- `web.js` — supervisor + small web panel (`/healthz` public)
- `state.json` — runtime rotation/grind state (auto-generated)
- `biomes.json` — discovered biomes (auto-generated)
