# AyaanXBot — 24/7 Aternos AFK Bot

Minecraft AFK bot (mineflayer) jo Aternos server ko online rakhta hai, chat ka jawab deta hai,
grind/wood/mine tasks karta hai aur har 3 ghante naam rotate karta hai.

## Hosting — GitHub Actions (bina card, abhi active)

Public repo hone ki wajah se Actions minutes free/unlimited hain. Workflow
`.github/workflows/bot.yml` har 6 ghante queue hota hai aur 4 sequential jobs me
~22h40m coverage deta hai. Har job 340 minute pe clean exit karti hai, phir next job
turant connect karti hai (gap ~1 minute).

Setup:

1. Repo Settings > Secrets and variables > Actions > New repository secret:
   - Name: `GEMINI_API_KEY`, Value: Gemini API key
2. Actions tab > `afk-bot` > **Run workflow**:
   - `max_minutes`: `3` (test ke liye)
   - `bot_names`: `AyaanXCloudTest` (test ke liye)
3. Logs me `spawned at` aaye to cloud connection OK hai.
4. Real run ke liye khali inputs ke saath dobara Run workflow karo (ya cron apne aap chalayega).

Bot band karna ho to: Actions tab > afk-bot > **Cancel workflow**, aur workflow disable kar do.

> Note: GitHub Actions ko 24/7 game bot ke liye use karna GitHub ke intended CI/CD use se
> hat sakta hai. Long-term ke liye Oracle Always Free VM ya sasta VPS better hai.

## Render par deploy (card verification lag sakta hai)

Render ne is account par free deploy ke waqt bhi "Add Card" maanga hai. Agar card add karna
ho to:

1. Render account verify karo (email link).
2. New > Web Service > Public Git repository:
   `https://github.com/aagamer121314-svg/aternos-afk-bot`
3. Runtime Node, Build `npm install`, Start `npm start`, Health Check `/healthz`.
4. Env vars: `MC_HOST=LoLSmpReunited.aternos.me`, `MC_PORT=24464`, `MC_AUTH=offline`,
   `MC_VERSION=1.21.11`, `BOT_NAMES=AyaanXBot1,AyaanXBot2,AyaanXBot3,AyaanXBot4`,
   `GEMINI_API_KEY=...`, `PANEL_PASSWORD=...`, `HOST=0.0.0.0`.
5. Deploy ke baad `https://<service>.onrender.com/healthz` par `ok bot=running`.

## Local run

```bash
npm install
npm start
```

Panel: `http://127.0.0.1:8090` (agar `PANEL_PASSWORD` set hai to wahi password).

## Files

- `afk.js` — main bot (chat AI, tasks, pathfinder, rotation, grind)
- `web.js` — supervisor + small web panel (`/healthz` public)
- `.github/workflows/bot.yml` — GitHub Actions 24/7 runner
- `state.json` — runtime rotation/grind state (auto-generated, Actions commit karta hai)
- `biomes.json` — discovered biomes (auto-generated)
