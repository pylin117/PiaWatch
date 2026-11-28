# -*- coding: utf-8 -*-
"""
PIA 報報 — 監控 チケットぴあ 活動頁，任一場次釋出票券時透過 LINE 通知。

只用 Python 標準函式庫，不需要 pip install。

用法:
  python pia_watch.py              # 開始監控 (讀 config.json)
  python pia_watch.py --once       # 只檢查一次並印出結果
  python pia_watch.py --dump       # 把抓到的頁面存成 dump_*.html / .txt 方便除錯
  python pia_watch.py --test-line  # 傳一則測試訊息到 LINE
"""
import argparse
import html
import http.cookiejar
import json
import random
import re
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from datetime import datetime, timedelta, timezone
from html.parser import HTMLParser
from pathlib import Path

BASE_DIR = Path(__file__).resolve().parent
CONFIG_PATH = BASE_DIR / "config.json"
STATE_PATH = BASE_DIR / "state.json"

UA = ("Mozilla/5.0 (iPhone; CPU iPhone OS 17_5 like Mac OS X) AppleWebKit/605.1.15 "
      "(KHTML, like Gecko) Version/17.5 Mobile/15E148 Safari/604.1")

# 狀態關鍵字 (pia 頁面上常見的字樣)
SOLD_OUT_WORDS = ["予定枚数終了", "完売", "売切", "売り切れ", "受付終了", "販売終了",
                  "発売終了", "取扱なし", "取扱いなし", "受付期間外", "×"]
AVAILABLE_WORDS = ["発売中", "残りわずか", "残り僅か", "空席あり", "購入する", "申し込む",
                   "申込む", "購入手続き", "枚数選択", "席種選択", "○", "◯", "△"]
BUSY_WORDS = ["アクセスが集中", "つながりにくい", "しばらく時間をおいて"]

# 場次日期: 2026/12/19(土)、12/19(土)、2026年12月19日(土)
DATE_RE = re.compile(
    r"(?:(?:20\d{2})\s*[/年.]\s*)?\d{1,2}\s*[/月]\s*\d{1,2}\s*日?\s*[\(（][月火水木金土日祝・休]+[\)）]")
TIME_RE = re.compile(r"\d{1,2}:\d{2}")


def log(msg):
    print(f"[{datetime.now():%Y-%m-%d %H:%M:%S}] {msg}", flush=True)


# ---------------------------------------------------------------- HTML → text
class _TextExtractor(HTMLParser):
    BLOCK = {"p", "div", "li", "tr", "td", "th", "br", "h1", "h2", "h3", "h4", "h5",
             "section", "article", "dt", "dd", "table", "ul", "ol", "form", "button", "a"}

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.parts, self._skip = [], 0
        self.forms = []  # [{action, method, inputs:{}}]

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if tag in ("script", "style", "noscript"):
            self._skip += 1
        if tag in self.BLOCK:
            self.parts.append("\n")
        if tag == "img" and a.get("alt"):
            self.parts.append(f" {a['alt']} ")
        if tag == "form":
            self.forms.append({"action": a.get("action", ""), "method": (a.get("method") or "get").lower(),
                               "inputs": {}})
        if tag == "input" and self.forms and a.get("name"):
            self.forms[-1]["inputs"][a["name"]] = a.get("value", "")

    def handle_endtag(self, tag):
        if tag in ("script", "style", "noscript") and self._skip:
            self._skip -= 1
        if tag in self.BLOCK:
            self.parts.append("\n")

    def handle_data(self, data):
        if not self._skip:
            self.parts.append(data)

    def text(self):
        t = "".join(self.parts)
        lines = [re.sub(r"[ \t　]+", " ", ln).strip() for ln in t.splitlines()]
        return "\n".join(ln for ln in lines if ln)


def parse_html(raw):
    p = _TextExtractor()
    p.feed(raw)
    return p.text(), p.forms


# ---------------------------------------------------------------- fetching
class PiaClient:
    def __init__(self, timeout=20):
        self.jar = http.cookiejar.CookieJar()
        self.opener = urllib.request.build_opener(urllib.request.HTTPCookieProcessor(self.jar))
        self.timeout = timeout
        self.entered = {}   # url -> (post_url, data, referer)：已成功進入過的資訊頁
        self.requests = 0   # 送出的請求數 (統計用)

    def _req(self, url, data=None, referer=None):
        self.requests += 1
        headers = {"User-Agent": UA, "Accept-Language": "ja,en;q=0.8",
                   "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8"}
        if referer:
            headers["Referer"] = referer
        body = urllib.parse.urlencode(data).encode() if data is not None else None
        req = urllib.request.Request(url, data=body, headers=headers)
        try:
            with self.opener.open(req, timeout=self.timeout) as r:
                raw = r.read()
                status, final = r.status, r.geturl()
                charset = r.headers.get_content_charset()
        except urllib.error.HTTPError as e:
            raw, status, final, charset = e.read(), e.code, url, e.headers.get_content_charset()
        for enc in filter(None, [charset, "utf-8", "shift_jis", "cp932"]):
            try:
                return status, final, raw.decode(enc)
            except (UnicodeDecodeError, LookupError):
                continue
        return status, final, raw.decode("utf-8", "replace")

    def fetch_event(self, url):
        """取得活動的票券資訊頁。pia 會先把 GET 導向說明頁(LP)，再用 POST 進入資訊頁。
        成功進入過一次後，沿用同一個 session 直接讀資訊頁 (1 次請求，像在瀏覽器按重新整理)。"""
        ev = _event_cd(url)
        if url in self.entered:
            post_url, data, ref = self.entered[url]
            status, final, raw = self._req(post_url, data=data, referer=ref)
            if not (status == 200 and _is_lp_redirect(raw)):
                return status, final, raw  # 成功、塞車或錯誤都直接回傳，不重走流程
            del self.entered[url]          # session 過期，重新走一次完整流程
        status, final, raw = self._req(url)
        for _ in range(3):
            if status != 200:
                break
            _, forms = parse_html(raw)
            # 1) 用 JavaScript 自動送出、導向說明頁(LP)的表單
            to_lp = next((f for f in forms if "/lp/" in html.unescape(f["action"])), None)
            if to_lp and "/lp/" not in final:
                lp_url = urllib.parse.urljoin(final, html.unescape(to_lp["action"]))
                status, final, raw = self._req(lp_url, data=to_lp["inputs"], referer=final)
                continue
            # 2) 在說明頁上，送出對應 eventCd 的「お申し込み画面へ」表單
            if "/lp/" in final:
                form = next((f for f in forms if ev and ev in html.unescape(f["action"])), None)
                data = dict(form["inputs"]) if form else {}
                data.update({"firstModalFlg": "true", "simpleAuthFlg": "true", "lpViewFlg": "true"})
                post_url = urllib.parse.urljoin(final, html.unescape(form["action"])) if form else url
                lp = final
                status, final, raw = self._req(post_url, data=data, referer=lp)
                if status == 200 and "performance-list-panel" in raw:
                    self.entered[url] = (post_url, data, lp)
                continue
            break
        return status, final, raw


def _is_lp_redirect(raw):
    """是否為「自動導向說明頁」的頁面 (代表 session 已失效)"""
    return "performance-list-panel" not in raw and bool(re.search(r'<form[^>]+action="[^"]*/lp/', raw))


def _event_cd(url):
    m = re.search(r"eventCd=(\d+)", url)
    return m.group(1) if m else None


# ---------------------------------------------------------------- analysis
def classify(chunk):
    """回傳 'available' / 'soldout' / 'unknown'。可購買的字樣優先判斷。"""
    # 先去掉「予定枚数終了まで」這種販売期間說明，避免誤判
    c = re.sub(r"予定枚数終了まで", "", chunk)
    has_sold = any(w in c for w in SOLD_OUT_WORDS)
    has_avail = any(w in c for w in AVAILABLE_WORDS)
    if has_avail and not has_sold:
        return "available"
    if has_sold and not has_avail:
        return "soldout"
    if has_avail and has_sold:
        # 同一區塊有多個席種: 只要有一個席種可買就算有票
        for ln in c.splitlines():
            if any(w in ln for w in AVAILABLE_WORDS) and not any(w in ln for w in SOLD_OUT_WORDS):
                return "available"
        return "soldout"
    return "unknown"


def analyze(text):
    """把頁面文字切成場次區塊，回傳 [{key, label, status, detail}]"""
    lines = text.splitlines()
    idx = [i for i, ln in enumerate(lines) if DATE_RE.search(ln)]
    perfs = []
    for n, i in enumerate(idx):
        end = idx[n + 1] if n + 1 < len(idx) else min(len(lines), i + 25)
        chunk = "\n".join(lines[i:end])
        date = DATE_RE.search(lines[i]).group(0)
        tm = TIME_RE.search(chunk)
        label = re.sub(r"\s+", "", date) + (f" {tm.group(0)}" if tm else "")
        status = classify(chunk)
        if status == "unknown":
            continue  # 可能只是說明文字裡的日期
        detail = " / ".join(ln for ln in lines[i:end][:6])[:200]
        key = label
        k = 2
        while any(p["key"] == key for p in perfs):
            key = f"{label} #{k}"
            k += 1
        perfs.append({"key": key, "label": label, "status": status, "detail": detail})
    return perfs


SEAT_OK = ("空席あり", "残りわずか")
SEAT_NG = ("空席なし", "取扱なし", "取り扱いなし", "販売停止")


def _clean(s):
    return re.sub(r"\s+", " ", html.unescape(re.sub(r"<[^>]+>", " ", s))).strip()


def analyze_html(raw, exclude=()):
    """依 pia 實際頁面結構解析: 每場 <section class="performance-list-panel">，
    裡面每個席種按鈕 class='btn-seat-status' 帶有 alt='空席あり/残りわずか/空席なし/取扱なし'"""
    sections = re.split(r'<section class="performance-list-panel"', raw)[1:]
    perfs = []
    for sec in sections:
        sec = sec.split("</section>")[0]
        day = re.search(r'title-date-day">(.*?)</span>', sec, re.S)
        tm = re.search(r'title-date-time">.*?(\d{1,2}:\d{2})', sec, re.S)
        place = re.search(r'id="space_\d+">(.*?)</span>', sec, re.S)
        rel = re.search(r'class="label-release[^"]*">(.*?)<', sec, re.S)
        label = (_clean(day.group(1)) if day else "?") + (f" {tm.group(1)}" if tm else "")
        rel_txt = _clean(rel.group(1)) if rel else ""

        seats = []
        for blk in re.split(r"class=['\"]btn-seat-status['\"]", sec)[1:]:
            alt = re.search(r"btn-seat-status-label-img['\"][^>]*alt=['\"]([^'\"]+)", blk) or \
                re.search(r"alt=['\"]([^'\"]+)['\"]", blk)
            title = re.search(r"btn-seat-status-label-title['\"]>(.*?)</span>", blk, re.S)
            price = re.search(r"txt-price[^>]*>(.*?)</span>", blk, re.S)
            name = _clean(title.group(1)) if title else "?"
            if any(x and x in name for x in exclude):
                continue
            st = alt.group(1) if alt else ""
            disabled = bool(re.search(r"<input[^>]*type=['\"]radio['\"][^>]*\bdisabled", blk))
            ok = st in SEAT_OK or (st not in SEAT_NG and st and not disabled)
            seats.append({"name": name, "status": st, "ok": ok,
                          "price": _clean(price.group(1)) if price else ""})

        if seats:
            status = "available" if any(s["ok"] for s in seats) else "soldout"
        else:
            status = classify(rel_txt) if rel_txt else "unknown"
        good = [f"{s['status']} {s['name']} ￥{s['price']}" for s in seats if s["ok"]]
        detail = (_clean(place.group(1)) + "\n   " if place else "") + \
            ("\n   ".join(good) if good else rel_txt)
        key, k = label, 2
        while any(p["key"] == key for p in perfs):
            key, k = f"{label} #{k}", k + 1
        perfs.append({"key": key, "label": label, "status": status, "detail": detail})
    return perfs


def check_event(client, ev, dump=False, exclude=()):
    url = ev["url"]
    status, final, raw = client.fetch_event(url)
    text, _ = parse_html(raw)
    if dump:
        tag = _event_cd(url) or "page"
        (BASE_DIR / f"dump_{tag}.html").write_text(raw, encoding="utf-8")
        (BASE_DIR / f"dump_{tag}.txt").write_text(text, encoding="utf-8")
        log(f"已存檔 dump_{tag}.html / dump_{tag}.txt (HTTP {status}, {final})")
    if status == 403:
        return {"ok": False, "reason": "被 pia 拒絕 (HTTP 403)，這個 IP 可能被擋了"}
    if "sorry.pia.jp" in final:
        return {"ok": False, "reason": "pia 分流中 (被隨機導到 sorry.pia.jp 等待頁)，稍後重試"}
    if status == 429 or ("performance-list-panel" not in raw and any(w in text for w in BUSY_WORDS)):
        return {"ok": False, "reason": f"pia 塞車中 (HTTP {status})"}
    if status != 200:
        return {"ok": False, "reason": f"HTTP {status}"}
    t = re.search(r"<title>(.*?)</title>", raw, re.S)
    page_title = _clean(t.group(1)).split("|")[0].strip() if t else ""
    title = ev.get("name") or page_title or url
    if "performance-list-panel" in raw:
        perfs = analyze_html(raw, exclude)
    else:  # 頁面改版時的備用判斷
        perfs = analyze(text)
    return {"ok": True, "title": title, "perfs": perfs, "final": final,
            "sale_end": parse_sale_end(text)}


JST = timezone(timedelta(hours=9))


def parse_sale_end(text):
    """從「受付期間：2026/11/28(土) 昼12:00 ～ 2026/12/17(木) 20:00」取出結束時間 (日本時間)"""
    i = text.find("受付期間")
    if i < 0:
        return None
    seg = text[i:i + 200]
    found = re.findall(r"(20\d{2})/(\d{1,2})/(\d{1,2})\s*[\(（][^)）]*[\)）]\s*[^\d\n]{0,2}\s*(\d{1,2}):(\d{2})", seg)
    if len(found) < 2:
        return None
    y, mo, d, h, mi = map(int, found[1])
    try:
        return datetime(y, mo, d, h, mi, tzinfo=JST).isoformat()
    except ValueError:
        return None


# ---------------------------------------------------------------- LINE
def line_send(cfg, message):
    token = cfg.get("line_channel_access_token", "").strip()
    if not token or token.startswith("在這裡"):
        log("⚠ 尚未設定 LINE token，只在畫面上顯示:\n" + message)
        return False
    user_ids = cfg.get("line_user_ids") or []
    if isinstance(user_ids, str):
        user_ids = [user_ids]
    user_ids = [u for u in user_ids if u and u.startswith("U")]
    msgs = [{"type": "text", "text": message[:4900]}]
    if user_ids:
        endpoint, body = "https://api.line.me/v2/bot/message/multicast", {"to": user_ids, "messages": msgs}
    else:  # 沒填 user id 就廣播給所有加好友的人
        endpoint, body = "https://api.line.me/v2/bot/message/broadcast", {"messages": msgs}
    req = urllib.request.Request(endpoint, data=json.dumps(body).encode(), method="POST", headers={
        "Content-Type": "application/json", "Authorization": f"Bearer {token}"})
    try:
        with urllib.request.urlopen(req, timeout=15) as r:
            log(f"LINE 已送出 (HTTP {r.status})")
            return True
    except urllib.error.HTTPError as e:
        log(f"LINE 傳送失敗 HTTP {e.code}: {e.read().decode('utf-8', 'replace')}")
    except Exception as e:  # noqa
        log(f"LINE 傳送失敗: {e}")
    return False


# ---------------------------------------------------------------- main loop
def load_json(path, default):
    try:
        return json.loads(path.read_text(encoding="utf-8-sig"))
    except FileNotFoundError:
        return default


def load_config():
    """讀 config.json (沒有就用 config.example.json)，再用環境變數覆蓋。
    GitHub Actions 用:
      LINE_CHANNEL_ACCESS_TOKEN  LINE token (放 Secrets)
      LINE_USER_IDS              逗號分隔的 user id，可留空 (=廣播)
      PIA_EVENT_URLS             要監控的網址，一行一個或逗號分隔
      INTERVAL_SECONDS / REMIND_EVERY_MINUTES
    """
    cfg = load_json(CONFIG_PATH, None) or load_json(BASE_DIR / "config.example.json", None)
    if cfg is None:
        sys.exit("找不到 config.json，請先複製 config.example.json 成 config.json 並填寫")
    env = __import__("os").environ
    if env.get("LINE_CHANNEL_ACCESS_TOKEN"):
        cfg["line_channel_access_token"] = env["LINE_CHANNEL_ACCESS_TOKEN"]
    if "LINE_USER_IDS" in env:
        cfg["line_user_ids"] = [u.strip() for u in env["LINE_USER_IDS"].split(",") if u.strip()]
    if env.get("PIA_EVENT_URLS", "").strip():
        # 一行一個；可寫成「名稱 | 網址」
        events = []
        for line in env["PIA_EVENT_URLS"].splitlines():
            if "|" in line:
                name, url = line.rsplit("|", 1)
                if url.strip():
                    events.append({"name": name.strip(), "url": url.strip()})
            else:
                events += [{"url": u} for u in re.split(r"[\s,]+", line) if u.strip()]
        cfg["events"] = events
    for key in ("interval_seconds", "remind_every_minutes"):
        if env.get(key.upper(), "").strip():
            cfg[key] = int(env[key.upper()])
    return cfg


def run(cfg, once=False, dump=False, duration_min=0):
    events = cfg.get("events") or []
    if not events:
        sys.exit("config.json 裡沒有 events")
    deadline = time.time() + duration_min * 60 if duration_min else None
    interval = max(30, int(cfg.get("interval_seconds", 60)))
    remind = int(cfg.get("remind_every_minutes", 10)) * 60
    exclude = tuple(cfg.get("exclude_seat_keywords", ["車イス"]))
    state = load_json(STATE_PATH, {})
    client = PiaClient()
    backoff = 0

    while True:
        busy = False
        for ev in events:
            url = ev["url"]
            ev_state = state.setdefault(url, {})
            end = ev_state.get("_sale_end")
            if end and datetime.now(JST) >= datetime.fromisoformat(end):
                if not ev_state.get("_end_notified"):
                    name = ev.get("name") or ev_state.get("_title") or url
                    line_send(cfg, "\n".join([
                        "⏰ 販售期間已結束", name,
                        f"受付期間到 {end[:16].replace('T', ' ')} (日本時間) 為止",
                        "", "請記得停用自動檢查：",
                        "GitHub → Actions → PIA 報報 → 右上角 ⋯ → Disable workflow",
                        "(或從 PIA_EVENT_URLS 移除這個網址)"]))
                    ev_state["_end_notified"] = True
                    STATE_PATH.write_text(json.dumps(state, ensure_ascii=False, indent=2), encoding="utf-8")
                log(f"{ev.get('name') or url}: 販售期間已結束 ({end})，不再檢查")
                continue
            try:
                res = check_event(client, ev, dump=dump, exclude=exclude)
            except Exception as e:  # noqa
                log(f"{url} 錯誤: {e}")
                busy = True
                client = PiaClient()  # 連線錯誤才換新 session
                continue
            if not res["ok"]:
                log(f"{ev.get('name') or url}: {res['reason']}")
                busy = True
                if "403" in res["reason"]:
                    client = PiaClient()
                continue

            if res.get("sale_end"):
                ev_state["_sale_end"] = res["sale_end"]
            ev_state["_title"] = res["title"]
            perfs = res["perfs"]
            if not perfs:
                log(f"{res['title']}: 找不到場次資訊 (可用 --dump 檢查頁面)")
                continue
            summary = ", ".join(f"{p['label']}={'有票' if p['status'] == 'available' else '無'}" for p in perfs)
            log(f"{res['title']}: {summary}  (累計請求 {client.requests} 次)")

            newly = []
            now = time.time()
            for p in perfs:
                prev = ev_state.get(p["key"], {})
                if p["status"] == "available":
                    last = prev.get("notified_at", 0)
                    if prev.get("status") != "available" or (remind and now - last >= remind):
                        newly.append(p)
                        prev["notified_at"] = now
                prev["status"] = p["status"]
                ev_state[p["key"]] = prev

            if newly:
                lines = [f"🎫 PIA 釋票通知！", res["title"], ""]
                lines += [f"✅ {p['label']}\n   {p['detail']}" for p in newly]
                lines += ["", f"👉 {url}"]
                line_send(cfg, "\n".join(lines))
            STATE_PATH.write_text(json.dumps(state, ensure_ascii=False, indent=2), encoding="utf-8")
            time.sleep(random.uniform(2, 5))

        if once:
            return
        backoff = min(backoff + 1, 5) if busy else 0
        wait = interval * (2 ** backoff if busy else 1)
        wait = min(wait, 900) + random.uniform(0, interval * 0.3)
        if deadline:
            if time.time() + wait >= deadline:
                log(f"已執行 {duration_min} 分鐘，本輪結束")
                return
        time.sleep(wait)


def main():
    ap = argparse.ArgumentParser(description="PIA 報報 — チケットぴあ 釋票監控")
    ap.add_argument("--once", action="store_true", help="只檢查一次")
    ap.add_argument("--dump", action="store_true", help="存下抓到的頁面以便除錯 (會同時啟用 --once)")
    ap.add_argument("--test-line", action="store_true", help="傳送 LINE 測試訊息")
    ap.add_argument("--duration", type=float, default=0, help="執行幾分鐘後自動結束 (GitHub Actions 用)")
    args = ap.parse_args()

    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    cfg = load_config()

    if args.test_line:
        line_send(cfg, "PIA 報報 測試訊息 ✅ 收到這則就代表 LINE 通知設定成功！")
        return
    log(f"開始監控 {len(cfg.get('events', []))} 個活動，每 {cfg.get('interval_seconds', 60)} 秒檢查一次 (Ctrl+C 結束)")
    try:
        run(cfg, once=args.once or args.dump, dump=args.dump, duration_min=args.duration)
    except KeyboardInterrupt:
        log("已停止")


if __name__ == "__main__":
    main()
