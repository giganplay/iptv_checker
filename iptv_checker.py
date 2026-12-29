"""
IPTV Checker for Windows 11
--------------------------------
Version history (the number goes up with every update: 1.5, 1.6, 1.7, ...)
  1.5  First release: IPTV links, Stalker (MAC) portals, Xtream logins, themes,
       sorting, duplicate filter, right-click copy and a stream preview for the top 5 results.
  1.6  Preview loads only the first two categories of a playlist (faster) and skips
       channels that do not play (up to 5 tries).
  1.7  Preview loads only 2 Live TV categories whose names start with EN, US, USA, AM or United States
       (an optional | may follow, e.g. "US| NEWS").
  1.8  AM added to the accepted category prefixes (now EN, US, USA, AM or United States).
  1.9  Paste a code or a page link (paste.sh, pastebin, web pages ...) in the main window and
       every account found there is checked. Preview button on every working result.
  2.0  Stalker portals are found in text like "Portal : http://host/c/" + "MAC Addr : 00:1A:..",
       also in the Stalker window, which now accepts codes and page links as well.
  3.0  Removed the "Video only ... (no sound)" line from the preview window.
  2.9  Preview tells you WHY there is no sound (status line + Copy details), a bad sound frame no
       longer drops the sound player, and the decoder's console chatter is silenced at the system level.
  2.8  Sound in the preview (Windows): plays at 50% volume, with a volume slider. Needs the
       small "av" component; the preview offers to install it. Without it the preview stays silent.
  2.7  Animated TV in the top-right corner (antenna, changing screen). Click it to change channel.
  2.6  Video decoder warnings ("h264 ... mmco: unref short failure") are silenced; they were
       harmless noise from live streams, not errors.
  2.5  Stop button next to the progress bar: ends the checking and shows what is done so far.
  2.4  Faster large checks: 32 accounts at once, accounts of different servers are interleaved,
       the player name that worked is remembered per server, and a server that is clearly
       offline (timeouts / refused / no such host twice in a row) is not retried again.
  2.3  Warning popup (Proceed / Cancel) when a source holds more than 250 accounts.
  2.2  "United States" added to the accepted category prefixes (EN, US, USA, AM, United States).
  2.1  Stalker preview made sturdier: reads more portal answer formats, has a second way to
       list channels, shows which step failed and can copy the details (Copy details button).

Paste Xtream-Codes style IPTV links (ending in output=m3u8 or output=ts),
click Submit, and see for each link:
  - Expiration date
  - Connections allowed
  - Connections currently in use
Expired links are shown with a red line through them.

Requires Python 3.8+. The checker itself needs nothing extra. The stream preview uses
OpenCV (pip install opencv-python-headless); the app offers to install it the first time
you click Preview. Sound in the preview needs one more small package (pip install av); the
preview window offers to install that too. Sound plays through Windows' own audio.
"""

import base64
import hashlib
import html
import importlib
import json
import math
import os
import random
import re
import subprocess
import sys
import socket
import threading
import time
import tkinter as tk
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from datetime import datetime, timedelta
from tkinter import ttk
from urllib.error import HTTPError, URLError
from urllib.parse import urlparse, parse_qs, urlencode
from urllib.request import Request, urlopen

APP_VERSION = "3.0"   # bump with every update: 3.0 -> 3.1 -> 3.2 ...

URL_RE = re.compile(r"https?://\S+", re.IGNORECASE)
USER_AGENT = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) IPTVChecker/1.0"


def extract_links(raw_text):
    """Pull every http(s) link out of the pasted text, keeping order, no dupes."""
    seen, links = set(), []
    for m in URL_RE.findall(raw_text.replace("&amp;", "&")):
        link = m.rstrip(",;")
        if link not in seen:
            seen.add(link)
            links.append(link)
    return links


def parse_credentials(link):
    """Return (base_url, username, password) from an IPTV link."""
    parsed = urlparse(link)
    base = f"{parsed.scheme}://{parsed.netloc}"
    qs = parse_qs(parsed.query)
    user = qs.get("username", [None])[0]
    pwd = qs.get("password", [None])[0]

    # Fallback for path style links: http://host:port/[live/]user/pass/123.ts
    if not user or not pwd:
        parts = [p for p in parsed.path.split("/") if p]
        if parts and parts[0].lower() in ("live", "movie", "series"):
            parts = parts[1:]
        if len(parts) >= 2:
            user, pwd = parts[0], parts[1]

    if not user or not pwd:
        raise ValueError("Could not find username/password in link")
    return base, user, pwd


# Many IPTV panels return an empty page when they dislike the client name or when
# several requests hit them at once, so: try a few common client names, and only
# talk to one server at a time (different servers are still checked in parallel).
USER_AGENTS = [
    "VLC/3.0.20 LibVLC/3.0.20",
    "IPTVSmartersPro/3.0.9",
    "okhttp/4.12.0",
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 Chrome/124.0 Safari/537.36",
]
_host_locks = {}
_host_locks_guard = threading.Lock()


def _host_lock(host):
    with _host_locks_guard:
        return _host_locks.setdefault(host, threading.Lock())


CHECK_WORKERS = 32          # accounts checked at the same time (one at a time per server)
_good_ua = {}               # server -> player name that worked last time
_down_count = {}            # server -> consecutive "cannot connect" failures
_down_msg = {}              # server -> text of the last such failure
DOWN_AFTER = 2              # this many in a row = server is offline for the rest of this run


def reset_host_memory():
    _good_ua.clear()
    _down_count.clear()
    _down_msg.clear()


def _is_unreachable(exc):
    """True for 'nobody is answering' errors (more player names will not help)."""
    if isinstance(exc, HTTPError):
        return False
    reason = exc.reason if isinstance(exc, URLError) else exc
    return isinstance(reason, (socket.timeout, TimeoutError, ConnectionRefusedError,
                               socket.gaierror)) or (
        isinstance(reason, OSError) and getattr(reason, "errno", None) in (101, 113, 10051, 10065))


def fetch_account_json(api_url):
    """GET the player_api URL, retrying with other client names. Returns parsed JSON."""
    host = urlparse(api_url).netloc.lower()
    if _down_count.get(host, 0) >= DOWN_AFTER:
        raise ConnectionError(_down_msg.get(host, "server not reachable") + " (server skipped: offline)")
    last = "no response"
    order = list(USER_AGENTS)
    if _good_ua.get(host) in order:            # try what worked before first
        order.remove(_good_ua[host])
        order.insert(0, _good_ua[host])
    for attempt, ua in enumerate(order):
        if attempt:
            time.sleep(1.0)
        try:
            req = Request(api_url, headers={"User-Agent": ua, "Accept": "*/*"})
            with urlopen(req, timeout=20) as resp:
                status = resp.status
                body = resp.read().decode("utf-8", errors="replace").strip().lstrip("\ufeff")
            if not body:
                last = f"server sent an empty reply (HTTP {status})"
                continue
            try:
                data = json.loads(body)
                _good_ua[host] = ua
                _down_count[host] = 0
                return data
            except ValueError:
                snippet = " ".join(body[:80].split())
                last = f"server did not return account data (HTTP {status}): {snippet}"
        except HTTPError as e:
            last = f"HTTP error {e.code}"
            _down_count[host] = 0
        except Exception as e:
            last = f"{type(e).__name__}: {e}"
            if _is_unreachable(e):             # another player name will not fix this
                _down_count[host] = _down_count.get(host, 0) + 1
                _down_msg[host] = last
                raise ConnectionError(last) from None
    _down_count[host] = 0                      # the server did answer, just not usefully
    raise ValueError(last)


def probe_playlist(link):
    """When account info is unavailable, see whether the playlist link itself loads."""
    try:
        req = Request(link, headers={"User-Agent": USER_AGENTS[0]})
        with urlopen(req, timeout=15) as resp:
            head = resp.read(300).decode("utf-8", errors="replace").strip()
        if head.upper().startswith("#EXTM3U"):
            return " | The playlist itself loads, but this server hides account details"
        if not head:
            return " | The playlist link also returns nothing (account may be expired, disabled or blocked)"
        return " | The playlist link returned something that is not a playlist"
    except Exception:
        return " | The playlist link could not be reached either"


def _account_key(link):
    """Same server + username + password = same account."""
    try:
        base, user, pwd = parse_credentials(link)
        return (urlparse(base).netloc.lower(), user, pwd)
    except Exception:
        return None  # unreadable link: never treated as a duplicate


def _is_m3u_plus(link):
    return "m3u_plus" in [t.lower() for t in parse_qs(urlparse(link).query).get("type", [])]


def dedupe_links(links):
    """
    Collapse links that log in with the same server/username/password.
    From each group the type=m3u_plus link is kept (or the first link if none is m3u_plus).
    Returns (kept_links, number_removed).
    """
    groups, order = {}, []
    for i, link in enumerate(links):
        key = _account_key(link) or ("unique", i)
        if key not in groups:
            groups[key] = []
            order.append(key)
        groups[key].append(link)
    kept = []
    for key in order:
        group = groups[key]
        kept.append(next((l for l in group if _is_m3u_plus(l)), group[0]))
    return kept, len(links) - len(kept)


def check_link(link):
    """Query the server and return a dict describing the account."""
    result = {"link": link, "ok": False, "expired": False}
    try:
        base, user, pwd = parse_credentials(link)
        api = f"{base}/player_api.php?" + urlencode({"username": user, "password": pwd})
        with _host_lock(urlparse(base).netloc.lower()):
            try:
                data = fetch_account_json(api)
            except ConnectionError:
                raise
            except ValueError as e:
                raise ValueError(f"{e}{probe_playlist(link)}") from None
            time.sleep(0.3)  # be gentle with the server

        info = data.get("user_info")
        if not info or info.get("auth") in (0, "0"):
            raise ValueError("Authentication failed / account not found")

        exp_raw = info.get("exp_date")
        exp_dt = None
        if exp_raw in (None, "", "null"):
            exp_text = "Never (unlimited)"
            exp_dt = datetime.max  # sorts as the farthest-out date
        else:
            exp_dt = datetime.fromtimestamp(int(exp_raw))
            exp_text = exp_dt.strftime("%A, %B %d, %Y  %I:%M %p")
            if exp_dt < datetime.now():
                result["expired"] = True

        result.update(
            ok=True,
            expiration=exp_text,
            exp_dt=exp_dt,
            max_conn=str(info.get("max_connections", "?")),
            active_conn=str(info.get("active_cons", "?")),
            status=str(info.get("status", "?")),
        )
    except Exception as e:  # network errors, bad JSON, bad link, etc.
        result["error"] = f"{type(e).__name__}: {e}"
    return result


# ======================================================================
#  Stalker / Ministra portal support (portal link + MAC address)
# ======================================================================

MAC_RE = re.compile(r"(?:[0-9A-Fa-f]{2}[:\-]){5}[0-9A-Fa-f]{2}")
STALKER_UA = (
    "Mozilla/5.0 (QtEmbedded; U; Linux; C) AppleWebKit/533.3 (KHTML, like Gecko) "
    "MAG250 stbapp ver: 4 rev: 1812 Mobile Safari/533.3"
)
DATE_FORMATS = (
    "%Y-%m-%d %H:%M:%S", "%Y-%m-%dT%H:%M:%S", "%Y-%m-%d", "%Y/%m/%d",
    "%d.%m.%Y", "%d-%m-%Y", "%d/%m/%Y",
    "%B %d %Y %I:%M %p", "%B %d %Y", "%b %d %Y %I:%M %p", "%b %d %Y",
    "%d %B %Y", "%d %b %Y",
)


def parse_stalker_input(raw_text):
    """
    Each non-empty line should hold a portal link and a MAC address
    (any separator: space, comma, tab, |). Returns list of (link, mac, error).
    """
    entries, seen = [], set()
    for line in raw_text.splitlines():
        line = line.strip()
        if not line:
            continue
        macs = MAC_RE.findall(line)
        # Remove the MAC first so a separator like "," or "|" can't stick to the link
        urls = URL_RE.findall(re.sub(r"[,;|\t]", " ", MAC_RE.sub(" ", line)))
        if not urls or not macs:
            entries.append((line, "", "Line needs both a portal link and a MAC address"))
            continue
        link = urls[0].rstrip(",;|")
        mac = macs[0].replace("-", ":").upper()
        if (link, mac) not in seen:
            seen.add((link, mac))
            entries.append((link, mac, None))
    return entries


def stalker_endpoints(portal_url):
    """Build the likely server endpoints for a portal link such as http://host/c/"""
    p = urlparse(portal_url)
    root = f"{p.scheme}://{p.netloc}"
    path = p.path or ""
    candidates = []
    if path.lower().endswith(".php"):
        candidates.append(root + path)
        prefix = path.rsplit("/", 1)[0]
    else:
        prefix = re.sub(r"/c/?$", "", path).rstrip("/")
    candidates += [
        f"{root}{prefix}/server/load.php",
        f"{root}{prefix}/portal.php",
    ]
    if "/stalker_portal" not in prefix:
        candidates.append(f"{root}{prefix}/stalker_portal/server/load.php")
        candidates.append(f"{root}{prefix}/stalker_portal/portal.php")
    seen, out = set(), []
    for c in candidates:
        if c not in seen:
            seen.add(c)
            out.append(c)
    return out


def _stalker_get(endpoint, params, mac, referer, token=None, timeout=20):
    url = endpoint + "?" + urlencode(params)
    headers = {
        "User-Agent": STALKER_UA,
        "X-User-Agent": "Model: MAG250; Link: WiFi",
        "Accept": "*/*",
        "Referer": referer,
        "Cookie": f"mac={mac}; stb_lang=en; timezone=America/Chicago",
    }
    if token:
        headers["Authorization"] = f"Bearer {token}"
    with urlopen(Request(url, headers=headers), timeout=timeout) as resp:
        text = resp.read().decode("utf-8", errors="replace").strip().lstrip("\ufeff")
    try:
        return json.loads(text)
    except ValueError:
        # some portals print warnings or wrapper text around the JSON answer
        m = re.search(r"\{.*\}", text, re.DOTALL)
        if m:
            try:
                return json.loads(m.group(0))
            except ValueError:
                pass
        raise ValueError("the portal did not answer with data: "
                         + (" ".join(text.split())[:120] or "empty answer"))


def parse_stalker_date(value):
    """Turn a portal's expiry value into a datetime, or None if unrecognised."""
    s = str(value).strip()
    if not s:
        return None
    if s.isdigit():
        n = int(s)
        if n == 0:
            return None
        if n > 10**11:  # milliseconds
            n //= 1000
        return datetime.fromtimestamp(n)
    s = s.replace(",", "")
    for fmt in DATE_FORMATS:
        try:
            return datetime.strptime(s, fmt)
        except ValueError:
            continue
    return None


def _as_dict(js):
    return js if isinstance(js, dict) else {}


def check_stalker(portal_url, mac):
    """Handshake with a Stalker portal and read the account's expiry / connections."""
    result = {"link": portal_url, "mac": mac, "ok": False, "expired": False}
    try:
        token, endpoint, last_err = None, None, None
        for ep in stalker_endpoints(portal_url):
            try:
                data = _stalker_get(
                    ep,
                    {"type": "stb", "action": "handshake", "token": "", "JsHttpRequest": "1-xml"},
                    mac, portal_url,
                )
                tok = _as_dict(data.get("js")).get("token")
                if tok:
                    token, endpoint = tok, ep
                    break
            except Exception as e:
                last_err = e
        if not token:
            detail = f" ({type(last_err).__name__}: {last_err})" if last_err else ""
            raise ValueError("Handshake failed - check the portal link and MAC" + detail)

        profile, acct = {}, {}
        try:  # some portals require get_profile before account info is available
            profile = _as_dict(_stalker_get(
                endpoint,
                {
                    "type": "stb", "action": "get_profile", "hd": "1", "ver": "",
                    "num_banks": "2", "stb_type": "MAG250", "client_type": "STB",
                    "image_version": "218", "video_out": "hdmi", "auth_second_step": "1",
                    "hw_version": "1.7-BD-00", "not_valid_token": "0",
                    "api_signature": "262", "JsHttpRequest": "1-xml",
                },
                mac, portal_url, token,
            ).get("js"))
        except Exception:
            pass
        try:
            acct = _as_dict(_stalker_get(
                endpoint,
                {"type": "account_info", "action": "get_main_info", "JsHttpRequest": "1-xml"},
                mac, portal_url, token,
            ).get("js"))
        except Exception:
            pass
        if not profile and not acct:
            raise ValueError("Portal accepted the handshake but returned no account data")

        # Expiration: the field name varies between portals, so try the common ones.
        exp_raw = None
        for src in (acct, profile):
            for key in ("end_date", "phone", "expire_billing_date", "expiry", "exp_date"):
                if str(src.get(key, "")).strip():
                    exp_raw = src[key]
                    break
            if exp_raw is not None:
                break

        exp_dt = None
        if exp_raw is None:
            exp_text = "Not provided by portal"
        else:
            exp_dt = parse_stalker_date(exp_raw)
            if exp_dt is None:
                exp_text = str(exp_raw)  # unrecognised format - shown as-is
            else:
                exp_text = exp_dt.strftime("%A, %B %d, %Y  %I:%M %p")
                if exp_dt < datetime.now():
                    result["expired"] = True

        def first(keys):
            for src in (acct, profile):
                for k in keys:
                    if str(src.get(k, "")).strip():
                        return str(src[k])
            return "Not provided by portal"

        result.update(
            ok=True,
            expiration=exp_text,
            exp_dt=exp_dt,
            max_conn=first(("max_online", "max_connections")),
            active_conn=first(("active_cons", "active_connections")),
        )
    except Exception as e:
        result["error"] = f"{type(e).__name__}: {e}"
    return result


def sort_results(results):
    """
    Sort order for results:
      1. Most connections allowed first
      2. Then farthest-out expiration date first (never-expiring at the very top
         of its group; unknown dates and already-expired oldest dates sink down)
      3. Errors at the very bottom
    Ties keep the order the links were pasted in.
    """
    good = [r for r in results if r["ok"]]
    bad = [r for r in results if not r["ok"]]

    def conn(r):
        try:
            return int(r["max_conn"])
        except (TypeError, ValueError):
            return 0

    # Two stable passes: date first, then connections (so connections win)
    good.sort(key=lambda r: r.get("exp_dt") or datetime.min, reverse=True)
    good.sort(key=conn, reverse=True)
    return good + bad


# ======================================================================
#  Colors & themes
# ======================================================================

THEMES = {
    "dark": dict(      # Midnight Dark (default)
        bg="#0f1420", panel="#1a2133", field="#0b0f18", border="#2c3856",
        fg="#e6eaf2", muted="#8a96b0",
        accent="#00c2d1", accent_hover="#33d6e3", accent_fg="#04141a",
        accent2="#8b5cf6", accent2_hover="#a37cff", accent2_fg="#ffffff",
        title="#00e0f0", good="#3ddc84", label="#7aa2ff", warn="#ffb454",
        bad="#ff6b6b", expired="#ff4d4d", select="#24457f",
    ),
    "light": dict(
        bg="#eef2f9", panel="#ffffff", field="#ffffff", border="#c5cfe3",
        fg="#1a2233", muted="#5b6785",
        accent="#0a8fa0", accent_hover="#0b7584", accent_fg="#ffffff",
        accent2="#6d3fd6", accent2_hover="#5a30b8", accent2_fg="#ffffff",
        title="#0a6f7d", good="#1b7f2a", label="#2f5bd0", warn="#b36200",
        bad="#c62828", expired="#d32f2f", select="#bcd3ff",
    ),
    "dracula": dict(
        bg="#282a36", panel="#343746", field="#21222c", border="#44475a",
        fg="#f8f8f2", muted="#9aa2c8",
        accent="#bd93f9", accent_hover="#d0b0ff", accent_fg="#1e1f29",
        accent2="#ff79c6", accent2_hover="#ff9ad5", accent2_fg="#1e1f29",
        title="#ff79c6", good="#50fa7b", label="#8be9fd", warn="#ffb86c",
        bad="#ff5555", expired="#ff5555", select="#44475a",
    ),
    "nord": dict(
        bg="#2e3440", panel="#3b4252", field="#242933", border="#4c566a",
        fg="#eceff4", muted="#9aa5b8",
        accent="#88c0d0", accent_hover="#9fd0de", accent_fg="#2e3440",
        accent2="#b48ead", accent2_hover="#c7a3c0", accent2_fg="#2e3440",
        title="#88c0d0", good="#a3be8c", label="#81a1c1", warn="#ebcb8b",
        bad="#d57780", expired="#d57780", select="#434c5e",
    ),
    "solarized": dict(
        bg="#002b36", panel="#073642", field="#00212b", border="#586e75",
        fg="#eee8d5", muted="#93a1a1",
        accent="#2aa198", accent_hover="#35bdb3", accent_fg="#002b36",
        accent2="#6c71c4", accent2_hover="#868ce0", accent2_fg="#fdf6e3",
        title="#35c0b6", good="#9ab000", label="#4aa3e6", warn="#e0a000",
        bad="#f0504d", expired="#f0504d", select="#124a58",
    ),
    "gruvbox": dict(
        bg="#282828", panel="#3c3836", field="#1d2021", border="#504945",
        fg="#ebdbb2", muted="#a89984",
        accent="#fabd2f", accent_hover="#fcd05f", accent_fg="#282828",
        accent2="#d3869b", accent2_hover="#e3a0b3", accent2_fg="#282828",
        title="#fabd2f", good="#b8bb26", label="#83a598", warn="#fe8019",
        bad="#fb4934", expired="#fb4934", select="#504945",
    ),
    "neon": dict(      # Neon Green
        bg="#050a05", panel="#0d1a0d", field="#030603", border="#1f4d1f",
        fg="#d8ffd8", muted="#6fb36f",
        accent="#39ff14", accent_hover="#7dff62", accent_fg="#021002",
        accent2="#00e676", accent2_hover="#4dffa0", accent2_fg="#021002",
        title="#39ff14", good="#39ff14", label="#00e5a0", warn="#ffea00",
        bad="#ff4d6d", expired="#ff3b3b", select="#0f5a1c",
    ),
    "orange": dict(    # Bright Orange
        bg="#140a02", panel="#24140a", field="#0d0601", border="#5c3410",
        fg="#fff0e0", muted="#c4915e",
        accent="#ff8c00", accent_hover="#ffa733", accent_fg="#1a0b00",
        accent2="#ff5e1a", accent2_hover="#ff7f47", accent2_fg="#1a0b00",
        title="#ff9d1f", good="#7dd957", label="#ffc266", warn="#ffe14d",
        bad="#ff5c7a", expired="#ff4040", select="#6b3a0c",
    ),
}
# Names shown in the theme drop-down (same order as THEMES)
THEME_LABELS = {
    "dark": "Midnight Dark",
    "light": "Light",
    "dracula": "Dracula",
    "nord": "Nord",
    "solarized": "Solarized Dark",
    "gruvbox": "Gruvbox Dark",
    "neon": "Neon Green",
    "orange": "Bright Orange",
}
THEME_FILE = os.path.expanduser("~/.iptv_checker_theme")


def load_theme_name():
    try:
        with open(THEME_FILE, encoding="utf-8") as f:
            name = f.read().strip()
        if name in THEMES:
            return name
    except Exception:
        pass
    return "dark"


def save_theme_name(name):
    try:
        with open(THEME_FILE, "w", encoding="utf-8") as f:
            f.write(name)
    except Exception:
        pass


def apply_ttk_theme(root, p):
    """Colour every ttk widget (buttons, labels, frames, scrollbars) from palette p."""
    st = ttk.Style(root)
    try:
        st.theme_use("clam")
    except tk.TclError:
        pass
    base = ("Segoe UI", 10)
    st.configure(".", background=p["bg"], foreground=p["fg"], fieldbackground=p["field"],
                 bordercolor=p["border"], troughcolor=p["panel"], font=base)
    st.configure("TFrame", background=p["bg"])
    st.configure("TLabel", background=p["bg"], foreground=p["fg"])
    st.configure("Muted.TLabel", background=p["bg"], foreground=p["muted"])
    st.configure("Title.TLabel", background=p["bg"], foreground=p["title"],
                 font=("Segoe UI", 20, "bold"))
    st.configure("ResultsHead.TLabel", background=p["bg"], foreground=p["accent"],
                 font=("Segoe UI", 10, "bold"))
    st.configure("Loading.TLabel", background=p["bg"], foreground=p["warn"],
                 font=("Segoe UI", 10))
    st.configure("Horizontal.TProgressbar", troughcolor=p["panel"], background=p["accent"],
                 bordercolor=p["border"], lightcolor=p["accent"], darkcolor=p["accent"],
                 thickness=10)
    st.configure("TEntry", fieldbackground=p["field"], foreground=p["fg"],
                 insertcolor=p["accent"], bordercolor=p["border"],
                 lightcolor=p["border"], darkcolor=p["border"], padding=5)
    st.map("TEntry", bordercolor=[("focus", p["accent"])],
           lightcolor=[("focus", p["accent"])], darkcolor=[("focus", p["accent"])])
    st.configure("TCheckbutton", background=p["bg"], foreground=p["muted"],
                 focuscolor=p["bg"], indicatorbackground=p["field"],
                 indicatorforeground=p["accent"])
    st.map("TCheckbutton", background=[("active", p["bg"])],
           foreground=[("active", p["fg"])],
           indicatorbackground=[("selected", p["accent"]), ("!selected", p["field"])])
    st.configure("TLabelframe", background=p["bg"], bordercolor=p["border"])
    st.configure("TLabelframe.Label", background=p["bg"], foreground=p["accent"],
                 font=("Segoe UI", 10, "bold"))

    for style, bg, hover, fg in (
        ("TButton", p["panel"], p["border"], p["fg"]),
        ("Accent.TButton", p["accent"], p["accent_hover"], p["accent_fg"]),
        ("Purple.TButton", p["accent2"], p["accent2_hover"], p["accent2_fg"]),
    ):
        st.configure(style, background=bg, foreground=fg, bordercolor=p["border"],
                     lightcolor=bg, darkcolor=bg, focuscolor=bg, borderwidth=1,
                     padding=(14, 6), font=("Segoe UI", 10, "bold"), relief="flat")
        st.map(style,
               background=[("disabled", p["border"]), ("active", hover)],
               foreground=[("disabled", p["muted"])],
               lightcolor=[("active", hover)], darkcolor=[("active", hover)])

    st.configure("Preview.TButton", background=p["accent2"], foreground=p["accent2_fg"],
                 bordercolor=p["border"], lightcolor=p["accent2"], darkcolor=p["accent2"],
                 focuscolor=p["accent2"], padding=(10, 2), font=("Segoe UI", 9, "bold"),
                 relief="flat")
    st.map("Preview.TButton", background=[("active", p["accent2_hover"])],
           lightcolor=[("active", p["accent2_hover"])], darkcolor=[("active", p["accent2_hover"])])

    st.configure("TCombobox", fieldbackground=p["panel"], background=p["border"],
                 foreground=p["fg"], arrowcolor=p["fg"], bordercolor=p["border"],
                 lightcolor=p["border"], darkcolor=p["border"],
                 selectbackground=p["panel"], selectforeground=p["fg"], padding=4)
    st.map("TCombobox",
           fieldbackground=[("readonly", p["panel"])],
           foreground=[("readonly", p["fg"])],
           selectbackground=[("readonly", p["panel"])],
           selectforeground=[("readonly", p["fg"])],
           background=[("active", p["accent"])],
           arrowcolor=[("active", p["accent_fg"])])
    # drop-down list of the combobox
    root.option_add("*TCombobox*Listbox.background", p["panel"])
    root.option_add("*TCombobox*Listbox.foreground", p["fg"])
    root.option_add("*TCombobox*Listbox.selectBackground", p["accent"])
    root.option_add("*TCombobox*Listbox.selectForeground", p["accent_fg"])

    st.configure("Vertical.TScrollbar", background=p["border"], troughcolor=p["panel"],
                 bordercolor=p["panel"], arrowcolor=p["fg"],
                 lightcolor=p["border"], darkcolor=p["border"])
    st.map("Vertical.TScrollbar", background=[("active", p["accent"])])


def _hex_to_rgb(h):
    h = h.lstrip("#")
    return tuple(int(h[i:i + 2], 16) for i in (0, 2, 4))


def _lerp_color(c1, c2, t):
    a, b = _hex_to_rgb(c1), _hex_to_rgb(c2)
    return "#%02x%02x%02x" % tuple(round(a[i] + (b[i] - a[i]) * t) for i in range(3))


def _round_rect(c, x1, y1, x2, y2, r, **kw):
    pts = [x1 + r, y1, x2 - r, y1, x2, y1, x2, y1 + r, x2, y2 - r, x2, y2,
           x2 - r, y2, x1 + r, y2, x1, y2, x1, y2 - r, x1, y1 + r, x1, y1]
    return c.create_polygon(pts, smooth=True, **kw)


LOGO_W, LOGO_H = 170, 90


def draw_logo(c, p):
    """Draw a sleek modern smart-TV logo (no image files needed)."""
    c.delete("all")
    c.configure(bg=p["bg"])
    # soft glow rings behind the set
    for i, pad in enumerate((10, 6, 3)):
        _round_rect(c, 6 - pad, 6 - pad, 116 + pad, 66 + pad, 10 + pad,
                    fill="", outline=_lerp_color(p["bg"], p["accent"], 0.12 + 0.1 * i), width=1)
    # slim bezel
    _round_rect(c, 6, 6, 116, 66, 8, fill=p["panel"], outline=p["accent"], width=2)
    # screen with a purple -> teal gradient
    top, bottom = 13, 59
    for y in range(top, bottom + 1):
        t = (y - top) / (bottom - top)
        c.create_line(13, y, 109, y, fill=_lerp_color(p["accent2"], p["accent"], t))
    # glossy highlight across the top-left of the screen
    c.create_polygon(13, 13, 62, 13, 36, 59, 13, 59,
                     fill=_lerp_color(p["accent2"], "#ffffff", 0.18), outline="")
    # play button
    c.create_polygon(53, 24, 53, 48, 77, 36, fill="#ffffff", outline="")
    # power LED
    c.create_oval(103, 61, 108, 66, fill=p["good"], outline="")
    # stand
    c.create_rectangle(54, 66, 68, 72, fill=p["accent"], outline="")
    _round_rect(c, 38, 72, 84, 78, 3, fill=p["accent"], outline="")
    # signal waves
    for r in (14, 26, 38):
        c.create_arc(122 - r, 36 - r, 122 + r, 36 + r, start=-45, extent=90,
                     style="arc", outline=p["accent"], width=3)
    c.create_oval(119, 33, 125, 39, fill=p["accent"], outline="")


TV_W, TV_H = 150, 90


class AnimatedTV:
    """A little retro TV for the top-right corner. Antenna wobbles, the screen flips
    between colour bars, static, a signal wave and a play scene. Drawn with canvas items
    only (no image files) and moved a few times per second."""

    SCENE_FRAMES = 38          # ~2.3 seconds per scene at 60 ms per frame
    STEP_MS = 60

    def __init__(self, parent):
        self.canvas = tk.Canvas(parent, width=TV_W, height=TV_H,
                                highlightthickness=0, borderwidth=0)
        self.p = None
        self.job = None
        self.frame = 0
        self.canvas.bind("<Destroy>", lambda _e: self.stop())
        self.canvas.bind("<Button-1>", lambda _e: self._next_scene())   # click = change channel

    # ---- drawing ------------------------------------------------------
    def draw(self, p):
        self.stop()
        self.p = p
        c = self.canvas
        c.delete("all")
        c.configure(bg=p["bg"])
        self.sx0, self.sy0, self.sx1, self.sy1 = 24, 30, 112, 74      # screen area
        # antenna (two rods from the top of the set)
        self.ant = [c.create_line(68, 24, 50, 6, fill=p["muted"], width=2, capstyle="round"),
                    c.create_line(68, 24, 86, 6, fill=p["muted"], width=2, capstyle="round")]
        self.tips = [c.create_oval(0, 0, 0, 0, fill=p["accent"], outline=""),
                     c.create_oval(0, 0, 0, 0, fill=p["accent2"], outline="")]
        # glow + body + screen frame
        self.glow = _round_rect(c, 10, 22, 126, 82, 12, fill="", outline=p["accent"], width=1)
        _round_rect(c, 14, 24, 122, 80, 10, fill=p["panel"], outline=p["accent"], width=2)
        _round_rect(c, self.sx0 - 3, self.sy0 - 3, self.sx1 + 3, self.sy1 + 3, 6,
                    fill=p["bg"], outline=p["border"], width=1)
        x0, y0, x1, y1 = self.sx0, self.sy0, self.sx1, self.sy1
        self.screen = c.create_rectangle(x0, y0, x1, y1, fill="#10131c", outline="")
        # scene 0: colour bars
        cols = ["#e8e8e8", "#e6d84a", "#3ac8d8", "#47c75a", "#c64ad0", "#d64545", "#3b55d6"]
        w = (x1 - x0) / len(cols)
        self.bars = [c.create_rectangle(x0 + i * w, y0, x0 + (i + 1) * w, y1,
                                        fill=col, outline="") for i, col in enumerate(cols)]
        # scene 1: static (grid of small cells)
        self.cells = []
        cw, ch = 8, 5.5
        for gx in range(int((x1 - x0) // cw)):
            for gy in range(int((y1 - y0) // ch)):
                self.cells.append(c.create_rectangle(
                    x0 + gx * cw, y0 + gy * ch, x0 + (gx + 1) * cw, y0 + (gy + 1) * ch,
                    fill="#555555", outline=""))
        # scene 2: signal wave
        self.wave_bg = c.create_rectangle(x0, y0, x1, y1, fill="#0b1a14", outline="")
        self.wave = c.create_line(x0, 52, x1, 52, fill=p["good"], width=2, smooth=True)
        # scene 3: play button + equaliser bars
        self.play_bg = c.create_rectangle(x0, y0, x1, y1, fill=p["accent2"], outline="")
        self.play = c.create_polygon(60, 40, 60, 66, 82, 53, fill="#ffffff", outline="")
        self.eq = [c.create_rectangle(0, 0, 0, 0, fill=_lerp_color(p["accent2"], "#ffffff", 0.55),
                                      outline="") for _ in range(8)]
        self.groups = [self.bars, self.cells,
                       [self.wave_bg, self.wave], [self.play_bg, self.play] + self.eq]
        # scan line, glass shine, knobs, LED, feet
        self.scan = c.create_rectangle(x0, y0, x1, y0 + 2, fill="#8d93a0", outline="")
        shine = _lerp_color(p["panel"], "#ffffff", 0.55)       # glass reflection
        c.create_line(x0 + 4, y0 + 14, x0 + 14, y0 + 3, fill=shine, width=2, capstyle="round")
        c.create_line(x0 + 4, y0 + 22, x0 + 22, y0 + 3, fill=shine, width=1)
        self.led = c.create_oval(115, 74, 120, 79, fill=p["good"], outline="")
        c.create_rectangle(30, 80, 38, 86, fill=p["accent"], outline="")
        c.create_rectangle(98, 80, 106, 86, fill=p["accent"], outline="")
        self.scene = 0
        self.frame = 0
        self._show_scene()
        self.start()

    def _show_scene(self):
        c = self.canvas
        for i, group in enumerate(self.groups):
            for item in group:
                c.itemconfigure(item, state="normal" if i == self.scene else "hidden")

    def _next_scene(self):
        if self.p is None:
            return
        self.scene = (self.scene + 1) % len(self.groups)
        self.frame = 0
        self._show_scene()

    # ---- animation ----------------------------------------------------
    def start(self):
        if self.job is None:
            self.job = self.canvas.after(self.STEP_MS, self._tick)

    def stop(self):
        if self.job is not None:
            try:
                self.canvas.after_cancel(self.job)
            except Exception:
                pass
            self.job = None

    def _tick(self):
        self.job = None
        if self.p is None:
            return
        try:
            self._animate()
            self.job = self.canvas.after(self.STEP_MS, self._tick)
        except tk.TclError:      # window closed
            self.job = None

    def _animate(self):
        c, p, f = self.canvas, self.p, self.frame
        self.frame += 1
        if self.frame >= self.SCENE_FRAMES:
            self._next_scene()
        t = f * self.STEP_MS / 1000.0
        # antenna wobble
        for k, (rod, tip, base) in enumerate(zip(self.ant, self.tips, (-18, 18))):
            dx = base + 7 * math.sin(t * 3.0 + k * 1.7)
            ex, ey = 68 + dx * 1.15, 6 + 2 * math.sin(t * 2.0 + k)
            c.coords(rod, 68, 24, ex, ey)
            c.coords(tip, ex - 3, ey - 3, ex + 3, ey + 3)
        # glow pulse + LED blink
        c.itemconfigure(self.glow, outline=_lerp_color(p["bg"], p["accent"],
                                                       0.35 + 0.35 * math.sin(t * 2.4)))
        c.itemconfigure(self.led, fill=p["good"] if (f // 8) % 2 == 0 else p["muted"])
        # scan line sweeps down the screen
        y = self.sy0 + ((f * 2) % (self.sy1 - self.sy0))
        c.coords(self.scan, self.sx0, y, self.sx1, y + 2)
        x0, y0, x1, y1 = self.sx0, self.sy0, self.sx1, self.sy1
        if self.scene == 1:                          # static
            for cell in self.cells:
                g = random.randint(40, 235)
                shade = f"#{g:02x}{g:02x}{g:02x}"
                if random.random() < 0.12:
                    shade = _lerp_color(shade, p["accent"], 0.6)
                c.itemconfigure(cell, fill=shade)
        elif self.scene == 2:                        # signal wave
            pts = []
            amp = 14 * (0.5 + 0.5 * math.sin(t * 1.6))
            for i in range(0, 89, 4):
                pts += [x0 + i, 52 + amp * math.sin(i / 7.0 - t * 7)
                        * math.sin(i / 88.0 * math.pi)]
            c.coords(self.wave, *pts)
        elif self.scene == 3:                        # play + equaliser
            grow = 1 + 0.08 * math.sin(t * 6)
            cx, cy = 71, 53
            c.coords(self.play, cx - 11 * grow, cy - 13 * grow, cx - 11 * grow,
                     cy + 13 * grow, cx + 11 * grow, cy)
            for i, bar in enumerate(self.eq):
                h = 4 + 9 * abs(math.sin(t * 5 + i * 0.9))
                bx = x0 + 6 + i * 10.5
                c.coords(bar, bx, y1 - 3 - h, bx + 6, y1 - 3)


class ThemedPanel:
    """UI shared by the main IPTV window and the Stalker window."""

    def build_panel(self, heading, subtitle, hint, extra_button=None, form=None,
                    input_height=9):
        self.stripe = tk.Frame(self, height=5)
        self.stripe.pack(fill="x")

        header = ttk.Frame(self, padding=(14, 10, 14, 0))
        header.pack(fill="x")
        self.logo = tk.Canvas(header, width=LOGO_W, height=LOGO_H,
                              highlightthickness=0, borderwidth=0)
        self.logo.pack(side="left")
        self.tv = AnimatedTV(header)
        self.tv.canvas.pack(side="right")
        title_box = ttk.Frame(header)
        title_box.pack(side="left", padx=(12, 0))
        ttk.Label(title_box, text=heading, style="Title.TLabel").pack(anchor="w")
        ttk.Label(title_box, text=subtitle, style="Muted.TLabel").pack(anchor="w")

        top = ttk.Frame(self, padding=(14, 10, 14, 6))
        top.pack(fill="x")
        ttk.Label(top, text=hint).pack(anchor="w")
        if form:  # optional extra input fields shown above the text box
            form(top)

        in_frame = ttk.Frame(top)
        in_frame.pack(fill="x", pady=(6, 8))
        self.input_box = tk.Text(in_frame, height=input_height, wrap="none",
                                 font=("Consolas", 10))
        in_scroll = ttk.Scrollbar(in_frame, command=self.input_box.yview)
        self.input_box.configure(yscrollcommand=in_scroll.set)
        self.input_box.pack(side="left", fill="x", expand=True)
        in_scroll.pack(side="right", fill="y")

        btns = ttk.Frame(top)
        btns.pack(fill="x")
        self.submit_btn = ttk.Button(btns, text="Submit", style="Accent.TButton",
                                     command=self.on_submit)
        self.submit_btn.pack(side="left")
        ttk.Button(btns, text="Clear", command=self.on_clear).pack(side="left", padx=8)
        self.theme_box = ttk.Combobox(btns, state="readonly", width=16,
                                      values=list(THEME_LABELS.values()))
        self.theme_box.pack(side="right")
        self.theme_box.bind("<<ComboboxSelected>>", self._on_theme_pick)
        ttk.Label(btns, text="Theme:", style="Muted.TLabel").pack(side="right", padx=(8, 6))
        if extra_button:  # one (text, command) pair, or a list of them
            pairs = [extra_button] if isinstance(extra_button, tuple) else extra_button
            for text, command in pairs:
                ttk.Button(btns, text=text, style="Purple.TButton",
                           command=command).pack(side="right", padx=8)
        self.status = ttk.Label(btns, text="", style="Muted.TLabel")
        self.status.pack(side="left", padx=10)

        # Header line of the results box: "Results" + loading message + progress bar
        head = ttk.Frame(self)
        ttk.Label(head, text="Results", style="ResultsHead.TLabel").pack(side="left")
        self.loading_lbl = ttk.Label(head, text="Results are loading, please wait...",
                                     style="Loading.TLabel")
        self.progress = ttk.Progressbar(head, length=150, mode="determinate")
        self.count_lbl = ttk.Label(head, text="", style="Loading.TLabel")
        self.stop_btn = ttk.Button(head, text="\u25a0 Stop", command=self.on_stop)
        self.stop_event = threading.Event()
        out_frame = ttk.LabelFrame(self, labelwidget=head, padding=8)
        out_frame.pack(fill="both", expand=True, padx=14, pady=(0, 14))
        self.output = tk.Text(out_frame, wrap="word", font=("Consolas", 10), state="disabled")
        out_scroll = ttk.Scrollbar(out_frame, command=self.output.yview)
        self.output.configure(yscrollcommand=out_scroll.set)
        out_scroll.pack(side="right", fill="y")
        self.output.pack(side="left", fill="both", expand=True)
        self._bind_context_menus()

    def restyle(self, p, theme_name):
        """Re-colour the plain tk widgets (Text boxes, stripe) and result tags."""
        self.configure(bg=p["bg"])
        self.stripe.configure(bg=p["accent"])
        draw_logo(self.logo, p)
        self.tv.draw(p)
        for box in (self.input_box, self.output):
            box.configure(
                bg=p["field"], fg=p["fg"], insertbackground=p["accent"],
                selectbackground=p["select"], selectforeground=p["fg"],
                relief="flat", borderwidth=0, padx=10, pady=8,
                highlightthickness=1, highlightbackground=p["border"],
                highlightcolor=p["accent"],
            )
        bold = ("Consolas", 10, "bold")
        out = self.output
        out.tag_configure("muted", foreground=p["muted"])
        out.tag_configure("link", foreground=p["fg"], font=bold)
        out.tag_configure("label", foreground=p["label"])
        out.tag_configure("value", foreground=p["fg"])
        out.tag_configure("good", foreground=p["good"])
        out.tag_configure("warn", foreground=p["warn"])
        out.tag_configure("bad", foreground=p["bad"])
        # Expired entries: red text with a red line drawn through it
        out.tag_configure("expired", foreground=p["expired"], overstrike=True,
                          overstrikefg=p["expired"])
        self.theme_box.set(THEME_LABELS[theme_name])
        try:  # recolour the already-created drop-down list as well
            pop = self.tk.call("ttk::combobox::PopdownWindow", str(self.theme_box))
            self.tk.call(f"{pop}.f.l", "configure", "-background", p["panel"],
                         "-foreground", p["fg"], "-selectbackground", p["accent"],
                         "-selectforeground", p["accent_fg"])
        except Exception:
            pass

    # ---- right-click menus (copy to clipboard) ----
    def _bind_context_menus(self):
        self.output.bind("<Button-3>", lambda e: self._popup_menu(e, self.output, False))
        self.input_box.bind("<Button-3>", lambda e: self._popup_menu(e, self.input_box, True))

    def _copy_text(self, text):
        self.clipboard_clear()
        self.clipboard_append(text)
        self.update()  # keep the text on the clipboard
        shown = text if len(text) <= 60 else text[:57] + "..."
        self.status.config(text=f"Copied: {shown}")

    def _popup_menu(self, event, widget, editable):
        widget.focus_set()
        pal = self.app.palette
        menu = tk.Menu(widget, tearoff=0, bg=pal["panel"], fg=pal["fg"],
                       activebackground=pal["accent"], activeforeground=pal["accent_fg"],
                       disabledforeground=pal["muted"], borderwidth=1, relief="flat",
                       font=("Segoe UI", 10))
        selected = ""
        if widget.tag_ranges("sel"):
            selected = widget.get("sel.first", "sel.last")
        # a link on the line that was right-clicked
        line = widget.get(f"@{event.x},{event.y} linestart", f"@{event.x},{event.y} lineend")
        link = first_url(line)

        if editable:
            menu.add_command(label="Cut", state="normal" if selected else "disabled",
                             command=lambda: widget.event_generate("<<Cut>>"))
        menu.add_command(
            label="Copy",
            state="normal" if selected else "disabled",
            command=lambda: self._copy_text(selected),
        )
        if editable:
            menu.add_command(label="Paste", command=lambda: widget.event_generate("<<Paste>>"))
        else:
            menu.add_command(
                label="Copy link" if link else "Copy link (right-click on a line with a link)",
                state="normal" if link else "disabled",
                command=lambda: self._copy_text(link),
            )
        menu.add_separator()
        menu.add_command(label="Select all",
                         command=lambda: widget.tag_add("sel", "1.0", "end-1c"))
        if not editable:
            menu.add_command(
                label="Copy all results",
                command=lambda: self._copy_text(widget.get("1.0", "end-1c")),
            )
        try:
            menu.tk_popup(event.x_root, event.y_root)
        finally:
            menu.grab_release()
        return "break"

    # ---- progress bar (kept in sync with the real number of finished checks) ----
    def progress_start(self, total):
        self.progress.configure(maximum=max(total, 1), value=0)
        self.count_lbl.config(text=f"0 / {total}")
        self.loading_lbl.pack(side="left", padx=(14, 8))
        self.progress.pack(side="left")
        self.count_lbl.pack(side="left", padx=(8, 0))
        self.stop_btn.config(state="normal", text="\u25a0 Stop")
        self.stop_btn.pack(side="left", padx=(12, 0))

    def on_stop(self):
        """Stop loading: keep what is finished, drop the rest."""
        self.stop_event.set()
        self.stop_btn.config(state="disabled", text="Stopping...")
        self.loading_lbl.config(text="Stopping, please wait...")

    def progress_update(self, done, total):
        self.progress.configure(value=done)
        self.count_lbl.config(text=f"{done} / {total}")

    def progress_done(self):
        for w in (self.loading_lbl, self.progress, self.count_lbl, self.stop_btn):
            w.pack_forget()
        self.loading_lbl.config(text="Results are loading, please wait...")

    def run_checks(self, items, func, workers):
        """Check every item in background threads, advancing the progress bar as each finishes."""
        total = len(items)
        self.progress_start(total)
        reset_host_memory()
        stop = self.stop_event = threading.Event()
        workers = max(workers, CHECK_WORKERS)
        order = interleave_by_host(items)

        def post(fn, *args):
            try:
                self.after(0, fn, *args)
            except Exception:  # window was closed while checking
                pass

        def work():
            results = [None] * total
            done = 0
            pool = ThreadPoolExecutor(max_workers=workers)
            futures = {pool.submit(func, items[i]): i for i in order}
            pending = set(futures)
            while pending and not stop.is_set():
                finished, pending = wait(pending, timeout=0.2, return_when=FIRST_COMPLETED)
                for fut in finished:
                    i = futures[fut]
                    try:
                        results[i] = fut.result()
                    except Exception as e:
                        it = items[i]
                        results[i] = {"link": str(it[1] if isinstance(it, tuple) and len(it) > 1
                                                   and it[0] in ("iptv", "stalker") else
                                                   it[0] if isinstance(it, tuple) else it),
                                      "ok": False, "expired": False,
                                      "error": f"{type(e).__name__}: {e}"}
                    done += 1
                    post(self.progress_update, done, total)
            if stop.is_set():
                # do not wait for requests already on the wire; their answers are dropped
                pool.shutdown(wait=False, cancel_futures=True)
                post(self.render_results, [r for r in results if r is not None], total)
            else:
                pool.shutdown()
                post(self.render_results, results)

        threading.Thread(target=work, daemon=True).start()

    # ---- reading the input (links, codes, page links) and starting the checks ----
    empty_msg = ("Nothing to check - no accounts were found in what you pasted "
                 "or in the pages it points to.")

    def keep_item(self, item):
        return True

    def on_submit(self):
        raw = self.input_box.get("1.0", "end")
        self._clear_output()
        if not raw.strip():
            self.status.config(text="No links found.")
            return
        self.submit_btn.config(state="disabled")
        self.status.config(text="Reading your input...")
        threading.Thread(target=self._gather, args=(raw,), daemon=True).start()

    def _gather(self, raw):
        """Background: read codes/pages, then hand the list of accounts to the checker."""
        def say(message):
            try:
                self.after(0, lambda: self.status.config(text=message))
            except Exception:
                pass
        try:
            plan = gather_items(raw, say)
        except Exception as e:
            plan = {"items": [], "note": "", "errors": [{
                "link": "Your input", "ok": False, "expired": False,
                "error": f"{type(e).__name__}: {e}"}]}
        try:
            self.after(0, self._start_checks, plan)
        except Exception:
            pass

    def _start_checks(self, plan):
        items, errors, note = plan["items"], plan["errors"], plan["note"]
        kept = [i for i in items if self.keep_item(i)]
        if len(kept) != len(items):
            skipped = f"{len(items) - len(kept)} other account(s) skipped (wrong kind for this window)"
            note = f"{note}, {skipped}" if note else skipped
        items = kept
        self.dup_note = note
        self._extra_results = errors
        if not items:
            if errors:
                self.render_results([])  # shows what could not be loaded
            else:
                self.status.config(text=self.empty_msg + (f" ({note})" if note else ""))
                self.submit_btn.config(state="normal")
            return
        if len(items) > BIG_SOURCE_LIMIT and not self._confirm_big(len(items)):
            self.status.config(text=f"Cancelled - {len(items)} accounts were found but not checked.")
            self.submit_btn.config(state="normal")
            return
        self.status.config(text=f"Checking {len(items)} account(s)...")
        self.run_checks(items, check_item, 8)

    def _confirm_big(self, count):
        """Popup: a very large source can take a long time. True = Proceed."""
        win = tk.Toplevel(self)
        win.title(f"IPTV Checker {APP_VERSION} - large source")
        win.resizable(False, False)
        win.transient(self.winfo_toplevel())
        answer = {"go": False}
        frame = ttk.Frame(win, padding=18)
        frame.pack(fill="both", expand=True)
        ttk.Label(frame, text="\u26a0  Large source", font=("Segoe UI", 13, "bold")).pack(anchor="w")
        ttk.Label(frame, justify="left", wraplength=380, text=(
            f"This source contains {count} accounts (more than {BIG_SOURCE_LIMIT}).\n\n"
            "Checking them all can take a long time and uses a lot of connections.\n"
            "Do you want to continue loading?")).pack(anchor="w", pady=(10, 14))
        row = ttk.Frame(frame)
        row.pack(anchor="e")

        def finish(go):
            answer["go"] = go
            win.destroy()

        ttk.Button(row, text="Cancel", command=lambda: finish(False)).pack(side="right")
        ttk.Button(row, text="Proceed", command=lambda: finish(True)).pack(side="right", padx=(0, 8))
        win.protocol("WM_DELETE_WINDOW", lambda: finish(False))
        win.update_idletasks()
        top = self.winfo_toplevel()
        x = top.winfo_rootx() + (top.winfo_width() - win.winfo_width()) // 2
        y = top.winfo_rooty() + (top.winfo_height() - win.winfo_height()) // 3
        win.geometry(f"+{max(x, 0)}+{max(y, 0)}")
        try:
            win.grab_set()
        except Exception:
            pass
        win.focus_set()
        self.wait_window(win)
        return answer["go"]


    # ---- shared actions ----
    def _on_theme_pick(self, _event=None):
        label = self.theme_box.get()
        for key, text in THEME_LABELS.items():
            if text == label:
                self.app.set_theme(key)
                break

    def _drop_preview_buttons(self):
        for b in getattr(self, "_preview_btns", []):
            try:
                b.destroy()
            except Exception:
                pass
        self._preview_btns = []

    def open_preview(self, result):
        old = getattr(self, "preview_win", None)
        if old is not None and old.winfo_exists():
            old.close()
        self.preview_win = PreviewWindow(self, result)

    @staticmethod
    def _can_preview(r):
        """Working accounts only: not an error, not expired, not banned."""
        return bool(r["ok"] and not r["expired"]
                    and str(r.get("status", "")).strip().lower() != "banned")

    def _add_preview_button(self, out, r, rank):
        """A small Preview button under every working result."""
        if not self._can_preview(r):
            return
        btn = ttk.Button(out, text="\u25b6 Preview", style="Preview.TButton", cursor="hand2",
                         command=lambda r=r: self.open_preview(r))
        self._preview_btns.append(btn)
        out.insert("end", "    ")
        out.window_create("end", window=btn, pady=3)
        out.insert("end", "\n")

    def _clear_output(self):
        self._drop_preview_buttons()
        self.output.configure(state="normal")
        self.output.delete("1.0", "end")
        self.output.configure(state="disabled")

    def on_clear(self):
        self.input_box.delete("1.0", "end")
        self._clear_output()
        self.status.config(text="")

    @staticmethod
    def _fields(r):
        """(label, value, colour-tag) rows shown for a successful result."""
        rows = []
        if r.get("mac"):
            rows.append(("MAC address", r["mac"], "value"))
        if r.get("status"):
            ok = str(r["status"]).strip().lower() == "active"
            rows.append(("Status", r["status"], "good" if ok else "warn"))
        exp = r.get("exp_dt")
        soon = exp is not None and exp < datetime.now() + timedelta(days=7)
        rows.append(("Expires", r["expiration"], "warn" if soon else "value"))
        try:
            full = int(r["max_conn"]) > 0 and int(r["active_conn"]) >= int(r["max_conn"])
        except (TypeError, ValueError):
            full = False
        rows.append(("Connections allowed", r["max_conn"], "value"))
        active_tag = "warn" if full else ("good" if str(r["active_conn"]).isdigit() else "value")
        rows.append(("Currently connected", r["active_conn"], active_tag))
        return rows

    def render_results(self, results, stopped_of=None):
        results = list(results) + list(getattr(self, "_extra_results", []))
        self._extra_results = []
        # Most connections first, then farthest-out expiration date first
        results = sort_results(results)
        out = self.output
        self._drop_preview_buttons()
        out.configure(state="normal")
        out.delete("1.0", "end")
        now = datetime.now().strftime("%B %d, %Y %I:%M %p")
        out.insert("end", f"Checked on {now}\n", "muted")
        if any(self._can_preview(r) for r in results):
            out.insert("end", "Use the \u25b6 Preview button under a working result "
                              "to test-play a channel.\n", "muted")
        out.insert("end", "\n")

        expired_count = 0
        banned_count = 0
        for i, r in enumerate(results, 1):
            head = f"#{i}  {r['link']}\n"
            banned = r["ok"] and str(r.get("status", "")).strip().lower() == "banned"
            if r["ok"] and (r["expired"] or banned):
                # expired or banned: red text with a red line through it
                expired_count += 1 if r["expired"] else 0
                banned_count += 1 if banned else 0
                out.insert("end", head, "expired")
                self._add_preview_button(out, r, i)
                for label, value, _tag in self._fields(r):
                    out.insert("end", f"    {label + ':':<22}{value}\n", "expired")
            elif r["ok"]:
                out.insert("end", head, "link")
                self._add_preview_button(out, r, i)
                for label, value, tag in self._fields(r):
                    out.insert("end", f"    {label + ':':<22}", "label")
                    out.insert("end", f"{value}\n", tag)
            else:
                out.insert("end", head, "link")
                out.insert("end", f"    ERROR: {r['error']}\n", "bad")
            out.insert("end", "\n" + "─" * 60 + "\n\n", "muted")

        out.configure(state="disabled")
        self.progress_done()
        if stopped_of is not None:
            summary = (f"Stopped. {len(results)} of {stopped_of} checked "
                       f"(the rest were not loaded), {expired_count} expired")
        else:
            summary = f"Done. {len(results)} checked, {expired_count} expired"
        if banned_count:
            summary += f", {banned_count} banned"
        note = getattr(self, "dup_note", "")
        self.status.config(text=summary + "." + (f" ({note})" if note else ""))
        self.submit_btn.config(state="normal")


class StalkerWindow(tk.Toplevel, ThemedPanel):
    """Second window: portal link + MAC address entries."""

    def __init__(self, master):
        super().__init__(master)
        self.app = master
        self.title(f"IPTV Checker {APP_VERSION} - Stalker (MAC)")
        self.geometry("900x780")
        self.minsize(700, 500)
        self.build_panel(
            "Stalker Portal Checker",
            "Check portals that need a MAC address",
            "Paste a portal link with its MAC address (on one line, or as 'Portal : ...' and\n"
            "'MAC Addr : ...' lines) - or a code / page link and everything found there is checked.\n"
            "Example:  http://example.com/c/  00:1A:79:AB:CD:EF",
        )
        self.restyle(master.palette, master.theme_name)

    empty_msg = "Nothing to check - no portal link with a MAC address was found."

    def keep_item(self, item):
        return item[0] == "stalker"


# ======================================================================
#  Xtream login (server URL + username + password) support
# ======================================================================

def first_url(text):
    """First http(s) link found in a piece of text, or '' if there is none."""
    m = URL_RE.search(text or "")
    return m.group(0).rstrip(",;|") if m else ""


def normalize_server_url(url):
    """'host:8080', 'http://host:8080/c/' ... -> 'http://host:8080'"""
    url = url.strip()
    if not re.match(r"^https?://", url, re.IGNORECASE):
        url = "http://" + url
    parsed = urlparse(url)
    if not parsed.netloc or " " in parsed.netloc:
        raise ValueError("Server URL is not valid")
    return f"{parsed.scheme.lower()}://{parsed.netloc}"


def build_xtream_link(url, user, pwd):
    """Turn a server URL + login into a standard playlist link the checker understands."""
    query = urlencode({"username": user, "password": pwd, "type": "m3u_plus", "output": "ts"})
    return f"{normalize_server_url(url)}/get.php?{query}"


def parse_xtream_input(raw_text):
    """
    One account per line:  server-url  username  password
    (a complete get.php link that already contains username/password also works).
    Returns a list of (link, error) tuples.
    """
    entries, seen = [], set()
    for line in raw_text.splitlines():
        line = line.strip()
        if not line:
            continue
        try:
            if URL_RE.fullmatch(line) and "username=" in line.lower():
                link = line
            else:
                parts = re.split(r"\s+\|\s+|\s+", line, maxsplit=2)
                if len(parts) < 3:
                    raise ValueError("Line needs a server URL, username and password")
                link = build_xtream_link(parts[0], parts[1], parts[2])
        except ValueError as e:
            entries.append((line, str(e)))
            continue
        if link not in seen:
            seen.add(link)
            entries.append((link, None))
    return entries


class XtreamWindow(tk.Toplevel, ThemedPanel):
    """Third window: type in an Xtream server URL, username and password."""

    def __init__(self, master):
        super().__init__(master)
        self.app = master
        self.title(f"IPTV Checker {APP_VERSION} - Xtream Login")
        self.geometry("900x820")
        self.minsize(760, 560)
        self.url_var = tk.StringVar()
        self.user_var = tk.StringVar()
        self.pwd_var = tk.StringVar()
        self.show_var = tk.BooleanVar(value=False)
        self.build_panel(
            "Xtream Login Checker",
            "Check an account by server URL, username and password",
            "Fill in the three boxes and click Add to list (add as many accounts as you like),\n"
            "then click Submit. Each line below is one account:  server-url  username  password",
            form=self._build_form,
            input_height=6,
        )
        self.restyle(master.palette, master.theme_name)

    def _build_form(self, parent):
        form = ttk.Frame(parent)
        form.pack(fill="x", pady=(8, 0))
        form.columnconfigure(0, weight=3)
        form.columnconfigure(1, weight=2)
        form.columnconfigure(2, weight=2)
        for col, text in enumerate(("Server URL", "Username", "Password")):
            ttk.Label(form, text=text, style="Muted.TLabel").grid(
                row=0, column=col, sticky="w", padx=(0, 8))
        self.url_entry = ttk.Entry(form, textvariable=self.url_var, font=("Consolas", 10))
        self.user_entry = ttk.Entry(form, textvariable=self.user_var, font=("Consolas", 10))
        self.pwd_entry = ttk.Entry(form, textvariable=self.pwd_var, show="\u2022",
                                   font=("Consolas", 10))
        self.url_entry.grid(row=1, column=0, sticky="ew", padx=(0, 8))
        self.user_entry.grid(row=1, column=1, sticky="ew", padx=(0, 8))
        self.pwd_entry.grid(row=1, column=2, sticky="ew", padx=(0, 8))
        ttk.Button(form, text="Add to list", style="Purple.TButton",
                   command=self.add_account).grid(row=1, column=3)
        ttk.Checkbutton(form, text="Show password", variable=self.show_var,
                        command=self._toggle_password).grid(
            row=2, column=2, sticky="w", pady=(4, 0))
        ttk.Label(form, text="Example server URL:  http://example.com:8080",
                  style="Muted.TLabel").grid(row=2, column=0, columnspan=2,
                                             sticky="w", pady=(4, 0))
        for entry in (self.url_entry, self.user_entry, self.pwd_entry):
            entry.bind("<Return>", self.add_account)

    def _toggle_password(self):
        self.pwd_entry.configure(show="" if self.show_var.get() else "\u2022")

    def add_account(self, _event=None):
        """Move the three boxes into the list below. Returns True when it was added."""
        url = self.url_var.get().strip()
        user = self.user_var.get().strip()
        pwd = self.pwd_var.get()
        if not (url and user and pwd):
            self.status.config(text="Fill in the server URL, username and password first.")
            return False
        if re.search(r"\s", user):
            self.status.config(text="The username can't contain spaces.")
            return False
        try:
            server = normalize_server_url(url)
        except ValueError as e:
            self.status.config(text=str(e) + ".")
            return False
        text = self.input_box.get("1.0", "end-1c")
        if text and not text.endswith("\n"):
            self.input_box.insert("end", "\n")
        self.input_box.insert("end", f"{server}  {user}  {pwd}\n")
        count = len(parse_xtream_input(self.input_box.get("1.0", "end")))
        self.status.config(text=f"Added. {count} account(s) in the list.")
        # keep the server URL (accounts often share one), clear the login boxes
        self.user_var.set("")
        self.pwd_var.set("")
        self.user_entry.focus_set()
        return True

    def on_clear(self):
        ThemedPanel.on_clear(self)
        self.url_var.set("")
        self.user_var.set("")
        self.pwd_var.set("")

    def on_submit(self):
        # boxes completely filled in? add them to the list automatically
        if self.url_var.get().strip() and self.user_var.get().strip() and self.pwd_var.get():
            if not self.add_account():
                return
        entries = parse_xtream_input(self.input_box.get("1.0", "end"))
        bad = [e for e in entries if e[1]]
        good, removed = dedupe_links([e[0] for e in entries if not e[1]])
        entries = bad + [(link, None) for link in good]
        self.dup_note = f"{removed} duplicate account(s) removed" if removed else ""
        self._clear_output()
        if not entries:
            self.status.config(
                text="Nothing to check - enter a server URL, username and password.")
            return
        self.submit_btn.config(state="disabled")
        self.status.config(text=f"Checking {len(entries)} account(s)...")
        self.run_checks(entries, self._check_entry, 8)

    @staticmethod
    def _check_entry(entry):
        link, err = entry
        if err:
            return {"link": link, "ok": False, "expired": False, "error": err}
        return check_link(link)


# ======================================================================
#  Stream preview: plays a channel from a result in a small window
# ======================================================================

PREVIEW_W, PREVIEW_H = 480, 270
MAX_CATEGORIES = 2      # only two Live TV categories are loaded
BIG_SOURCE_LIMIT = 250   # more accounts than this -> ask before checking

# category names that start with EN, USA, US, AM or United States (a | may follow, e.g. "US| NEWS" or "|AM| NEWS")
CATEGORY_RE = re.compile(r"^[\s|]*(?:EN|USA|US|AM|United\s+States)(?![A-Za-z0-9])", re.IGNORECASE)
MAX_AUTO_TRIES = 5      # channels tried in a row when one does not play
_cv2 = None


def load_cv2():
    """Return the OpenCV module (it decodes the video), or None if it isn't installed."""
    global _cv2
    if _cv2 is None:
        silence_native_stderr()
        # FFmpeg prints harmless decoder warnings for live streams (damaged or half-received
        # pictures). Ask it to stay quiet - this must be set before OpenCV is loaded.
        os.environ.setdefault("OPENCV_LOG_LEVEL", "SILENT")
        os.environ.setdefault("OPENCV_FFMPEG_LOGLEVEL", "-8")   # AV_LOG_QUIET
        try:
            import cv2
            _cv2 = cv2
            try:
                cv2.setLogLevel(0)
            except Exception:
                try:
                    cv2.utils.logging.setLogLevel(cv2.utils.logging.LOG_LEVEL_SILENT)
                except Exception:
                    pass
        except Exception:
            return None
    return _cv2


_native_quiet = False


def silence_native_stderr():
    """The video decoder (C code) writes warnings straight to the console, e.g. 'non-existing
    PPS 0 referenced'. They are harmless but endless. Point the C-level stderr at nothing; the
    program's own error messages keep going to the console."""
    global _native_quiet
    if _native_quiet:
        return
    _native_quiet = True
    try:
        sys.stderr.flush()
        saved = os.dup(2)
        sys.stderr = os.fdopen(saved, "w", buffering=1, encoding="utf-8", errors="replace")
        os.dup2(os.open(os.devnull, os.O_WRONLY), 2)
    except Exception:       # no console (windowed program): nothing to silence
        pass


_av = None
SOUND_RATE = 48000          # all sound is converted to 48 kHz, 16-bit, stereo
DEFAULT_VOLUME = 0.5        # 50 percent


def load_av():
    """Return PyAV (it decodes video AND sound in one connection), or None if not installed."""
    global _av
    if _av is None:
        silence_native_stderr()
        try:
            import av
            _av = av
            try:
                av.logging.set_level(av.logging.PANIC)   # no decoder chatter in the console
            except Exception:
                pass
        except Exception:
            return None
    return _av


def sound_possible():
    """Sound goes out through Windows' own audio (waveOut) - nothing else to install."""
    return sys.platform == "win32"


class WaveOut:
    """Plays 16-bit stereo sound through Windows' built-in waveOut (via ctypes, no extras).
    Eight small buffers are queued one after another, so write() simply waits for a free one."""

    BUFFERS, BUF_BYTES = 8, 48000 * 4 // 10          # 8 buffers of 0.1 second each

    def __init__(self, rate=SOUND_RATE, winmm=None):
        import ctypes
        from ctypes import wintypes
        self.ct = ctypes
        self.winmm = winmm or ctypes.windll.winmm

        class WAVEFORMATEX(ctypes.Structure):
            _fields_ = [("wFormatTag", wintypes.WORD), ("nChannels", wintypes.WORD),
                        ("nSamplesPerSec", wintypes.DWORD), ("nAvgBytesPerSec", wintypes.DWORD),
                        ("nBlockAlign", wintypes.WORD), ("wBitsPerSample", wintypes.WORD),
                        ("cbSize", wintypes.WORD)]

        class WAVEHDR(ctypes.Structure):
            _fields_ = [("lpData", ctypes.c_void_p), ("dwBufferLength", wintypes.DWORD),
                        ("dwBytesRecorded", wintypes.DWORD), ("dwUser", ctypes.c_size_t),
                        ("dwFlags", wintypes.DWORD), ("dwLoops", wintypes.DWORD),
                        ("lpNext", ctypes.c_void_p), ("reserved", ctypes.c_size_t)]

        self.hdr_type = WAVEHDR
        fmt = WAVEFORMATEX(1, 2, rate, rate * 4, 4, 16, 0)
        self.handle = ctypes.c_void_p()
        self._call("waveOutOpen", ctypes.byref(self.handle), 0xFFFFFFFF, ctypes.byref(fmt),
                   0, 0, 0)
        self.bufs = [ctypes.create_string_buffer(self.BUF_BYTES) for _ in range(self.BUFFERS)]
        self.hdrs = []
        for b in self.bufs:
            h = WAVEHDR()
            h.lpData = ctypes.cast(b, ctypes.c_void_p)
            h.dwBufferLength = self.BUF_BYTES
            self._call("waveOutPrepareHeader", self.handle, ctypes.byref(h), ctypes.sizeof(h))
            self.hdrs.append(h)
        self.next = 0
        self.open = True

    def _call(self, name, *args):
        result = getattr(self.winmm, name)(*args)
        if result:
            raise OSError(f"{name} failed (error {result})")

    def write(self, data, stop):
        """Queue sound bytes; waits (up to a second per piece) while all buffers are playing."""
        for start in range(0, len(data), self.BUF_BYTES):
            piece = data[start:start + self.BUF_BYTES]
            h = self.hdrs[self.next]
            waited = 0.0
            while self.open and (h.dwFlags & 0x10) and not (h.dwFlags & 1):  # queued, not done
                if stop.is_set() or waited > 1.0:
                    return
                time.sleep(0.01)
                waited += 0.01
            if not self.open:
                return
            self.ct.memmove(self.bufs[self.next], piece, len(piece))
            h.dwBufferLength = len(piece)
            self._call("waveOutWrite", self.handle, self.ct.byref(h), self.ct.sizeof(h))
            self.next = (self.next + 1) % self.BUFFERS

    def close(self):
        if not self.open:
            return
        self.open = False
        try:
            self.winmm.waveOutReset(self.handle)
            for h in self.hdrs:
                self.winmm.waveOutUnprepareHeader(self.handle, self.ct.byref(h),
                                                  self.ct.sizeof(h))
            self.winmm.waveOutClose(self.handle)
        except Exception:
            pass


def apply_volume(data, volume):
    """Scale 16-bit sound bytes by volume (0.0 - 1.0)."""
    if volume >= 0.999:
        return data
    import numpy as np
    samples = np.frombuffer(data, dtype=np.int16)
    return (samples * float(volume)).astype(np.int16).tobytes()


class StreamOpenError(Exception):
    """The stream could not be opened (offline, blocked, login refused)."""


def describe_result(r):
    """Short description of a result for the preview window (never shows the password)."""
    if r.get("mac"):
        return f"{r['link']}   ({r['mac']})"
    try:
        base, user, _pwd = parse_credentials(r["link"])
        return f"{urlparse(base).netloc}   -   username: {user}"
    except Exception:
        return r["link"]


def _extinf_name(line):
    """Channel name from '#EXTINF:-1 tvg-id="x" group-title="y",Name, HD' (names may hold commas)."""
    tail = line[line.rfind('"') + 1:]  # skip the quoted attributes, which can contain commas
    return (tail.split(",", 1)[1] if "," in tail else "").strip() or "Channel"


def fetch_playlist_channels(link, limit=400, max_bytes=40_000_000):
    """
    Read an M3U playlist link -> ([(channel name, stream url), ...], categories text).
    Only LIVE TV channels are used, and only the first two categories whose name starts
    with EN, US, USA, AM or United States. Reading stops as soon as both are finished. If the playlist has no
    such category, the first two live categories are used instead and the text says so.
    """
    last = "the server returned no channel list"
    for ua in USER_AGENTS:
        try:
            req = Request(link, headers={"User-Agent": ua, "Accept": "*/*"})
            picked, picked_groups = [], []   # EN / US / USA live channels
            first, first_groups = [], []     # fallback: first live categories of any name
            name = group = None
            read = 0
            with urlopen(req, timeout=25) as resp:
                for raw in resp:  # line by line, so a huge playlist is never downloaded whole
                    read += len(raw)
                    if read > max_bytes:
                        break
                    line = raw.decode("utf-8", errors="replace").strip()
                    if line.startswith("#EXTINF"):
                        m = re.search(r'group-title="([^"]*)"', line, re.IGNORECASE)
                        group = m.group(1).strip() if m else ""
                        name = _extinf_name(line)
                    elif line.lower().startswith(("http://", "https://")):
                        url, grp = line, group or ""
                        nm = name or url.rsplit("/", 1)[-1]
                        name = group = None
                        if "/movie/" in url or "/series/" in url:
                            continue  # Live TV only
                        if grp in first_groups or len(first_groups) < MAX_CATEGORIES:
                            if grp not in first_groups:
                                first_groups.append(grp)
                            if len(first) < limit:
                                first.append((nm, url))
                        if CATEGORY_RE.match(grp):
                            if grp not in picked_groups:
                                if len(picked_groups) >= MAX_CATEGORIES:
                                    break  # a third EN/US/USA category starts: done
                                picked_groups.append(grp)
                            if len(picked) < limit:
                                picked.append((nm, url))
                        elif len(picked_groups) >= MAX_CATEGORIES:
                            break  # both wanted categories are finished
            if picked:
                return picked, "Categories: " + ", ".join(picked_groups)
            if first:
                return first, ("No Live TV category starting with EN, US, USA, AM or United States was found, "
                               "so the first live categories are shown: "
                               + ", ".join(g or "(none)" for g in first_groups))
        except Exception as e:
            last = f"{type(e).__name__}: {e}"
    raise ValueError(last)


class PortalError(ValueError):
    """A Stalker portal problem; the step-by-step details are kept in the log."""


def _snippet(value, n=160):
    return " ".join(str(value).split())[:n]


def _hide_query(url):
    """Stream addresses carry a private token after the ? - never show it."""
    return url.split("?", 1)[0] + ("?..." if "?" in url else "")


def _channel_list(js):
    """Channels from a portal answer: they can sit in js, in js.data, as a list or a dict."""
    data = js if isinstance(js, list) else _as_dict(js).get("data")
    if isinstance(data, dict):
        data = list(data.values())
    return [c for c in (data or []) if isinstance(c, dict) and c.get("cmd")]


def stalker_open(portal_url, mac, log=None):
    """Handshake + profile with a Stalker portal -> (endpoint, token)."""
    log = [] if log is None else log
    token = endpoint = None
    for ep in stalker_endpoints(portal_url):
        try:
            data = _stalker_get(
                ep, {"type": "stb", "action": "handshake", "token": "", "JsHttpRequest": "1-xml"},
                mac, portal_url)
            tok = _as_dict(data.get("js") if isinstance(data, dict) else None).get("token")
            if tok:
                token, endpoint = tok, ep
                log.append(f"handshake OK at {ep}")
                break
            log.append(f"handshake at {ep}: no token in the answer: {_snippet(data)}")
        except Exception as e:
            log.append(f"handshake at {ep}: {type(e).__name__}: {e}")
    if not token:
        raise PortalError("The portal would not start a session (handshake failed).")
    try:  # some portals need get_profile before they list channels
        _stalker_get(endpoint, {
            "type": "stb", "action": "get_profile", "hd": "1", "ver": "", "num_banks": "2",
            "stb_type": "MAG250", "client_type": "STB", "image_version": "218",
            "video_out": "hdmi", "auth_second_step": "1", "hw_version": "1.7-BD-00",
            "not_valid_token": "0", "api_signature": "262", "JsHttpRequest": "1-xml",
        }, mac, portal_url, token)
        log.append("get_profile OK")
    except Exception as e:
        log.append(f"get_profile failed ({type(e).__name__}: {e}) - continuing")
    return endpoint, token


def stalker_channels(portal_url, mac, limit=400, log=None):
    """-> ([(channel name, portal command), ...], (endpoint, token), categories text)"""
    log = [] if log is None else log
    endpoint, token = stalker_open(portal_url, mac, log)

    def call(params, timeout=60):
        return _stalker_get(endpoint, dict(params, JsHttpRequest="1-xml"),
                            mac, portal_url, token, timeout)

    genres = []  # [(id, title)]
    try:
        gjs = call({"type": "itv", "action": "get_genres"}).get("js")
        glist = gjs if isinstance(gjs, list) else (_as_dict(gjs).get("data") or [])
        genres = [(str(g.get("id")), str(g.get("title") or ""))
                  for g in glist if isinstance(g, dict)]
        log.append(f"get_genres: {len(genres)} categories")
    except Exception as e:
        log.append(f"get_genres: {type(e).__name__}: {e}")
    wanted = [g for g in genres if CATEGORY_RE.match(g[1])][:MAX_CATEGORIES]

    raw = []
    try:  # first way: the whole channel list in one answer
        resp = call({"type": "itv", "action": "get_all_channels"}, 120)
        raw = _channel_list(resp.get("js") if isinstance(resp, dict) else None)
        log.append(f"get_all_channels: {len(raw)} channels"
                   + ("" if raw else f" - the answer was: {_snippet(resp)}"))
    except Exception as e:
        log.append(f"get_all_channels: {type(e).__name__}: {e}")

    note = "Could not read this portal's categories, so all channels are shown."
    if raw and genres:
        ids = {w[0] for w in wanted}
        picked = [c for c in raw if str(c.get("tv_genre_id")) in ids]
        if picked:
            raw, note = picked, "Categories: " + ", ".join(w[1] for w in wanted)
        else:
            note = ("No category starting with EN, US, USA, AM or United States was found, "
                    "so the first channels are shown.")

    if not raw:  # second way: ask category by category, page by page
        todo = wanted or [g for g in genres if g[0] not in ("", "*", "0", "None")][:MAX_CATEGORIES]
        for gid, title in todo:
            for page in range(1, 4):
                try:
                    resp = call({"type": "itv", "action": "get_ordered_list", "genre": gid,
                                 "force_ch_link_check": "", "fav": "0", "sortby": "number",
                                 "hd": "0", "p": str(page)})
                except Exception as e:
                    log.append(f"get_ordered_list '{title}' page {page}: {type(e).__name__}: {e}")
                    break
                js = resp.get("js") if isinstance(resp, dict) else None
                items = _channel_list(js)
                log.append(f"get_ordered_list '{title}' page {page}: {len(items)} channels")
                raw += items
                try:
                    total = int(_as_dict(js).get("total_items") or 0)
                    per = int(_as_dict(js).get("max_page_items") or 0)
                except (TypeError, ValueError):
                    total = per = 0
                if not items or len(raw) >= limit or (total and per and page * per >= total):
                    break
        if raw:
            note = ("Categories: " + ", ".join(w[1] for w in wanted)) if wanted else \
                "No category starting with EN, US, USA, AM or United States was found, so the first ones are shown."
    if not raw:
        raise PortalError("The portal gave no channel list (click 'Copy details').")
    chans = [(str(c.get("name") or "Channel"), str(c["cmd"])) for c in raw]
    return chans[:limit], (endpoint, token), note


def stalker_stream_url(portal_url, mac, endpoint, token, cmd, log=None):
    """Ask the portal for the real stream address of a channel command."""
    resolved, problem = "", ""
    try:
        resp = _stalker_get(endpoint, {
            "type": "itv", "action": "create_link", "cmd": cmd, "series": "",
            "forced_storage": "undefined", "disable_ad": "0", "download": "0",
            "JsHttpRequest": "1-xml"}, mac, portal_url, token)
        resolved = str(_as_dict(resp.get("js") if isinstance(resp, dict) else None).get("cmd") or "")
        if not resolved:
            problem = f"create_link gave no address: {_snippet(resp)}"
    except Exception as e:
        problem = f"create_link: {type(e).__name__}: {e}"
    address = ""
    for part in reversed((resolved or cmd).split()):
        if part.lower().startswith(("http://", "https://")):
            address = part
            break
    internal = bool(re.match(r"https?://(?:localhost|127\.0\.0\.1)", address, re.IGNORECASE))
    if log is not None:
        if problem:
            log.append(problem)
        elif internal:
            log.append(f"create_link returned only an internal address: {_hide_query(address)}")
        else:
            log.append(f"create_link OK: {_hide_query(address)}")
    if not address:
        raise PortalError("The portal did not give a stream address"
                          + (f" ({problem})." if problem else "."))
    if internal:
        raise PortalError("The portal would not create a play link for this channel "
                          + (f"({problem})." if problem else "(it only gave its internal address)."))
    return address


class StreamPlayer:
    """Decodes a stream in a background thread. Holds the newest picture; never touches Tk."""

    def __init__(self):
        self.gen = 0
        self.stop_event = threading.Event()
        self.frame = None            # newest picture as PPM bytes
        self.frame_no = 0
        self.state = ("", "muted")   # (message, colour name)
        self.failure = None          # set when the current channel could not be played
        self.note = ""               # text added to every message (e.g. how many were skipped)
        self.log = None              # list that collects details for "Copy details"
        self.volume = DEFAULT_VOLUME  # 0.0 - 1.0, can be changed while playing
        self.has_sound = False
        self.sound_note = ""         # why this channel is silent (shown in the status line)

    def halt(self):
        self.stop_event.set()
        self.gen += 1
        self.failure = None

    def play(self, name, resolve, note="", uas=None):
        """resolve() returns the stream url (it runs in the background thread)."""
        self.halt()
        self.stop_event = threading.Event()
        self.frame = None
        self.note = note
        self.state = (f"Opening {name} ...{note}", "warn")
        threading.Thread(target=self._worker, daemon=True,
                         args=(self.gen, self.stop_event, name, resolve, uas or [USER_AGENTS[0]])
                         ).start()

    def _set(self, gen, text, colour):
        if gen == self.gen:
            self.state = (text + self.note, colour)
            if colour == "bad":
                self.failure = text

    def _open_capture(self, cv2, url, ua):
        os.environ["OPENCV_FFMPEG_CAPTURE_OPTIONS"] = "user_agent;" + ua + "|timeout;10000000"
        try:
            return cv2.VideoCapture(url, cv2.CAP_FFMPEG, [
                cv2.CAP_PROP_OPEN_TIMEOUT_MSEC, 10000,
                cv2.CAP_PROP_READ_TIMEOUT_MSEC, 10000])
        except Exception:  # older OpenCV without the timeout parameters
            return cv2.VideoCapture(url, cv2.CAP_FFMPEG)

    def _worker(self, gen, stop, name, resolve, uas):
        cv2 = load_cv2()
        cap = None
        av = load_av() if sound_possible() else None
        if not sound_possible():
            self.sound_note = ", silent: sound works on Windows only"
        elif av is None:
            self.sound_note = ", silent: click 'Install sound component'"
        else:
            self.sound_note = ""
        if self.log is not None:
            self.log.append("player: " + ("PyAV (picture + sound)" if av is not None
                                          else "OpenCV (picture only)" + self.sound_note))
        try:
            url = resolve()
            if self.log is not None:
                self.log.append(f"play '{name}': {_hide_query(url)}")
            problem = ""
            for i, ua in enumerate(uas):
                if av is not None:
                    try:
                        n = self._play_av(gen, stop, name, url, ua, av)
                        if n > 0 or stop.is_set():
                            return
                        problem = "Connected, but no video arrived"
                    except StreamOpenError as e:
                        problem = "The stream would not open (offline, blocked or login refused)"
                        if self.log is not None:
                            self.log.append(f"  sound player could not open: {e}")
                    except Exception as e:      # a problem in the sound player itself
                        if self.log is not None:
                            self.log.append(f"  sound player failed ({type(e).__name__}: {e}); "
                                            "using the silent player")
                        self.sound_note = f", silent: sound player failed ({type(e).__name__}: {e})"[:120]
                        av = None
                    if av is not None:
                        if self.log is not None:
                            self.log.append(f"  attempt {i + 1} ({ua[:28]}...): {problem}")
                        if i < len(uas) - 1 and not stop.is_set():
                            self._set(gen, f"Retrying {name} with another player name ...", "warn")
                        continue
                cap = self._open_capture(cv2, url, ua)
                if cap.isOpened():
                    n = self._read_frames(gen, stop, name, cap, cv2)
                    if n > 0 or stop.is_set():
                        return
                    problem = "Connected, but no video arrived"
                else:
                    problem = "The stream would not open (offline, blocked or login refused)"
                cap.release()
                cap = None
                if self.log is not None:
                    self.log.append(f"  attempt {i + 1} ({ua[:28]}...): {problem}")
                if i < len(uas) - 1 and not stop.is_set():
                    self._set(gen, f"Retrying {name} with another player name ...", "warn")
            raise ValueError(problem)
        except Exception as e:
            self._set(gen, f"\u2718 {e}", "bad")
        finally:
            if cap is not None:
                try:
                    cap.release()
                except Exception:
                    pass

    def _play_av(self, gen, stop, name, url, ua, av):
        """Picture + sound from one connection. Returns how many pictures arrived."""
        import queue
        try:
            container = av.open(url, options={"user_agent": ua}, timeout=(10.0, 10.0))
        except Exception as e:
            raise StreamOpenError(f"{type(e).__name__}: {e}") from None
        out = audio_q = audio_thread = None
        done = threading.Event()                 # set when this play ends (stops the sound thread)
        n = chunks = 0
        sound_problem = ""
        try:
            vstream = next(iter(container.streams.video), None)
            if vstream is None:
                raise StreamOpenError("no video in this stream")
            try:
                vstream.thread_type = "AUTO"
            except Exception:
                pass
            streams = [vstream]
            astream = next(iter(container.streams.audio), None)
            resampler = None
            if astream is not None:
                try:
                    out = WaveOut()
                    resampler = av.AudioResampler(format="s16", layout="stereo", rate=SOUND_RATE)
                    streams.append(astream)
                    audio_q = queue.Queue(maxsize=60)

                    def pump():
                        while not stop.is_set() and not done.is_set():
                            try:
                                data = audio_q.get(timeout=0.2)
                            except queue.Empty:
                                continue
                            try:
                                out.write(apply_volume(data, self.volume), stop)
                            except Exception:
                                return
                    audio_thread = threading.Thread(target=pump, daemon=True)
                    audio_thread.start()
                except Exception as e:           # no sound device: carry on with the picture
                    why = f"{type(e).__name__}: {e}"
                    sound_problem = f", silent: {why}"[:120]
                    if self.log is not None:
                        self.log.append(f"  no sound: {why}")
                    if out is not None:
                        out.close()
                    out = audio_q = resampler = None
                    streams = [vstream]
            self._set(gen, f"Buffering {name} ...", "warn")
            t0 = w0 = None
            good, size = False, ""
            for packet in container.demux(*streams):
                if stop.is_set():
                    break
                try:
                    frames = packet.decode()
                except Exception:
                    continue                      # damaged piece: skip it
                for frame in frames:
                    if stop.is_set():
                        break
                    ftime = getattr(frame, "time", None)
                    if isinstance(frame, av.VideoFrame):
                        n += 1
                        w, h = frame.width, frame.height
                        size = f"{w}x{h}"
                        scale = min(PREVIEW_W / w, PREVIEW_H / h)
                        nw, nh = max(2, int(w * scale) // 2 * 2), max(2, int(h * scale) // 2 * 2)
                        arr = frame.reformat(width=nw, height=nh, format="rgb24").to_ndarray()
                        if gen == self.gen:
                            self.frame = b"P6 %d %d 255\n" % (nw, nh) + arr.tobytes()
                            self.frame_no += 1
                        if n == 25:
                            good = True
                            self.has_sound = chunks > 0
                            if chunks:
                                tail = ", with sound"
                            elif astream is None:
                                tail = ", silent: this channel has no sound track"
                            else:
                                tail = sound_problem or ", silent: no sound decoded yet"
                            self._set(gen, f"\u2714 Plays fine: {name}  ({size}{tail})", "good")
                        if ftime is not None:         # keep to the stream's own speed
                            now = time.perf_counter()
                            if t0 is None:
                                t0, w0 = ftime, now
                            delay = w0 + (ftime - t0) - now
                            if delay > 0:
                                stop.wait(min(delay, 0.5))
                            elif delay < -1.0:
                                t0, w0 = ftime, now
                    elif resampler is not None:
                        try:
                            pieces = resampler.resample(frame)
                        except Exception as e:     # odd sound frame: skip it, keep going
                            if not sound_problem:
                                sound_problem = f", silent: bad sound data ({type(e).__name__})"
                                if self.log is not None:
                                    self.log.append(f"  sound frame error: {type(e).__name__}: {e}")
                            try:
                                resampler = av.AudioResampler(format="s16", layout="stereo",
                                                              rate=SOUND_RATE)
                            except Exception:
                                resampler = None
                            continue
                        if pieces is None:
                            continue
                        if not isinstance(pieces, (list, tuple)):
                            pieces = [pieces]
                        for piece in pieces:
                            data = piece.to_ndarray().tobytes()
                            chunks += 1
                            try:
                                audio_q.put_nowait(data)
                            except queue.Full:
                                pass                  # picture is behind: drop sound, not video
            if not stop.is_set() and n > 0:
                if good:
                    self._set(gen, f"Stream ended (it played fine: {size})", "warn")
                else:
                    self._set(gen, f"\u2718 Stream stopped after only {n} pictures", "bad")
            return n
        finally:
            done.set()
            try:
                container.close()
            except Exception:
                pass
            if out is not None:
                time.sleep(0.05)
                out.close()

    def _read_frames(self, gen, stop, name, cap, cv2):
        """Show pictures until the stream ends. Returns how many pictures arrived."""
        fps = cap.get(cv2.CAP_PROP_FPS) or 0
        if not 1 <= fps <= 120:
            fps = 25
        self._set(gen, f"Buffering {name} ...", "warn")
        start = time.perf_counter()
        n, good, size = 0, False, ""
        while not stop.is_set():
            ok, frame = cap.read()
            if not ok or frame is None:
                break
            n += 1
            h, w = frame.shape[:2]
            size = f"{w}x{h}"
            scale = min(PREVIEW_W / w, PREVIEW_H / h)
            small = cv2.resize(
                frame, (max(1, int(w * scale)), max(1, int(h * scale))),
                interpolation=cv2.INTER_AREA if scale < 1 else cv2.INTER_LINEAR)
            rgb = cv2.cvtColor(small, cv2.COLOR_BGR2RGB)
            hh, ww = rgb.shape[:2]
            if gen == self.gen:
                self.frame = b"P6 %d %d 255\n" % (ww, hh) + rgb.tobytes()
                self.frame_no += 1
            if n == 25:
                good = True
                self._set(gen, f"\u2714 Plays fine: {name}  ({size}, about {fps:.0f} fps"
                               f"{self.sound_note})", "good")
            # keep to the stream's own speed (live streams arrive in bursts)
            delay = start + n / fps - time.perf_counter()
            if delay > 0:
                stop.wait(min(delay, 0.5))
            elif delay < -1.0:
                start = time.perf_counter() - n / fps
        if not stop.is_set() and n > 0:
            if good:
                self._set(gen, f"Stream ended (it played fine: {size})", "warn")
            else:
                self._set(gen, f"\u2718 Stream stopped after only {n} pictures", "bad")
        return n


class PreviewWindow(tk.Toplevel):
    """Small window that plays a channel from one result so you can see it really works."""

    def __init__(self, panel, result):
        super().__init__(panel)
        self.app = panel.app
        p = self.app.palette
        self.pal = p
        self.result = result
        self.is_stalker = bool(result.get("mac"))
        self.player = StreamPlayer()
        self.log = []                      # what happened, step by step ("Copy details")
        self.player.log = self.log
        self.channels, self.visible, self.session = [], [], None
        self._photo, self._shown_no, self._closed = None, 0, False
        self._tries, self._handled_gen, self._cur_name = 1, -1, ""

        self.title(f"IPTV Checker {APP_VERSION} - Stream preview")
        self.configure(bg=p["bg"])
        self.geometry("520x700")
        self.minsize(520, 620)
        self.protocol("WM_DELETE_WINDOW", self.close)

        body = ttk.Frame(self, padding=12)
        body.pack(fill="both", expand=True)
        ttk.Label(body, text="Stream preview", style="ResultsHead.TLabel").pack(anchor="w")
        ttk.Label(body, text=describe_result(result), style="Muted.TLabel",
                  wraplength=490).pack(anchor="w", pady=(0, 8))

        self.canvas = tk.Canvas(body, width=PREVIEW_W, height=PREVIEW_H, bg="#000000",
                                highlightthickness=1, highlightbackground=p["border"])
        self.canvas.pack()
        self._img = self.canvas.create_image(PREVIEW_W // 2, PREVIEW_H // 2, anchor="center")
        self._msg = self.canvas.create_text(
            PREVIEW_W // 2, PREVIEW_H // 2, text="Loading channel list...", fill="#9aa5b8",
            font=("Segoe UI", 11), width=PREVIEW_W - 40, justify="center")

        self.state_lbl = tk.Label(body, text="", bg=p["bg"], fg=p["muted"], anchor="w",
                                  justify="left", wraplength=490, font=("Segoe UI", 10, "bold"))
        self.state_lbl.pack(fill="x", pady=(8, 2))
        self.cat_lbl = ttk.Label(body, text="", style="Muted.TLabel", wraplength=490)
        self.cat_lbl.pack(anchor="w")

        row = ttk.Frame(body)
        row.pack(fill="x", pady=(10, 4))
        ttk.Label(row, text="Channel:", style="Muted.TLabel").pack(side="left")
        self.filter_var = tk.StringVar()
        entry = ttk.Entry(row, textvariable=self.filter_var)
        entry.pack(side="left", fill="x", expand=True, padx=(8, 0))
        entry.bind("<KeyRelease>", self._apply_filter)

        lf = ttk.Frame(body)
        lf.pack(fill="both", expand=True)
        self.listbox = tk.Listbox(
            lf, height=7, activestyle="none", exportselection=False, bg=p["field"], fg=p["fg"],
            selectbackground=p["accent"], selectforeground=p["accent_fg"], borderwidth=0,
            highlightthickness=1, highlightbackground=p["border"], font=("Consolas", 10))
        sb = ttk.Scrollbar(lf, command=self.listbox.yview)
        self.listbox.configure(yscrollcommand=sb.set)
        sb.pack(side="right", fill="y")
        self.listbox.pack(side="left", fill="both", expand=True)
        self.listbox.bind("<Double-Button-1>", lambda e: self.play_selected())
        self.listbox.bind("<Return>", lambda e: self.play_selected())

        btns = ttk.Frame(body)
        btns.pack(fill="x", pady=(10, 0))
        ttk.Button(btns, text="\u25b6 Play selected", style="Accent.TButton",
                   command=self.play_selected).pack(side="left")
        ttk.Button(btns, text="Next channel", command=self.next_channel).pack(side="left", padx=6)
        ttk.Button(btns, text="Stop", command=self.stop).pack(side="left")
        ttk.Button(btns, text="Copy details", command=self.copy_details).pack(side="left", padx=6)
        ttk.Button(btns, text="Close", command=self.close).pack(side="right")
        self.install_btn = ttk.Button(btns, text="Install video component",
                                      style="Purple.TButton", command=self.install_video)
        self.sound_btn = ttk.Button(btns, text="Install sound component",
                                    style="Purple.TButton", command=self.install_sound)
        self.vol_var = tk.IntVar(value=int(DEFAULT_VOLUME * 100))
        self.vol_lbl = ttk.Label(btns, text=f"{self.vol_var.get()}%", width=5, style="Muted.TLabel")
        self.vol_lbl.pack(side="right")
        ttk.Scale(btns, from_=0, to=100, orient="horizontal", length=90, variable=self.vol_var,
                  command=self._on_volume).pack(side="right")
        ttk.Label(btns, text="Volume", style="Muted.TLabel").pack(side="right", padx=(10, 4))

        self.after(40, self._tick)
        if load_cv2() is None:
            self._need_video_component()
        else:
            self._offer_sound()
            self._load_channels()

    # ---- helpers -----------------------------------------------------
    def _post(self, fn, *args):
        try:
            self.after(0, fn, *args)
        except Exception:  # window already closed
            pass

    def _say(self, text, colour="muted"):
        self.state_lbl.config(text=text, fg=self.pal.get(colour, self.pal["muted"]))

    # ---- sound -------------------------------------------------------------
    def _on_volume(self, _value=None):
        level = int(round(float(self.vol_var.get())))
        self.player.volume = level / 100.0
        self.vol_lbl.config(text=f"{level}%")

    def _offer_sound(self):
        """Sound needs the small 'av' package; without it the preview is silent."""
        if sound_possible() and load_av() is None and not getattr(sys, "frozen", False):
            self.sound_btn.pack(side="left", padx=6)

    def install_sound(self):
        self.sound_btn.config(state="disabled")
        self._say("Installing the sound component, please wait (about a minute)...", "warn")

        def work():
            err = ""
            try:
                proc = subprocess.run(
                    [sys.executable, "-m", "pip", "install", "--disable-pip-version-check", "av"],
                    capture_output=True, text=True, timeout=900,
                    creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
                if proc.returncode != 0:
                    err = (proc.stderr.strip().splitlines() or ["pip failed"])[-1]
            except Exception as e:
                err = f"{type(e).__name__}: {e}"
            importlib.invalidate_caches()
            self._post(self._sound_installed, err)

        threading.Thread(target=work, daemon=True).start()

    def _sound_installed(self, err):
        if load_av() is None:
            self.sound_btn.config(state="normal")
            self._say("Could not install the sound component. " + (err or "Try again."), "bad")
            return
        self.sound_btn.pack_forget()
        self._say("Sound component installed - play a channel to hear it.", "good")

    # ---- video component (OpenCV) --------------------------------------
    def _need_video_component(self):
        self.canvas.itemconfigure(self._msg, text="Video component needed")
        if getattr(sys, "frozen", False):
            self._say("This copy of the program was built without the video component.", "bad")
        else:
            self._say("Preview needs the OpenCV video component (about 40 MB, one time). "
                      "Click Install, then the preview starts by itself.", "warn")
            self.install_btn.pack(side="left", padx=6)

    def install_video(self):
        self.install_btn.config(state="disabled")
        self._say("Installing the video component, please wait (this can take a minute)...",
                  "warn")

        def work():
            err = ""
            try:
                proc = subprocess.run(
                    [sys.executable, "-m", "pip", "install", "--disable-pip-version-check",
                     "opencv-python-headless"],
                    capture_output=True, text=True, timeout=900,
                    creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
                if proc.returncode != 0:
                    err = (proc.stderr.strip().splitlines() or ["pip failed"])[-1]
            except Exception as e:
                err = f"{type(e).__name__}: {e}"
            importlib.invalidate_caches()
            self._post(self._install_done, err)

        threading.Thread(target=work, daemon=True).start()

    def _install_done(self, err):
        if load_cv2() is None:
            self.install_btn.config(state="normal")
            self._say("Could not install the video component. " + (err or "Try again."), "bad")
            return
        self.install_btn.pack_forget()
        self._offer_sound()
        self._load_channels()

    # ---- channel list ----------------------------------------------------
    def _load_channels(self):
        self.canvas.itemconfigure(self._msg, text="Loading channel list...")
        self._say("Loading the channel list...", "warn")

        def work():
            try:
                if self.is_stalker:
                    chans, self.session, cats = stalker_channels(
                        self.result["link"], self.result["mac"], log=self.log)
                else:
                    chans, cats = fetch_playlist_channels(self.result["link"])
                self.log.append(f"channel list: {len(chans)} channels. {cats}")
                self._post(self._channels_ready, chans, cats)
            except Exception as e:
                self.log.append(f"channel list failed: {type(e).__name__}: {e}")
                self._post(self._channels_failed, str(e))

        threading.Thread(target=work, daemon=True).start()

    def _channels_failed(self, msg):
        self.canvas.itemconfigure(self._msg, text="No channel list")
        self._say(f"\u2718 Could not load the channel list: {msg}", "bad")

    def _channels_ready(self, chans, cats=""):
        self.channels = chans
        self.cat_lbl.config(text=cats)
        self._apply_filter()
        self._say(f"{len(chans)} channel(s) loaded. Testing the first one...", "warn")
        self.listbox.selection_set(0)
        self.play_selected()

    def _apply_filter(self, _event=None):
        q = self.filter_var.get().strip().lower()
        self.visible = [c for c in self.channels if q in c[0].lower()] if q else list(self.channels)
        self.listbox.delete(0, "end")
        for name, _target in self.visible:
            self.listbox.insert("end", name)

    # ---- playing -----------------------------------------------------------
    def play_selected(self):
        """Play the highlighted channel. If it does not play, the next ones are tried."""
        if not self.visible:
            return
        if not self.listbox.curselection():
            self.listbox.selection_set(0)
        self._tries = 1
        self._play_current("")

    def _play_current(self, note):
        sel = self.listbox.curselection()
        name, target = self.visible[sel[0] if sel else 0]
        self._cur_name = name
        self.canvas.itemconfigure(self._msg, text=f"Opening {name} ...")
        self.canvas.itemconfigure(self._img, image="")
        if self.is_stalker:
            link, mac, (endpoint, token) = self.result["link"], self.result["mac"], self.session

            def resolve():
                return stalker_stream_url(link, mac, endpoint, token, target, self.log)
        else:
            def resolve():
                return target
        self.player.play(name, resolve, note,
                         [STALKER_UA, USER_AGENTS[0]] if self.is_stalker else None)

    def _auto_skip(self, reason):
        """The channel did not play: go to the next one (at most MAX_AUTO_TRIES channels)."""
        last = reason.replace("\u2718", "").strip()
        if self._tries >= MAX_AUTO_TRIES or len(self.visible) < 2:
            if self._tries > 1:
                self.player.state = (
                    f"\u2718 {self._tries} channels in a row would not play (last problem: "
                    f"{last}). This link may not be working.", "bad")
            return
        sel = self.listbox.curselection()
        nxt = ((sel[0] + 1) if sel else 0) % len(self.visible)
        self.listbox.selection_clear(0, "end")
        self.listbox.selection_set(nxt)
        self.listbox.see(nxt)
        self._tries += 1
        self._play_current(f"   [skipped {self._tries - 1} that did not play - "
                           f"try {self._tries} of {MAX_AUTO_TRIES}]")

    def copy_details(self):
        """Put a step-by-step report on the clipboard (no passwords, no stream tokens)."""
        lines = [f"IPTV Checker {APP_VERSION} - preview details", describe_result(self.result), ""]
        text = "\n".join(lines + self.log)
        self.clipboard_clear()
        self.clipboard_append(text)
        self.update()
        self._say("Details copied to the clipboard.", "good")

    def next_channel(self):
        if not self.visible:
            return
        sel = self.listbox.curselection()
        nxt = ((sel[0] + 1) if sel else 0) % len(self.visible)
        self.listbox.selection_clear(0, "end")
        self.listbox.selection_set(nxt)
        self.listbox.see(nxt)
        self.play_selected()

    def stop(self):
        self.player.halt()
        self.player.state = ("Stopped.", "muted")

    def _check_failure(self):
        pl = self.player
        if pl.failure and self._handled_gen != pl.gen:
            self._handled_gen = pl.gen
            self._auto_skip(pl.failure)

    def _tick(self):
        if self._closed:
            return
        pl = self.player
        if pl.frame is not None and pl.frame_no != self._shown_no:
            self._shown_no = pl.frame_no
            try:
                self._photo = tk.PhotoImage(data=pl.frame, format="PPM")
                self.canvas.itemconfigure(self._img, image=self._photo)
                self.canvas.itemconfigure(self._msg, text="")
            except tk.TclError:
                pass
        self._check_failure()
        text, colour = pl.state
        if text and text != self.state_lbl.cget("text"):
            self._say(text, colour)
            if colour == "bad":
                self.canvas.itemconfigure(self._msg, text="")
        self.after(40, self._tick)

    def close(self):
        self._closed = True
        self.player.halt()
        try:
            self.destroy()
        except Exception:
            pass


# ======================================================================
#  Load accounts from a code or a link (paste sites and web pages)
# ======================================================================

MAX_SOURCES = 10
MAX_PAGE_BYTES = 5_000_000
BROWSER_UA = ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
              "(KHTML, like Gecko) Chrome/124.0 Safari/537.36")

# ---- AES-256-CBC decryption written in plain Python (paste.sh needs it; no add-ons) ----
_SBOX = []
_INV_SBOX = []


def _aes_init():
    if _SBOX:
        return

    def rotl8(x, n):
        return ((x << n) | (x >> (8 - n))) & 0xFF

    sbox = [0] * 256
    p = q = 1
    sbox[0] = 0x63
    while True:
        p = (p ^ ((p << 1) & 0xFF) ^ (0x1B if p & 0x80 else 0)) & 0xFF
        q ^= (q << 1) & 0xFF
        q ^= (q << 2) & 0xFF
        q ^= (q << 4) & 0xFF
        if q & 0x80:
            q ^= 0x09
        q &= 0xFF
        sbox[p] = (q ^ rotl8(q, 1) ^ rotl8(q, 2) ^ rotl8(q, 3) ^ rotl8(q, 4) ^ 0x63) & 0xFF
        if p == 1:
            break
    _SBOX.extend(sbox)
    _INV_SBOX.extend([0] * 256)
    for i, v in enumerate(sbox):
        _INV_SBOX[v] = i


def _xtime(a):
    return ((a << 1) ^ 0x11B) & 0xFF if a & 0x80 else (a << 1)


def _gmul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a = _xtime(a)
        b >>= 1
    return r


_MUL = {}


def _aes_round_keys(key):
    _aes_init()
    w = [list(key[4 * i:4 * i + 4]) for i in range(8)]
    rcon = 1
    for i in range(8, 60):
        t = w[i - 1][:]
        if i % 8 == 0:
            t = [_SBOX[b] for b in t[1:] + t[:1]]
            t[0] ^= rcon
            rcon = _xtime(rcon)
        elif i % 8 == 4:
            t = [_SBOX[b] for b in t]
        w.append([a ^ b for a, b in zip(w[i - 8], t)])
    return [sum(w[4 * r:4 * r + 4], []) for r in range(15)]


def _aes_decrypt_block(block, rks):
    if not _MUL:
        for n in (9, 11, 13, 14):
            _MUL[n] = [_gmul(x, n) for x in range(256)]
    m9, m11, m13, m14 = _MUL[9], _MUL[11], _MUL[13], _MUL[14]
    s = [b ^ k for b, k in zip(block, rks[14])]
    for rnd in range(13, -1, -1):
        # inverse shift rows (the state is column-major)
        t = s[:]
        for r in range(1, 4):
            for c in range(4):
                t[r + 4 * ((c + r) % 4)] = s[r + 4 * c]
        s = [_INV_SBOX[b] for b in t]
        s = [b ^ k for b, k in zip(s, rks[rnd])]
        if rnd:
            t = []
            for c in range(4):
                a0, a1, a2, a3 = s[4 * c:4 * c + 4]
                t += [m14[a0] ^ m11[a1] ^ m13[a2] ^ m9[a3],
                      m9[a0] ^ m14[a1] ^ m11[a2] ^ m13[a3],
                      m13[a0] ^ m9[a1] ^ m14[a2] ^ m11[a3],
                      m11[a0] ^ m13[a1] ^ m9[a2] ^ m14[a3]]
            s = t
    return s


def aes256_cbc_decrypt(key, iv, data):
    if len(data) == 0 or len(data) % 16:
        raise ValueError("encrypted data has the wrong length")
    rks = _aes_round_keys(key)
    out, prev = bytearray(), iv
    for i in range(0, len(data), 16):
        block = data[i:i + 16]
        plain = _aes_decrypt_block(list(block), rks)
        out += bytes(a ^ b for a, b in zip(plain, prev))
        prev = block
    pad = out[-1]
    if not 1 <= pad <= 16 or out[-pad:] != bytes([pad]) * pad:
        raise ValueError("wrong key (bad padding)")
    return bytes(out[:-pad])


def _evp_bytes_to_key(password, salt, md, length=48):
    out, prev = b"", b""
    while len(out) < length:
        prev = hashlib.new(md, prev + password + salt).digest()
        out += prev
    return out[:length]


def decrypt_pastesh(password, b64_text, content_type=""):
    """Decrypt a paste.sh body (OpenSSL 'Salted__' format, AES-256-CBC, SHA-512)."""
    raw = base64.b64decode("".join(b64_text.split()))
    if raw[:8] != b"Salted__":
        raise ValueError("this is not a paste.sh encrypted paste")
    salt, data = raw[8:16], raw[16:]
    newer = "paste.sh-v" in (content_type or "")
    kdfs = ["pbkdf2", "legacy"] if newer else ["legacy", "pbkdf2"]
    text = None
    for kdf in kdfs:
        if kdf == "pbkdf2":
            km = hashlib.pbkdf2_hmac("sha512", password, salt, 1, 48)
        else:
            km = _evp_bytes_to_key(password, salt, "sha512")
        try:
            text = aes256_cbc_decrypt(km[:32], km[32:48], data).decode("utf-8")
            break
        except ValueError:
            continue
    if text is None:
        raise ValueError("could not decrypt it - the key after the # may be wrong or incomplete")
    if "paste.sh-v3" in (content_type or ""):  # headers, a blank line, then the paste
        parts = re.split(r"\r?\n\r?\n", text, maxsplit=1)
        if len(parts) == 2:
            text = parts[1]
    return text


# ---- reading the page behind a link ----
def decode_code(token):
    """A pasted code is a web address saved as base64 text. Returns the address, or None."""
    token = token.strip().strip(",;")
    if "://" in token or not re.fullmatch(r"[A-Za-z0-9+/_\-]{16,}={0,2}", token):
        return None
    t = token.rstrip("=").replace("-", "+").replace("_", "/")
    try:
        text = base64.b64decode(t + "=" * (-len(t) % 4)).decode("utf-8").strip()
    except Exception:
        return None
    return text if re.fullmatch(r"https?://\S+", text, re.IGNORECASE) else None


def _http_get(url, headers=None):
    hdrs = {"User-Agent": BROWSER_UA, "Accept": "*/*"}
    hdrs.update(headers or {})
    with urlopen(Request(url, headers=hdrs), timeout=25) as resp:
        body = resp.read(MAX_PAGE_BYTES + 1)
        if len(body) > MAX_PAGE_BYTES:
            body = body[:MAX_PAGE_BYTES]
        return body.decode("utf-8", errors="replace"), resp.headers.get("Content-Type", "")


def html_to_text(raw):
    raw = re.sub(r"(?is)<(script|style)[^>]*>.*?</\1>", " ", raw)
    raw = re.sub(r"(?is)<a\s[^>]*?href=[\"']([^\"']+)[\"'][^>]*>", r" \1 ", raw)  # keep link targets
    raw = re.sub(r"(?i)<br\s*/?>|</(?:p|div|li|tr|pre|h\d)>", "\n", raw)
    raw = re.sub(r"<[^>]+>", " ", raw)
    return html.unescape(raw)


def _raw_page_url(url):
    """Turn a paste page address into the address of its plain text."""
    p = urlparse(url)
    host, path = p.netloc.lower().replace("www.", ""), p.path.rstrip("/")
    if host == "pastebin.com" and path.count("/") == 1:
        return f"{p.scheme}://pastebin.com/raw{path}"
    if host == "rentry.co" and path.count("/") == 1 and not path.endswith("/raw"):
        return f"{p.scheme}://rentry.co{path}/raw"
    if host == "gist.github.com" and not path.endswith("/raw"):
        return f"{p.scheme}://gist.github.com{path}/raw"
    if host == "github.com" and "/blob/" in path:
        return f"{p.scheme}://raw.githubusercontent.com{path.replace('/blob/', '/', 1)}"
    if host == "dpaste.org" and path.count("/") == 1:
        return f"{p.scheme}://dpaste.org{path}/raw"
    if host == "dpaste.com" and path.count("/") == 1 and not path.endswith(".txt"):
        return f"{p.scheme}://dpaste.com{path}.txt"
    return url


def load_source(url):
    """Download the page (or decrypt the paste) behind a link and return its text."""
    base, _hash, key = url.partition("#")
    parts = urlparse(base)
    if parts.scheme not in ("http", "https"):
        raise ValueError("only http and https links can be loaded")
    host = parts.netloc.lower().replace("www.", "")
    if host == "paste.sh" and key:
        paste_id = parts.path.strip("/").split(".")[0]
        body, ctype = _http_get(
            f"https://paste.sh/{paste_id}.txt",
            {"Accept": "text/plain, text/vnd.paste.sh-v2, text/vnd.paste.sh-v3"})
        server_key, _nl, cipher = body.partition("\n")
        password = (paste_id + server_key.strip() + key + "https://paste.sh").encode()
        return decrypt_pastesh(password, cipher, ctype)
    body, ctype = _http_get(_raw_page_url(base))
    if "html" in ctype.lower() or body.lstrip()[:1] == "<":
        body = html_to_text(body)
    return body


# ---- finding accounts inside text ----
USER_LABEL = re.compile(r"(?i)\b(?:user(?:name)?|usr|login)\b\s*[:=\-]+\s*(\S+)")
PASS_LABEL = re.compile(r"(?i)\b(?:pass(?:word)?|pwd)\b\s*[:=\-]+\s*(\S+)")
HOST_LABEL = re.compile(r"(?i)\b(?:host|server|url|portal|dns|panel)\b\s*[:=\-]+\s*(\S+)")
_TRIM = " \t\"'|,;)>(<[]"


def is_account_url(url):
    """True when a link already holds a login (get.php?username=..., /live/user/pass/1.ts ...)."""
    try:
        p = urlparse(url)
        query = {k.lower() for k in parse_qs(p.query)}
    except ValueError:
        return False
    if {"username", "password"} <= query:
        return True
    return bool(re.match(r"^/(?:live|movie|series)/[^/]+/[^/]+/", p.path, re.IGNORECASE)
                or re.match(r"^/[^/]+/[^/]+/\d+(?:\.\w+)?$", p.path))


def split_input(raw):
    """-> (links or codes to load, the text left to read directly)."""
    sources, rest = [], []
    for line in raw.splitlines():
        tokens = line.split()
        keep = []
        for tok in tokens:
            decoded = decode_code(tok)
            if decoded:
                sources.append(decoded)
            else:
                keep.append(tok)
        # a line holding only a web address (no login in it) is a page to load
        if len(keep) == 1 and re.match(r"https?://", keep[0], re.IGNORECASE) \
                and not is_account_url(keep[0].strip(_TRIM)):
            sources.append(keep[0].strip(_TRIM))
        rest.append(" ".join(keep))
    seen, uniq = set(), []
    for s in sources:
        if s not in seen:
            seen.add(s)
            uniq.append(s)
    return uniq, "\n".join(rest)


def extract_accounts(text, allow_triplets=False):
    """
    Find everything that can be checked inside some text.
    Returns (iptv_links, [(portal, mac), ...]).
    Understands: full links with username/password, "Host / User / Pass" lines, portal + MAC
    lines and (when allow_triplets) "server-url username password" lines.
    """
    iptv, stalker = [], []
    host = user = pwd = pending_mac = None
    host_is_portal = False

    def clean(v):
        return v.strip(_TRIM)

    for line in text.splitlines():
        line = line.strip()
        if not line:
            continue
        urls = [u.rstrip(".,;|)>\"'") for u in URL_RE.findall(line)]
        account_urls = [u for u in urls if is_account_url(u)]
        plain = [u for u in urls if not is_account_url(u)]
        iptv.extend(account_urls)
        if account_urls and not plain:
            continue
        if allow_triplets:
            tok = re.split(r"\s+\|\s+|\s+", line)
            if (len(tok) == 3 and re.match(r"https?://", tok[0], re.IGNORECASE)
                    and urlparse(tok[0]).path in ("", "/") and not URL_RE.match(tok[1])
                    and not MAC_RE.search(line)):
                try:
                    iptv.append(build_xtream_link(tok[0], clean(tok[1]), clean(tok[2])))
                    continue
                except ValueError:
                    pass
        mac_m = MAC_RE.search(line)
        if mac_m:
            pending_mac = mac_m.group(0).replace("-", ":").upper()
        new_host = plain[0] if plain else None
        if new_host is None:
            hm = HOST_LABEL.search(line)
            if hm:
                cand = clean(hm.group(1))
                if re.match(r"^[\w.\-]+(:\d+)?(/\S*)?$", cand) and ("." in cand or ":" in cand):
                    new_host = cand if cand.lower().startswith("http") else "http://" + cand
        if new_host:
            host = new_host
            host_is_portal = False
        if pending_mac and host:
            stalker.append((host, pending_mac))
            pending_mac = None
            host_is_portal = True
            continue
        um, pm = USER_LABEL.search(line), PASS_LABEL.search(line)
        if um:
            user = clean(um.group(1))
        if pm:
            pwd = clean(pm.group(1))
        if host and user and pwd:
            if not host_is_portal:  # a Stalker portal has no username/password of its own
                try:
                    iptv.append(build_xtream_link(host, user, pwd))
                except ValueError:
                    pass
            user = pwd = None
    return iptv, stalker


def gather_items(raw, say=lambda message: None):
    """
    Turn whatever was pasted (links, codes, page addresses, plain text) into checks to run.
    -> dict(items=[("iptv", link) | ("stalker", portal, mac)], errors=[result rows], note="...")
    """
    sources, rest = split_input(raw)
    found_iptv, found_stalker, errors, loaded = [], [], [], 0
    iptv, stalker = extract_accounts(rest, allow_triplets=True)
    found_iptv += iptv
    found_stalker += stalker
    for n, url in enumerate(sources[:MAX_SOURCES], 1):
        shown = url.partition("#")[0]  # the part after # is a secret key: never display it
        say(f"Loading source {n} of {min(len(sources), MAX_SOURCES)}: {shown}")
        try:
            text = load_source(url)
        except Exception as e:
            errors.append({"link": shown, "ok": False, "expired": False,
                           "error": f"Could not load this source - {e}"})
            continue
        loaded += 1
        iptv, stalker = extract_accounts(text)
        found_iptv += iptv
        found_stalker += stalker
    kept, removed = dedupe_links(found_iptv)
    seen, portals = set(), []
    for portal, mac in found_stalker:
        if (portal, mac) not in seen:
            seen.add((portal, mac))
            portals.append((portal, mac))
    items = [("iptv", link) for link in kept] + [("stalker", p, m) for p, m in portals]
    bits = []
    if sources:
        bits.append(f"{loaded} of {min(len(sources), MAX_SOURCES)} source(s) loaded")
    if removed:
        bits.append(f"{removed} duplicate link(s) removed")
    return {"items": items, "errors": errors, "note": ", ".join(bits)}


def _item_host(item):
    """Server name of an item, used to spread the work over different servers."""
    try:
        if isinstance(item, tuple):
            link = item[1] if item and item[0] in ("iptv", "stalker") else item[0]
        else:
            link = item
        link = link if isinstance(link, str) else str(link)
        return urlparse(link if "//" in link else "//" + link).netloc.lower()
    except Exception:
        return ""


def interleave_by_host(items):
    """Order of indexes so neighbouring jobs belong to different servers (round robin)."""
    queues = {}
    for i, it in enumerate(items):
        queues.setdefault(_item_host(it), []).append(i)
    order, lists = [], list(queues.values())
    while lists:
        for q in lists:
            order.append(q.pop(0))
        lists = [q for q in lists if q]
    return order


def check_item(item):
    if item[0] == "stalker":
        return check_stalker(item[1], item[2])
    return check_link(item[1])


class App(tk.Tk, ThemedPanel):
    def __init__(self):
        super().__init__()
        self.app = self
        self.stalker_win = None
        self.xtream_win = None
        self.theme_name = load_theme_name()
        self.palette = THEMES[self.theme_name]
        self.title(f"IPTV Checker {APP_VERSION}")
        self.geometry("900x780")
        self.minsize(700, 500)

        apply_ttk_theme(self, self.palette)
        self.build_panel(
            f"IPTV Checker {APP_VERSION}",
            "Expiration date and connections for your IPTV links",
            "Paste IPTV links (type=m3u, m3u_plus, output=m3u8, output=ts ...), "
            "or a code / page link\n"
            "(paste.sh, pastebin ...) - everything found there is checked too:",
            extra_button=[
                ("Stalker (MAC)...", self.open_stalker),
                ("Xtream Login...", self.open_xtream),
            ],
        )
        self.restyle(self.palette, self.theme_name)

    def set_theme(self, name):
        if name not in THEMES:
            return
        self.theme_name = name
        self.palette = THEMES[self.theme_name]
        save_theme_name(self.theme_name)
        apply_ttk_theme(self, self.palette)
        self.restyle(self.palette, self.theme_name)
        for win in (self.stalker_win, self.xtream_win):
            if win is not None and win.winfo_exists():
                win.restyle(self.palette, self.theme_name)

    def open_xtream(self):
        if self.xtream_win is not None and self.xtream_win.winfo_exists():
            self.xtream_win.lift()
            self.xtream_win.focus_force()
        else:
            self.xtream_win = XtreamWindow(self)

    def open_stalker(self):
        if self.stalker_win is not None and self.stalker_win.winfo_exists():
            self.stalker_win.lift()
            self.stalker_win.focus_force()
        else:
            self.stalker_win = StalkerWindow(self)


if __name__ == "__main__":
    App().mainloop()
