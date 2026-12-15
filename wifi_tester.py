#!/usr/bin/env python3
"""
Wi-Fi Link Tester - a small local dashboard for comparing antennas.

Run:   python wifi_tester.py            (Windows, Python 3.8+, no packages needed)
Demo:  python wifi_tester.py --demo     (fake data, any OS, to preview the UI)

It reads signal from the Windows Wi-Fi API (or `netsh wlan show interfaces` as
a fallback), pings your router on a background thread, can run iperf3 for
throughput, and saves labelled sessions so you can compare "stock antenna"
against "yagi" side by side. Everything stays on your computer (the page is
served on 127.0.0.1 only).
"""
import argparse, bisect, csv, io, json, math, os, random, re, shutil, statistics
import subprocess, sys, threading, time, webbrowser
from collections import deque
from http.server import ThreadingHTTPServer, BaseHTTPRequestHandler
from pathlib import Path
from urllib.parse import urlparse, parse_qs

IS_WIN = os.name == "nt"
NOWIN = getattr(subprocess, "CREATE_NO_WINDOW", 0) if IS_WIN else 0
HERE = Path(__file__).resolve().parent
DATA_DIR = HERE / "wifi_tester_data"
SESSIONS_FILE = DATA_DIR / "sessions.json"
CONFIG_FILE = DATA_DIR / "config.json"
INTERVAL = 0.3                   # fallback signal rate when using netsh
FAST_INTERVAL = 0.1              # fast signal rate when using direct Wi-Fi API or demo
AIM_INTERVAL = 0.4               # normal-speed aim mode interval
NETSH_REFRESH = 15.0             # how often to refresh adapter list and band via netsh when fast API is active
NETSH_REFRESH_FALLBACK = 5.0     # refresh interval if fast API only provides RSSI
SAVE_INTERVAL = 5.0              # how often to persist an active recording to disk (seconds)
WEAK_DBM = -70.0                 # below this counts as a "weak spot"
HOSTRE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9.\-:]*$")

LOCK = threading.RLock()
SAVE_LOCK = threading.Lock()
DEMO = False
CFG = {"interface": "", "target": "", "iperf_server": "", "weak_dbm": WEAK_DBM}
IFACES = []                      # [{name,state,ssid,desc}]
LIVE = deque(maxlen=4000)        # recent samples (about 6+ minutes at 10 Hz)
PING = {"seq": 0, "val": None, "t": 0.0}   # newest ping result, written by the ping thread
LSEQ = {"live": 0, "rec": 0}     # last ping result already handed to the live graph / the recording
REC = {"last_save": 0.0}         # when the recording was last persisted to disk
CONN = {"ok": False}             # is the chosen adapter connected (the ping thread only pings then)
SESSIONS = []                    # saved sessions
CURRENT = None                   # session being recorded
IPERF = {"status": "idle", "message": "", "last": None}
NET = {"ip": "", "gw": "", "checked": 0}
DIAG = {"raw": ""}               # why no adapters were found, if that happens
AIM = {"on": False, "fast": False}
AIMBUF = deque(maxlen=800)       # aim-mode samples
FAST = {"disabled": False, "using_api": False, "err": "", "retry": 0.0}
LAST_INFO = {}                   # last full netsh reading (adapter GUID + SSID, channel...) for the fast path
SCAN = {"t": 0.0, "list": [], "src": "", "err": "", "busy": False}   # last nearby-network scan
SWEEPS = []                      # saved direction sweeps (polar plots from aim mode)


def run(cmd, timeout=12):
    p = subprocess.run(cmd, capture_output=True, text=True, errors="replace",
                       timeout=timeout, creationflags=NOWIN)
    return p.stdout


# ---------------------------------------------------------------- parsing
KV = re.compile(r"^\s+(.+?)\s+:\s(.*)$")


def num(v):
    m = re.search(r"-?\d+(?:\.\d+)?", v or "")
    return float(m.group()) if m else None


def parse_netsh(text):
    out, cur = [], None
    for line in text.splitlines():
        m = KV.match(line)
        if not m:
            continue
        k, v = m.group(1).strip(), m.group(2).strip()
        kl = k.lower()
        if kl == "name":
            cur = {"name": v}
            out.append(cur)
            continue
        if cur is None:
            continue
        if kl == "description": cur["desc"] = v
        elif kl == "guid": cur["guid"] = v.lower().strip("{}")
        elif kl == "state": cur["state"] = v
        elif kl == "ssid": cur["ssid"] = v
        elif kl in ("bssid", "ap bssid"): cur["bssid"] = v
        elif kl == "band": cur["band"] = v
        elif kl == "channel": cur["channel"] = v
        elif kl == "radio type": cur["radio"] = v
        elif kl.startswith("receive rate"): cur["rx"] = num(v)
        elif kl.startswith("transmit rate"): cur["tx"] = num(v)
        elif kl == "signal": cur["signal"] = num(v)
        elif kl == "rssi": cur["rssi"] = num(v)
    return out


def parse_ipconfig(text, iface):
    secs, cur = [], None
    for line in text.splitlines():
        if line and not line[0].isspace() and line.rstrip().endswith(":"):
            cur = []
            secs.append((line.strip()[:-1], cur))
        elif cur is not None:
            cur.append(line)
    for hdr, lines in secs:
        if not hdr.lower().endswith(" " + iface.lower()):
            continue
        ip = gw = ""
        for i, l in enumerate(lines):
            m = re.search(r"IPv4 Address[ .]*:\s*(\d+\.\d+\.\d+\.\d+)", l)
            if m:
                ip = m.group(1)
            if "Default Gateway" in l:
                m = re.search(r"(\d+\.\d+\.\d+\.\d+)", l.split(":", 1)[-1])
                if not m and i + 1 < len(lines):
                    m = re.match(r"^\s+(\d+\.\d+\.\d+\.\d+)\s*$", lines[i + 1])
                if m:
                    gw = m.group(1)
        return ip, gw
    return "", ""


def parse_ping(out):
    m = re.search(r"([=<])\s*(\d+(?:[.,]\d+)?)\s*ms", out)
    if not m:
        return None
    v = float(m.group(2).replace(",", "."))
    return 0.5 if m.group(1) == "<" else v


def band_key(s):
    """'2.4 GHz' / '5 GHz' / '6 GHz' (any wording) -> '2.4' / '5' / '6', else ''."""
    s = str(s or "")
    if "2.4" in s:
        return "2.4"
    if "6" in s and "GHz" in s:
        return "6"
    if "5" in s:
        return "5"
    return ""


def parse_networks(text):
    """Parse `netsh wlan show networks mode=bssid` (English labels). Signal is given in %, so
    RSSI is estimated the same way the rest of this tool does it (signal / 2 - 100)."""
    out, ssid, auth, cur = [], "", "", None
    for line in text.splitlines():
        m = re.match(r"^\s*([^:]+?)\s*:\s*(.*)$", line)
        if not m:
            continue
        k, v = m.group(1).strip().lower(), m.group(2).strip()
        if re.match(r"^ssid\s+\d+$", k):
            ssid, auth, cur = v, "", None
        elif k == "authentication":
            auth = v
        elif k.startswith("bssid"):
            cur = {"ssid": ssid, "bssid": v.lower(), "auth": auth, "rssi": None, "est": True,
                   "ch": None, "band": "", "radio": ""}
            out.append(cur)
        elif cur is None:
            continue
        elif k == "signal":
            pct = num(v)
            if pct is not None:
                cur["rssi"] = round(pct / 2.0 - 100.0, 1)
        elif k == "radio type":
            cur["radio"] = v
        elif k == "band":
            cur["band"] = band_key(v)
        elif k == "channel":
            n = num(v)
            cur["ch"] = int(n) if n is not None else None
        elif k == "channel utilization":
            mm = re.search(r"\((\d+)\s*%\)", v)
            if mm:
                cur["util"] = int(mm.group(1))
    for n in out:
        if not n["band"] and n["ch"] is not None:
            n["band"] = "2.4" if n["ch"] <= 14 else "5"
    return [n for n in out if n["rssi"] is not None]


# ---------------------------------------------------------------- fast path
# Asks the Windows Wi-Fi driver for the current signal and connection attributes
# directly, instead of starting netsh every time. Used by default on both main mode
# and aim mode (unless --no-wlanapi is set). If anything about it fails, the tool
# quietly falls back to netsh (see FAST["err"]).
WLAN_OPCODE_CONN = 7
WLAN_OPCODE_CHAN = 8
WLAN_OPCODE_RSSI = 0x10000102
PHY_TYPES = {
    1: "802.11fhss", 2: "802.11dsss", 3: "802.11ir", 4: "802.11a",
    5: "802.11b", 6: "802.11g", 7: "802.11n", 8: "802.11ac",
    9: "802.11ad", 10: "802.11ax", 11: "802.11be",
}
_api = {"obj": None}


def freq_to_channel(mhz):
    """Centre frequency in MHz -> (channel number, band) for 2.4, 5 and 6 GHz."""
    if mhz <= 0:
        return None, ""
    if mhz < 3000:
        return (14 if abs(mhz - 2484) < 1 else int(round((mhz - 2407) / 5.0))), "2.4"
    if mhz < 5925:
        return int(round((mhz - 5000) / 5.0)), "5"
    return int(round((mhz - 5950) / 5.0)), "6"


def fmt_guid(g):
    return "%08x-%04x-%04x-%02x%02x-%s" % (g.Data1, g.Data2, g.Data3, g.Data4[0], g.Data4[1],
                                           "".join("%02x" % b for b in g.Data4[2:]))


class WlanApi:
    def __init__(self):
        import ctypes as c

        class GUID(c.Structure):
            _fields_ = [("Data1", c.c_uint32), ("Data2", c.c_uint16), ("Data3", c.c_uint16),
                        ("Data4", c.c_ubyte * 8)]

        class IFINFO(c.Structure):
            _fields_ = [("guid", GUID), ("desc", c.c_wchar * 256), ("state", c.c_uint32)]

        class IFLIST(c.Structure):
            _fields_ = [("n", c.c_uint32), ("idx", c.c_uint32), ("items", IFINFO * 1)]

        class DOT11_SSID(c.Structure):
            _fields_ = [("length", c.c_uint32), ("ssid", c.c_ubyte * 32)]

        class WLAN_ASSOC(c.Structure):
            _fields_ = [
                ("dot11Ssid", DOT11_SSID),
                ("bssType", c.c_uint32),
                ("bssid", c.c_ubyte * 6),
                ("phyType", c.c_uint32),
                ("phyIndex", c.c_uint32),
                ("signalQuality", c.c_uint32),
                ("rxRate", c.c_uint32),
                ("txRate", c.c_uint32),
            ]

        class WLAN_SEC(c.Structure):
            _fields_ = [
                ("secEnabled", c.c_int32),
                ("oneXEnabled", c.c_int32),
                ("auth", c.c_uint32),
                ("cipher", c.c_uint32),
            ]

        class WLAN_CONN_ATTR(c.Structure):
            _fields_ = [
                ("state", c.c_uint32),
                ("mode", c.c_uint32),
                ("profile", c.c_wchar * 256),
                ("assoc", WLAN_ASSOC),
                ("sec", WLAN_SEC),
            ]

        class WLAN_RATE_SET(c.Structure):
            _fields_ = [("len", c.c_uint32), ("rates", c.c_uint16 * 126)]

        class WLAN_BSS_ENTRY(c.Structure):
            _fields_ = [
                ("dot11Ssid", DOT11_SSID),
                ("phyId", c.c_uint32),
                ("bssid", c.c_ubyte * 6),
                ("bssType", c.c_uint32),
                ("phyType", c.c_uint32),
                ("rssi", c.c_int32),
                ("linkQuality", c.c_uint32),
                ("inRegDomain", c.c_ubyte),
                ("beaconPeriod", c.c_uint16),
                ("timestamp", c.c_uint64),
                ("hostTimestamp", c.c_uint64),
                ("capability", c.c_uint16),
                ("chFreqKhz", c.c_uint32),
                ("rateSet", WLAN_RATE_SET),
                ("ieOffset", c.c_uint32),
                ("ieSize", c.c_uint32),
            ]

        class WLAN_BSS_LIST(c.Structure):
            _fields_ = [("total", c.c_uint32), ("n", c.c_uint32), ("items", WLAN_BSS_ENTRY * 1)]

        self.BSS_ENTRY = WLAN_BSS_ENTRY
        self.BSS_LIST = WLAN_BSS_LIST
        self.c = c
        self.GUID = GUID
        self.IFINFO = IFINFO
        self.IFLIST = IFLIST
        self.WLAN_CONN_ATTR = WLAN_CONN_ATTR
        self._conn_size = c.sizeof(WLAN_CONN_ATTR)
        dll = c.WinDLL("wlanapi")
        dll.WlanOpenHandle.argtypes = [c.c_uint32, c.c_void_p, c.POINTER(c.c_uint32), c.POINTER(c.c_void_p)]
        dll.WlanOpenHandle.restype = c.c_uint32
        dll.WlanCloseHandle.argtypes = [c.c_void_p, c.c_void_p]
        dll.WlanCloseHandle.restype = c.c_uint32
        dll.WlanEnumInterfaces.argtypes = [c.c_void_p, c.c_void_p, c.POINTER(c.POINTER(IFLIST))]
        dll.WlanEnumInterfaces.restype = c.c_uint32
        dll.WlanQueryInterface.argtypes = [c.c_void_p, c.POINTER(GUID), c.c_uint32, c.c_void_p,
                                           c.POINTER(c.c_uint32), c.POINTER(c.c_void_p), c.c_void_p]
        dll.WlanQueryInterface.restype = c.c_uint32
        dll.WlanFreeMemory.argtypes = [c.c_void_p]
        dll.WlanFreeMemory.restype = None
        dll.WlanScan.argtypes = [c.c_void_p, c.POINTER(GUID), c.c_void_p, c.c_void_p, c.c_void_p]
        dll.WlanScan.restype = c.c_uint32
        dll.WlanGetNetworkBssList.argtypes = [c.c_void_p, c.POINTER(GUID), c.c_void_p, c.c_uint32,
                                              c.c_int32, c.c_void_p, c.POINTER(c.c_void_p)]
        dll.WlanGetNetworkBssList.restype = c.c_uint32
        self.dll = dll
        neg, handle = c.c_uint32(), c.c_void_p()
        rc = dll.WlanOpenHandle(2, None, c.byref(neg), c.byref(handle))
        if rc:
            raise OSError("WlanOpenHandle failed (%d)" % rc)
        self.handle = handle
        self.guids = {}
        try:
            self.refresh_interfaces()
        except Exception:
            self.close()
            raise

    def close(self):
        h = getattr(self, "handle", None)
        if h:
            try:
                self.dll.WlanCloseHandle(h, None)
            except Exception:
                pass
            self.handle = None

    def refresh_interfaces(self):
        c = self.c
        lst = c.POINTER(self.IFLIST)()
        rc = self.dll.WlanEnumInterfaces(self.handle, None, c.byref(lst))
        if rc:
            raise OSError("WlanEnumInterfaces failed (%d)" % rc)
        guids = {}
        try:
            items = c.cast(c.addressof(lst.contents.items), c.POINTER(self.IFINFO))
            for i in range(lst.contents.n):
                g = self.GUID.from_buffer_copy(items[i].guid)
                guids[fmt_guid(g)] = g
        finally:
            self.dll.WlanFreeMemory(c.cast(lst, c.c_void_p))
        self.guids = guids

    def _get_guid(self, guid):
        key = guid.lower().strip("{}")
        g = self.guids.get(key)
        if g is None:
            self.refresh_interfaces()
            g = self.guids.get(key)
        if g is None:
            raise KeyError("adapter not known to the Wi-Fi API")
        return g

    def _query(self, g, opcode):
        c = self.c
        size, data = c.c_uint32(), c.c_void_p()
        rc = self.dll.WlanQueryInterface(self.handle, c.byref(g), opcode, None,
                                         c.byref(size), c.byref(data), None)
        if rc:
            return rc, 0, None
        return 0, size.value, data

    def scan(self, guid):
        """Ask the driver for a fresh scan. It runs in the background; results show up a few seconds later."""
        return self.dll.WlanScan(self.handle, self.c.byref(self._get_guid(guid)), None, None, None)

    def bss_list(self, guid):
        """All access points the adapter currently knows about, with real RSSI in dBm."""
        c = self.c
        g = self._get_guid(guid)
        data = c.c_void_p()
        rc = self.dll.WlanGetNetworkBssList(self.handle, c.byref(g), None, 3, 0, None, c.byref(data))
        if rc:
            raise OSError("WlanGetNetworkBssList failed (%d)" % rc)
        out = []
        try:
            lst = c.cast(data, c.POINTER(self.BSS_LIST)).contents
            items = c.cast(c.addressof(lst.items), c.POINTER(self.BSS_ENTRY))
            for i in range(min(int(lst.n), 512)):
                e = items[i]
                slen = min(32, int(e.dot11Ssid.length))
                ch, band = freq_to_channel(e.chFreqKhz / 1000.0)
                out.append({
                    "ssid": bytes(e.dot11Ssid.ssid[:slen]).decode("utf-8", "replace"),
                    "bssid": ":".join("%02x" % b for b in e.bssid),
                    "rssi": float(e.rssi), "est": False, "ch": ch, "band": band,
                    "radio": PHY_TYPES.get(int(e.phyType), ""), "auth": ""})
        finally:
            self.dll.WlanFreeMemory(data)
        return out

    def rssi(self, guid):
        c = self.c
        g = self._get_guid(guid)
        rc, size, data = self._query(g, WLAN_OPCODE_RSSI)
        if rc or not data:
            raise OSError("WlanQueryInterface failed (%d)" % rc)
        try:
            return float(c.cast(data, c.POINTER(c.c_int32))[0])
        finally:
            self.dll.WlanFreeMemory(data)

    def snapshot(self, guid):
        """Query RSSI plus current connection attributes (BSSID, SSID, radio, Rx/Tx, channel)."""
        c = self.c
        g = self._get_guid(guid)
        out = {}

        rc_conn, size_conn, data_conn = self._query(g, WLAN_OPCODE_CONN)
        if rc_conn == 0 and data_conn:
            try:
                if size_conn >= self._conn_size:
                    attr = c.cast(data_conn, c.POINTER(self.WLAN_CONN_ATTR)).contents
                    if attr.state != 1:
                        return {"connected": False}
                    a = attr.assoc
                    slen = min(32, int(a.dot11Ssid.length))
                    out["connected"] = True
                    out["ssid"] = bytes(a.dot11Ssid.ssid[:slen]).decode("utf-8", "replace")
                    out["bssid"] = ":".join("%02x" % b for b in a.bssid)
                    out["sig"] = int(a.signalQuality)
                    if a.rxRate:
                        out["rx"] = round(a.rxRate / 1000.0, 1)
                    if a.txRate:
                        out["tx"] = round(a.txRate / 1000.0, 1)
                    radio = PHY_TYPES.get(int(a.phyType), "")
                    if radio:
                        out["radio"] = radio
                    out["has_conn"] = True
            finally:
                self.dll.WlanFreeMemory(data_conn)

        rc_rssi, size_rssi, data_rssi = self._query(g, WLAN_OPCODE_RSSI)
        if rc_rssi == 0 and data_rssi:
            try:
                if size_rssi >= 4:
                    out["rssi"] = float(c.cast(data_rssi, c.POINTER(c.c_int32))[0])
                    out["est"] = False
            finally:
                self.dll.WlanFreeMemory(data_rssi)

        if "rssi" not in out:
            if out.get("sig") is not None:
                out["rssi"] = round(out["sig"] / 2.0 - 100.0, 1)
                out["est"] = True
            else:
                raise OSError("WlanQueryInterface failed (%d)" % rc_rssi)

        if out.get("has_conn"):
            rc_ch, size_ch, data_ch = self._query(g, WLAN_OPCODE_CHAN)
            if rc_ch == 0 and data_ch:
                try:
                    if size_ch >= 4:
                        ch = int(c.cast(data_ch, c.POINTER(c.c_uint32))[0])
                        if ch > 0:
                            out["ch"] = str(ch)
                finally:
                    self.dll.WlanFreeMemory(data_ch)
        return out


def close_api():
    if _api["obj"] is not None:
        try:
            _api["obj"].close()
        except Exception:
            pass
        _api["obj"] = None


def get_api():
    if DEMO or not IS_WIN or FAST["disabled"] or time.time() < FAST["retry"]:
        return None
    if _api["obj"] is None:
        try:
            _api["obj"] = WlanApi()
        except Exception as e:
            FAST["err"] = "Windows Wi-Fi API unavailable: " + str(e)[:120]
            FAST["retry"] = time.time() + 30
            return None
    return _api["obj"]


def fast_sample():
    """One quick reading, or None if the fast path cannot be used right now."""
    if not LAST_INFO.get("guid") or not LAST_INFO.get("sample"):
        return None
    api = get_api()
    if api is None:
        return None
    try:
        if hasattr(api, "snapshot"):
            snap = api.snapshot(LAST_INFO["guid"])
        else:
            r = api.rssi(LAST_INFO["guid"])
            snap = {"connected": True, "rssi": r, "est": False,
                    "sig": max(0, min(100, round(2 * (r + 100))))}
    except Exception as e:
        FAST["err"] = "Fast reading failed, using netsh instead: " + str(e)[:100]
        FAST["retry"] = time.time() + 5
        close_api()
        return None
    if snap.get("connected") is False:
        LAST_INFO.clear()
        CONN["ok"] = False
        FAST["using_api"] = False
        FAST["err"] = ""
        return {"t": time.time(), "rssi": None, "sig": None, "ssid": ""}
    prev = LAST_INFO["sample"]
    s = dict(prev)
    s["t"] = time.time()
    for k in ("rssi", "sig", "est", "ssid", "bssid", "radio", "rx", "tx", "ch"):
        if k in snap:
            s[k] = snap[k]
    if "sig" not in snap and snap.get("rssi") is not None:
        s["sig"] = max(0, min(100, round(2 * (snap["rssi"] + 100))))
    LAST_INFO["has_conn"] = bool(snap.get("has_conn"))
    # If SSID or channel changed (e.g. band roam), trigger a prompt netsh refresh for band name
    if snap.get("has_conn") and (s.get("ssid") != prev.get("ssid") or s.get("ch") != prev.get("ch")):
        LAST_INFO["refreshed"] = 0.0
    else:
        LAST_INFO["sample"] = {k: s.get(k) for k in ("ssid", "bssid", "radio", "rx", "tx", "ch", "band")}
    CONN["ok"] = bool(s.get("ssid"))
    FAST["err"] = ""
    return s


def sample_interval():
    if AIM["on"]:
        if not AIM["fast"]:
            return AIM_INTERVAL
        return FAST_INTERVAL if (DEMO or FAST["using_api"]) else 0.0
    return FAST_INTERVAL if (DEMO or FAST["using_api"]) else INTERVAL


# ---------------------------------------------------------------- sampling
_demo = {"rssi": -62.0, "n": 0}


def demo_sample():
    _demo["n"] += 1
    n = _demo["n"]
    base = -62 + 6 * math.sin(n / 100.0)
    _demo["rssi"] += (base - _demo["rssi"]) * 0.12 + random.gauss(0, 0.6)
    r = round(_demo["rssi"], 1)
    return {"rssi": r, "sig": round(max(0, min(100, 2 * (r + 100)))), "est": False,
            "rx": 433.3, "tx": 390.0, "ch": "6", "band": "2.4 GHz",
            "radio": "802.11ax", "bssid": "de:ad:be:ef:00:01", "ssid": "DemoNet"}


def demo_ping():
    if random.random() < 0.02:
        return None
    return round(abs(random.gauss(4, 1.5)) + (random.random() < 0.05) * random.uniform(10, 40), 1)


def take_sample():
    t = time.time()
    if DEMO:
        s = demo_sample()
        s["t"] = t
        CONN["ok"] = True
        return s

    # Use the direct Wi-Fi API by default on main mode and in Aim mode (unless --no-wlanapi).
    # Periodically refresh via netsh so adapter list and band name stay up to date.
    refresh_gap = NETSH_REFRESH if LAST_INFO.get("has_conn") else NETSH_REFRESH_FALLBACK
    refresh_due = t - LAST_INFO.get("refreshed", 0.0) >= refresh_gap
    want_fast = not FAST["disabled"]
    if want_fast and not refresh_due:
        s = fast_sample()
        FAST["using_api"] = s is not None
        if s is not None:
            return s
    elif not want_fast:
        FAST["using_api"] = False

    s = {"t": t}
    out = run(["netsh", "wlan", "show", "interfaces"])
    infos = parse_netsh(out)
    with LOCK:
        IFACES[:] = [{"name": i["name"], "state": i.get("state", ""), "ssid": i.get("ssid", ""),
                      "desc": i.get("desc", ""), "guid": i.get("guid", "")} for i in infos]
        DIAG["raw"] = "" if infos else (out.strip()[:500] or "netsh returned nothing")
        if infos and (not CFG["interface"] or CFG["interface"] not in [i["name"] for i in infos]):
            pick = next((i for i in infos if i.get("state", "").lower() == "connected"), infos[0])
            CFG["interface"] = pick["name"]
        iface = CFG["interface"]
    info = next((i for i in infos if i["name"] == iface), None)
    if info and info.get("state", "").lower() == "connected":
        rssi, est = info.get("rssi"), False
        if rssi is None and info.get("signal") is not None:
            rssi, est = info["signal"] / 2 - 100, True
        s.update({"rssi": None if rssi is None else round(rssi, 1), "sig": info.get("signal"),
                  "est": est, "rx": info.get("rx"), "tx": info.get("tx"),
                  "ch": info.get("channel", ""), "band": info.get("band", ""),
                  "radio": info.get("radio", ""), "bssid": info.get("bssid", ""),
                  "ssid": info.get("ssid", "")})
        LAST_INFO.update(
            guid=info.get("guid", ""),
            refreshed=t,
            sample={k: s.get(k) for k in ("ssid", "bssid", "radio", "rx", "tx", "ch", "band")})
        # Let sample_interval() know right away if the fast API is ready for the next cycle
        if want_fast and LAST_INFO.get("guid") and get_api() is not None and not FAST["err"]:
            FAST["using_api"] = True
        else:
            FAST["using_api"] = False
    else:
        s.update({"rssi": None, "sig": None, "ssid": ""})
        LAST_INFO.clear()
        FAST["using_api"] = False
    CONN["ok"] = bool(s.get("ssid"))
    return s


def compact_sample(s):
    """Build a compact sample dict for session recording (no inline ping field)."""
    out = {"t": s["t"], "rssi": s.get("rssi")}
    if s.get("sig") is not None:
        out["sig"] = s["sig"]
    if s.get("est"):
        out["est"] = True
    for k in ("rx", "tx", "band", "ch", "radio", "bssid"):
        v = s.get(k)
        if v is not None and v != "":
            out[k] = v
    return out


def do_ping(target):
    if DEMO:
        return None
    if IS_WIN:
        cmd = ["ping", "-n", "1", "-w", "1000"]
        if NET["ip"] and ":" not in target:
            cmd += ["-S", NET["ip"]]
    else:
        cmd = ["ping", "-c", "1", "-W", "1"]
    try:
        return parse_ping(run(cmd + [target], timeout=4))
    except Exception:
        return None


def pinger():
    """Pings about once a second on its own thread, so a slow or lost ping never delays the
    signal readings. It also refreshes the adapter's IP and router address (ipconfig)."""
    while True:
        t0 = time.time()
        try:
            if not CONN["ok"]:
                time.sleep(0.3)
                continue
            iface = CFG["interface"]
            if not DEMO and iface and time.time() - NET["checked"] > 10:
                NET["checked"] = time.time()
                NET["ip"], NET["gw"] = parse_ipconfig(run(["ipconfig"]), iface)
            target = CFG["target"] or NET["gw"]
            if DEMO:
                v = demo_ping()
            elif target:
                v = do_ping(target)
            else:
                time.sleep(0.5)
                continue
            with LOCK:
                PING["seq"] += 1
                PING["val"] = v
                PING["t"] = time.time()
        except Exception:
            time.sleep(1)
        wait = 1.0 - (time.time() - t0)
        if wait > 0:
            time.sleep(wait)


def sampler():
    global CURRENT
    while True:
        t0 = time.time()
        was = (AIM["on"], AIM["fast"])
        save_target = None
        try:
            s = take_sample()
        except Exception as e:
            s = {"t": t0, "rssi": None, "err": str(e)[:120]}
            with LOCK:
                DIAG["raw"] = "Could not run netsh: " + str(e)[:300]
        with LOCK:
            live_s = dict(s)
            if PING["seq"] != LSEQ["live"]:
                LSEQ["live"] = PING["seq"]
                live_s["ping"] = PING["val"]
            LIVE.append(live_s)
            if AIM["on"]:
                AIMBUF.append(s)
            if CURRENT is not None:
                CURRENT["samples"].append(compact_sample(s))
                if PING["seq"] != LSEQ["rec"]:
                    LSEQ["rec"] = PING["seq"]
                    CURRENT.setdefault("pings", []).append({"t": PING["t"], "val": PING["val"]})
                if CURRENT.get("auto_stop") and time.time() >= CURRENT["auto_stop"]:
                    CURRENT["ended"] = time.time()
                    finished = CURRENT
                    SESSIONS.append(finished)
                    CURRENT = None
                    save_target = finished
                elif t0 - REC["last_save"] >= SAVE_INTERVAL:
                    REC["last_save"] = t0
                    save_target = CURRENT
        if save_target is not None:
            save_session(save_target)
        deadline = t0 + sample_interval()
        while time.time() < deadline and (AIM["on"], AIM["fast"]) == was:
            time.sleep(0.01)


# ---------------------------------------------------------------- nearby network scan
def demo_networks():
    base = [
        ("DemoNet", "de:ad:be:ef:00:01", 6, "2.4", -58, "802.11ax"),
        ("DemoNet", "de:ad:be:ef:00:02", 36, "5", -63, "802.11ax"),
        ("Neighbour-2G", "aa:11:22:33:44:01", 6, "2.4", -66, "802.11n"),
        ("CafeGuest", "aa:11:22:33:44:02", 1, "2.4", -72, "802.11n"),
        ("xfinitywifi", "aa:11:22:33:44:03", 11, "2.4", -78, "802.11n"),
        ("Linksys0412", "aa:11:22:33:44:04", 6, "2.4", -81, "802.11g"),
        ("", "aa:11:22:33:44:05", 3, "2.4", -85, "802.11n"),
        ("Neighbour-5G", "aa:11:22:33:44:06", 36, "5", -70, "802.11ac"),
        ("WorkAP", "aa:11:22:33:44:07", 44, "5", -76, "802.11ac"),
        ("WorkAP", "aa:11:22:33:44:08", 149, "5", -80, "802.11ax"),
    ]
    return [{"ssid": s, "bssid": b, "rssi": round(r + random.uniform(-2, 2), 1), "est": False,
             "ch": ch, "band": bd, "radio": rd, "auth": ""} for s, b, ch, bd, r, rd in base]


def api_networks(guid):
    """Trigger a fresh scan, wait a few seconds for it, then read the list. Uses its own short-lived
    Wi-Fi API handle so it never interferes with the signal sampler."""
    api = WlanApi()
    try:
        try:
            api.scan(guid)
        except Exception:
            pass                    # still fine: we just get the driver's cached list
        time.sleep(3.5)
        return api.bss_list(guid)
    finally:
        api.close()


def scan_job():
    def fin(lst, src, err=""):
        with LOCK:
            SCAN.update(list=lst, src=src, err=err, t=time.time(), busy=False)
    try:
        if DEMO:
            time.sleep(1.2)
            fin(demo_networks(), "demo")
            return
        with LOCK:
            iface = CFG["interface"]
            guid = next((i.get("guid", "") for i in IFACES if i["name"] == iface), "")
        lst, src, err = [], "", ""
        if guid and not FAST["disabled"]:
            try:
                lst, src = api_networks(guid), "api"
            except Exception as e:
                err = "Wi-Fi API scan failed (%s), used netsh instead. " % str(e)[:80]
        if not lst:
            cmd = ["netsh", "wlan", "show", "networks", "mode=bssid"]
            if iface:
                cmd.append("interface=" + iface)
            lst, src = parse_networks(run(cmd, timeout=20)), "netsh"
        if not lst:
            err += ("No networks came back. On Windows 11 Wi-Fi scanning needs Settings, Privacy & security, "
                    "Location to be on. The netsh parser also only understands English Windows.")
        fin(lst, src, err.strip())
    except Exception as e:
        fin([], SCAN["src"], "Scan failed: " + str(e)[:140])


# ---------------------------------------------------------------- direction sweeps
def sweeps_dir():
    return DATA_DIR / "sweeps"


def _sweep_path(sid):
    clean = re.sub(r"[^A-Za-z0-9_-]", "", str(sid))
    return (sweeps_dir() / f"{clean}.json") if clean else None


def save_sweep(s):
    target = _sweep_path(s.get("id", ""))
    if target is None:
        return
    with SAVE_LOCK:
        with LOCK:
            payload = json.dumps(s, separators=(",", ":"))
        target.parent.mkdir(parents=True, exist_ok=True)
        tmp = target.with_suffix(".tmp")
        tmp.write_text(payload, encoding="utf-8")
        tmp.replace(target)


def delete_sweep_file(sid):
    target = _sweep_path(sid)
    if target is None:
        return
    with SAVE_LOCK:
        if target.exists():
            target.unlink()


def load_sweeps():
    d = sweeps_dir()
    if not d.exists():
        return
    loaded = []
    for p in d.glob("*.json"):
        try:
            s = json.loads(p.read_text(encoding="utf-8"))
            if isinstance(s, dict) and s.get("id") and isinstance(s.get("points"), list):
                loaded.append(s)
        except Exception:
            pass
    loaded.sort(key=lambda s: s.get("started", 0))
    SWEEPS.extend(loaded)


# ---------------------------------------------------------------- sessions & config
def save_config():
    with SAVE_LOCK:
        with LOCK:
            payload = json.dumps(CFG, indent=2)
        DATA_DIR.mkdir(exist_ok=True)
        tmp = CONFIG_FILE.with_suffix(".tmp")
        tmp.write_text(payload, encoding="utf-8")
        tmp.replace(CONFIG_FILE)


def load_config():
    if CONFIG_FILE.exists():
        try:
            raw = json.loads(CONFIG_FILE.read_text(encoding="utf-8"))
            if isinstance(raw, dict):
                for k in ("interface", "target", "iperf_server"):
                    if isinstance(raw.get(k), str):
                        v = raw[k].strip()
                        if k == "interface" or not v or HOSTRE.match(v):
                            CFG[k] = v
                if raw.get("weak_dbm") is not None:
                    w = float(raw["weak_dbm"])
                    if -100.0 <= w <= -30.0 and not math.isnan(w):
                        CFG["weak_dbm"] = round(w, 1)
        except Exception:
            pass


def weak_threshold():
    try:
        return float(CFG.get("weak_dbm", WEAK_DBM))
    except (TypeError, ValueError):
        return WEAK_DBM


def sessions_dir():
    return DATA_DIR / "sessions"


def _session_path(sid):
    clean = re.sub(r"[^A-Za-z0-9_-]", "", str(sid))
    return (sessions_dir() / f"{clean}.json") if clean else None


def save_session(s):
    """Persist a single session dict to its own file safely."""
    target = _session_path(s.get("id", ""))
    if target is None:
        return
    with SAVE_LOCK:
        with LOCK:
            payload = json.dumps(s, separators=(",", ":"))
        target.parent.mkdir(parents=True, exist_ok=True)
        tmp = target.with_suffix(".tmp")
        tmp.write_text(payload, encoding="utf-8")
        tmp.replace(target)


def delete_session_file(sid):
    target = _session_path(sid)
    if target is None:
        return
    with SAVE_LOCK:
        if target.exists():
            target.unlink()


def save_sessions():
    """Persist any active recording and completed sessions to per-session files."""
    with LOCK:
        items = list(SESSIONS) + ([CURRENT] if CURRENT else [])
    for s in items:
        save_session(s)


def _finalize_loaded_session(s):
    if not s.get("ended"):
        ts = [x["t"] for x in s.get("samples", [])]
        ps = [p["t"] for p in s.get("pings", [])]
        s["ended"] = max(ts + ps) if (ts or ps) else s["started"]
    return s


def load_sessions():
    # Migrate legacy monolithic sessions.json to per-session files once
    legacy = DATA_DIR / "sessions.json"
    sdir = sessions_dir()
    if legacy.exists():
        try:
            items = json.loads(legacy.read_text(encoding="utf-8"))
            if isinstance(items, list):
                sdir.mkdir(parents=True, exist_ok=True)
                for s in items:
                    if isinstance(s, dict) and s.get("id"):
                        p = _session_path(_finalize_loaded_session(s)["id"])
                        if p is not None and not p.exists():
                            tmp = p.with_suffix(".tmp")
                            tmp.write_text(json.dumps(s, separators=(",", ":")), encoding="utf-8")
                            tmp.replace(p)
                bak = DATA_DIR / "sessions.json.bak"
                legacy.replace(bak)
        except Exception:
            pass
    if sdir.exists():
        loaded = []
        for p in sdir.glob("*.json"):
            try:
                s = json.loads(p.read_text(encoding="utf-8"))
                if isinstance(s, dict) and s.get("id"):
                    loaded.append(_finalize_loaded_session(s))
            except Exception:
                pass
        loaded.sort(key=lambda s: s.get("started", 0))
        SESSIONS.extend(loaded)


def pct(vals, p):
    if not vals:
        return None
    v = sorted(vals)
    return v[min(len(v) - 1, int(round(p * (len(v) - 1))))]


def sample_weights(sm, started, ended):
    """Compute time weight (seconds) represented by each sample so stats are rate-invariant."""
    n = len(sm)
    if n == 0:
        return []
    if n == 1:
        return [max(0.1, ended - started)]
    dts = [max(0.0, sm[i + 1]["t"] - sm[i]["t"]) for i in range(n - 1)]
    w = [0.0] * n
    w[0] = max(0.0, sm[0]["t"] - started) + dts[0] * 0.5
    for i in range(1, n - 1):
        w[i] = (dts[i - 1] + dts[i]) * 0.5
    w[-1] = dts[-1] * 0.5 + max(0.0, ended - sm[-1]["t"])
    if sum(w) <= 0:
        return [1.0] * n
    return w


def weighted_pct(pairs, p):
    """Weighted quantile for (value, weight) pairs."""
    if not pairs:
        return None
    sp = sorted(pairs, key=lambda x: x[0])
    total = sum(w for _, w in sp)
    if total <= 0:
        return pct([v for v, _ in sp], p)
    target = p * total
    cum = 0.0
    for v, w in sp:
        cum += w
        if cum >= target:
            return v
    return sp[-1][0]


def session_pings(s):
    """Return all ping values (ms or None) for both v2 (separate pings) and v1 (inline ping) formats."""
    if "pings" in s:
        return [p.get("val") for p in s["pings"]]
    return [x["ping"] for x in s.get("samples", []) if "ping" in x]


def summarize(s):
    sm = s.get("samples", [])
    end = s.get("ended") or (sm[-1]["t"] if sm else s["started"])
    weights = sample_weights(sm, s["started"], end)
    total_w = sum(weights)

    valid = [(x["rssi"], w) for x, w in zip(sm, weights) if x.get("rssi") is not None]
    rs = [r for r, _ in valid]
    vw = sum(w for _, w in valid)
    if valid and vw > 0:
        mean = sum(r * w for r, w in valid) / vw
        if len(valid) > 1:
            denom = vw - sum(w * w for _, w in valid) / vw
            var = sum(w * (r - mean) ** 2 for r, w in valid) / (denom if denom > 0 else vw)
            sd = round(math.sqrt(max(0.0, var)), 1)
        else:
            sd = None
        p5 = round(weighted_pct(valid, 0.05), 1)
    elif rs:
        mean = statistics.mean(rs)
        sd = round(statistics.stdev(rs), 1) if len(rs) > 1 else None
        p5 = round(pct(rs, 0.05), 1)
    else:
        mean = sd = p5 = None

    thr = weak_threshold()
    if sm and total_w > 0:
        weak_w = sum(w for x, w in zip(sm, weights) if x.get("rssi") is None or x["rssi"] < thr)
        weak_pct = round(100.0 * weak_w / total_w, 1)
    elif sm:
        weak_pct = round(100.0 * sum(1 for x in sm if x.get("rssi") is None or x["rssi"] < thr) / len(sm), 1)
    else:
        weak_pct = None

    roams = 0
    prev_bssid = None
    for x in sm:
        b = (x.get("bssid") or "").strip().lower()
        if b:
            if prev_bssid is not None and b != prev_bssid:
                roams += 1
            prev_bssid = b

    pings = session_pings(s)
    ok = [p for p in pings if p is not None]
    ip = s.get("iperf", [])
    ups = [i["up"] for i in ip if i.get("up") is not None]
    downs = [i["down"] for i in ip if i.get("down") is not None]
    rem = None
    if not s.get("ended") and s.get("auto_stop"):
        rem = max(0, round(s["auto_stop"] - time.time()))
    return {
        "id": s["id"], "label": s["label"], "started": s["started"], "duration": round(end - s["started"]),
        "samples": len(sm), "recording": not s.get("ended"),
        "target_duration": s.get("target_duration"), "remaining": rem,
        "rssi_mean": round(mean, 1) if mean is not None else None,
        "rssi_min": min(rs) if rs else None, "rssi_max": max(rs) if rs else None,
        "rssi_sd": sd,
        "estimated": any(x.get("est") for x in sm),
        "weak_pct": weak_pct,
        "rssi_p5": p5,
        "roams": roams if prev_bssid is not None else None,
        "ping_med": round(statistics.median(ok), 1) if ok else None,
        "ping_p95": round(pct(ok, 0.95), 1) if ok else None,
        "loss": round(100 * (len(pings) - len(ok)) / len(pings), 1) if pings else None,
        "up": round(statistics.mean(ups), 1) if ups else None,
        "down": round(statistics.mean(downs), 1) if downs else None,
        "iperf_runs": len(ip),
    }


def downsample_samples(sm, max_pts):
    """Min-max bucket decimation preserving peaks, dips, and None dropout gaps."""
    n = len(sm)
    if max_pts <= 0 or n <= max_pts:
        return sm
    buckets = max(1, max_pts // 2)
    out = []
    for b in range(buckets):
        lo = (b * n) // buckets
        hi = ((b + 1) * n) // buckets
        if hi <= lo:
            continue
        chunk = sm[lo:hi]
        valid = [(i, x) for i, x in enumerate(chunk) if x.get("rssi") is not None]
        if not valid:
            out.append({"t": chunk[0]["t"], "rssi": None})
            continue
        if len(valid) < len(chunk):
            # Preserve dropout visibility within mixed chunks
            first_none = next(x for x in chunk if x.get("rssi") is None)
            out.append({"t": first_none["t"], "rssi": None})
        min_i, min_x = min(valid, key=lambda iv: iv[1]["rssi"])
        max_i, max_x = max(valid, key=lambda iv: iv[1]["rssi"])
        if min_i == max_i:
            out.append({"t": min_x["t"], "rssi": min_x["rssi"]})
        elif min_i < max_i:
            out.append({"t": min_x["t"], "rssi": min_x["rssi"]})
            out.append({"t": max_x["t"], "rssi": max_x["rssi"]})
        else:
            out.append({"t": max_x["t"], "rssi": max_x["rssi"]})
            out.append({"t": min_x["t"], "rssi": min_x["rssi"]})
    return out


def to_csv(s):
    buf = io.StringIO()
    w = csv.writer(buf)
    w.writerow(["seconds", "rssi_dbm", "signal_pct", "ping_ms", "rx_mbps", "tx_mbps", "band", "channel", "radio", "bssid"])
    sm = s.get("samples", [])
    if "pings" in s:
        ts = [x["t"] for x in sm]
        ping_by_idx = {}
        extra_rows = []
        for p in s["pings"]:
            pt, pv = p["t"], p.get("val")
            cell = pv if pv is not None else "lost"
            if ts:
                pos = bisect.bisect_left(ts, pt)
                cands = []
                for idx in (pos - 1, pos, pos + 1, pos - 2, pos + 2):
                    if 0 <= idx < len(ts):
                        cands.append((abs(ts[idx] - pt), idx))
                cands.sort()
                chosen = next((idx for dist, idx in cands if dist <= 1.0 and idx not in ping_by_idx), None)
                if chosen is not None:
                    ping_by_idx[chosen] = cell
                    continue
            extra_rows.append((pt, {}, cell))
        rows = [(x["t"], x, ping_by_idx.get(i, "")) for i, x in enumerate(sm)]
        if extra_rows:
            rows.extend(extra_rows)
            rows.sort(key=lambda r: r[0])
        for t, x, pcell in rows:
            w.writerow([round(t - s["started"], 2), x.get("rssi", "") if x.get("rssi") is not None else "",
                        x.get("sig", ""), pcell, x.get("rx", ""), x.get("tx", ""),
                        x.get("band", ""), x.get("ch", ""), x.get("radio", ""), x.get("bssid", "")])
    else:
        for x in sm:
            w.writerow([round(x["t"] - s["started"], 2), x.get("rssi", "") if x.get("rssi") is not None else "",
                        x.get("sig", ""),
                        x.get("ping", "") if x.get("ping") is not None else ("lost" if "ping" in x else ""),
                        x.get("rx", ""), x.get("tx", ""), x.get("band", ""), x.get("ch", ""),
                        x.get("radio", ""), x.get("bssid", "")])
    return buf.getvalue()


# ---------------------------------------------------------------- iperf3
def find_iperf():
    p = shutil.which("iperf3")
    if p:
        return p
    for name in ("iperf3.exe", "iperf3"):
        if (HERE / name).exists():
            return str(HERE / name)
    return None


def iperf_job(server):
    def setmsg(status, msg):
        with LOCK:
            IPERF["status"], IPERF["message"] = status, msg
    try:
        if DEMO:
            setmsg("running", "Testing upload...")
            time.sleep(2)
            setmsg("running", "Testing download...")
            time.sleep(2)
            res = {"t": time.time(), "up": round(random.uniform(60, 90), 1),
                   "down": round(random.uniform(80, 120), 1), "retr": random.randint(0, 20)}
        else:
            exe = find_iperf()
            if not exe:
                setmsg("error", "iperf3 not found. Put iperf3.exe next to this script or on PATH.")
                return
            res = {"t": time.time(), "up": None, "down": None, "retr": None}
            for rev in (False, True):
                setmsg("running", "Testing download..." if rev else "Testing upload...")
                cmd = [exe, "-c", server, "-t", "10", "-J"] + (["-R"] if rev else [])
                out = run(cmd, timeout=40)
                j = json.loads(out)
                if "error" in j:
                    setmsg("error", j["error"][:160])
                    return
                end = j["end"]
                if rev:
                    res["down"] = round(end["sum_received"]["bits_per_second"] / 1e6, 1)
                else:
                    res["up"] = round(end["sum_sent"]["bits_per_second"] / 1e6, 1)
                    res["retr"] = end["sum_sent"].get("retransmits")
        save_target = None
        with LOCK:
            IPERF["last"] = res
            if CURRENT is not None:
                CURRENT.setdefault("iperf", []).append(res)
                save_target = CURRENT
        if save_target is not None:
            save_session(save_target)
        setmsg("idle", "Done")
    except Exception as e:
        setmsg("error", "iperf3 failed: " + str(e)[:140])


# ---------------------------------------------------------------- web
class H(BaseHTTPRequestHandler):
    server_version = "WiFiTester"

    def log_message(self, *a):
        pass

    def _host_ok(self):
        return (self.headers.get("Host") or "").rsplit(":", 1)[0] in ("127.0.0.1", "localhost")

    def _send(self, code, body, ctype="application/json", extra=None):
        if isinstance(body, (dict, list)):
            body = json.dumps(body)
        if isinstance(body, str):
            body = body.encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        for k, v in (extra or {}).items():
            self.send_header(k, v)
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):
        if not self._host_ok():
            return self._send(403, {"error": "bad host"})
        p = self.path.split("?")[0]
        if p == "/":
            return self._send(200, PAGE, "text/html; charset=utf-8")
        with LOCK:
            if p == "/api/state":
                return self._send(200, {
                    "now": time.time(), "demo": DEMO, "interfaces": IFACES, "config": CFG,
                    "gateway": NET["gw"], "diag": DIAG["raw"], "aim": AIM["on"],
                    "iperf": IPERF, "iperf_available": DEMO or bool(find_iperf()),
                    "recent": [],      # the page gets its live samples from /api/live?src=main
                    "recording": summarize(CURRENT) if CURRENT else None})
            if p == "/api/live":
                q = parse_qs(urlparse(self.path).query)
                try:
                    since = float(q.get("since", ["0"])[0])
                except ValueError:
                    since = 0.0
                main = q.get("src", [""])[0] == "main"
                mode = "demo" if DEMO else ("api" if FAST["using_api"] else "netsh")
                buf = LIVE if main else AIMBUF
                limit = 3500 if main else 800
                return self._send(200, {
                    "now": time.time(), "mode": mode, "err": FAST["err"],
                    "samples": [x for x in buf if x["t"] > since][-limit:]})
            if p == "/api/sessions":
                return self._send(200, [summarize(s) for s in reversed(SESSIONS)])
            if p == "/api/sweeps":
                return self._send(200, list(reversed(SWEEPS)))
            if p == "/api/networks":
                cur = LIVE[-1] if LIVE else {}
                own_b = str(cur.get("bssid") or "").lower()
                nets = [dict(n, own=bool(own_b) and n.get("bssid") == own_b) for n in SCAN["list"]]
                return self._send(200, {
                    "busy": SCAN["busy"], "t": SCAN["t"], "now": time.time(), "src": SCAN["src"],
                    "err": SCAN["err"], "networks": nets,
                    "own": {"bssid": own_b, "ssid": cur.get("ssid", ""), "ch": cur.get("ch", "")}})
            m = re.match(r"^/api/session/(\d+)$", p)
            if m:
                s = next((x for x in SESSIONS if x["id"] == m.group(1)), None)
                if not s:
                    return self._send(404, {"error": "not found"})
                q = parse_qs(urlparse(self.path).query)
                try:
                    max_pts = int(q.get("max_pts", ["0"])[0])
                except ValueError:
                    max_pts = 0
                try:
                    max_t = float(q.get("max_t", ["0"])[0])
                except ValueError:
                    max_t = 0.0
                all_sm = s.get("samples", [])
                sm = [x for x in all_sm if x["t"] <= s["started"] + max_t] if max_t > 0 else all_sm
                if max_pts > 0 and len(sm) > max_pts:
                    return self._send(200, {**s, "total_samples": len(all_sm), "samples": downsample_samples(sm, max_pts)})
                return self._send(200, {**s, "total_samples": len(all_sm), "samples": sm})
            m = re.match(r"^/api/export/(\d+)$", p)
            if m:
                s = next((x for x in SESSIONS if x["id"] == m.group(1)), None)
                if not s:
                    return self._send(404, {"error": "not found"})
                name = re.sub(r"[^A-Za-z0-9._-]+", "_", s["label"]) or "session"
                return self._send(200, to_csv(s), "text/csv", {"Content-Disposition": f'attachment; filename="{name}.csv"'})
        self._send(404, {"error": "not found"})

    def do_POST(self):
        global CURRENT
        if not self._host_ok() or self.headers.get("X-WT") != "1":
            return self._send(403, {"error": "forbidden"})
        try:
            n = int(self.headers.get("Content-Length") or 0)
            body = json.loads(self.rfile.read(n) or b"{}")
        except Exception:
            return self._send(400, {"error": "bad json"})
        p = self.path
        save_target = None
        delete_id = None
        sweep_target = None
        sweep_delete = None
        need_save_cfg = False
        resp = None
        with LOCK:
            if p == "/api/config":
                for k in ("target", "iperf_server"):
                    if k in body:
                        v = str(body[k]).strip()
                        if v and not HOSTRE.match(v):
                            return self._send(400, {"error": "invalid " + k})
                        CFG[k] = v
                if "weak_dbm" in body:
                    try:
                        w = float(body["weak_dbm"])
                        if not (-100.0 <= w <= -30.0) or math.isnan(w):
                            raise ValueError
                        CFG["weak_dbm"] = round(w, 1)
                    except Exception:
                        return self._send(400, {"error": "invalid weak_dbm (-100 to -30)"})
                if "interface" in body and (DEMO or body["interface"] in [i["name"] for i in IFACES]):
                    if CFG["interface"] != body["interface"]:
                        CFG["interface"] = body["interface"]
                        NET.update({"ip": "", "gw": "", "checked": 0})
                        LAST_INFO.clear()
                        FAST["using_api"] = False
                need_save_cfg = True
                resp = dict(CFG)
            if p == "/api/aim":
                on = bool(body.get("on"))
                if on and not AIM["on"]:
                    AIMBUF.clear()
                AIM["on"] = on
                AIM["fast"] = bool(body.get("fast"))
                return self._send(200, {"ok": True, "on": on})
            if p == "/api/start":
                if CURRENT is None:
                    LSEQ["rec"] = PING["seq"]
                    REC["last_save"] = time.time()
                    label = re.sub(r"\s+", " ", str(body.get("label", "")).strip())[:60] or "Untitled test"
                    try:
                        dur = float(body.get("duration") or 0)
                        if not (0.0 <= dur <= 86400.0) or math.isnan(dur):
                            raise ValueError
                    except Exception:
                        return self._send(400, {"error": "invalid duration"})
                    now_t = time.time()
                    CURRENT = {"id": str(int(now_t * 1000)), "version": 2, "label": label,
                               "started": now_t, "ended": None, "samples": [], "pings": [],
                               "iperf": [], "interface": CFG["interface"]}
                    if dur > 0:
                        CURRENT["target_duration"] = round(dur)
                        CURRENT["auto_stop"] = now_t + dur
                return self._send(200, {"ok": True})
            if p == "/api/stop":
                if CURRENT is not None:
                    CURRENT["ended"] = time.time()
                    finished = CURRENT
                    SESSIONS.append(finished)
                    CURRENT = None
                    save_target = finished
                resp = {"ok": True}
            if p == "/api/rename":
                sid = str(body.get("id", ""))
                label = re.sub(r"\s+", " ", str(body.get("label", "")).strip())[:60]
                if not label:
                    return self._send(400, {"error": "Label cannot be empty"})
                target = next((s for s in SESSIONS if s["id"] == sid), None)
                if target is None and CURRENT is not None and CURRENT["id"] == sid:
                    target = CURRENT
                if target is None:
                    return self._send(404, {"error": "not found"})
                target["label"] = label
                save_target = target
                resp = {"ok": True, "id": sid, "label": label}
            if p == "/api/delete":
                sid = str(body.get("id", ""))
                SESSIONS[:] = [s for s in SESSIONS if s["id"] != sid]
                delete_id = sid
                resp = {"ok": True}
            if p == "/api/scan":
                if not SCAN["busy"]:
                    SCAN["busy"] = True
                    threading.Thread(target=scan_job, daemon=True).start()
                return self._send(200, {"ok": True})
            if p == "/api/sweep/save":
                pts = body.get("points")
                if not isinstance(pts, list) or not pts or len(pts) > 1440:
                    return self._send(400, {"error": "no points to save"})
                clean = []
                try:
                    for q in pts:
                        b, r = float(q["b"]) % 360.0, float(q["rssi"])
                        if math.isnan(b) or math.isnan(r) or not (-120.0 <= r <= 0.0):
                            raise ValueError
                        clean.append({"b": round(b, 1), "rssi": round(r, 1), "t": float(q.get("t") or 0),
                                      "bssid": str(q.get("bssid", ""))[:20], "ch": str(q.get("ch", ""))[:6]})
                except Exception:
                    return self._send(400, {"error": "bad point data"})
                label = re.sub(r"\s+", " ", str(body.get("label", "")).strip())[:60] or "Untitled sweep"
                now_t = time.time()
                sw = {"id": str(int(now_t * 1000)), "label": label, "started": now_t,
                      "interface": CFG["interface"], "points": clean}
                SWEEPS.append(sw)
                sweep_target = sw
                resp = {"ok": True, "id": sw["id"]}
            if p == "/api/sweep/delete":
                sid = str(body.get("id", ""))
                SWEEPS[:] = [s for s in SWEEPS if s["id"] != sid]
                sweep_delete = sid
                resp = {"ok": True}
            if p == "/api/iperf":
                server = CFG["iperf_server"]
                if not server:
                    return self._send(400, {"error": "Set an iperf3 server address first"})
                if IPERF["status"] == "running":
                    return self._send(409, {"error": "already running"})
                IPERF["status"], IPERF["message"] = "running", "Starting..."
                threading.Thread(target=iperf_job, args=(server,), daemon=True).start()
                return self._send(200, {"ok": True})
        if resp is not None:
            if need_save_cfg:
                save_config()
            if save_target is not None:
                save_session(save_target)
            if delete_id is not None:
                delete_session_file(delete_id)
            if sweep_target is not None:
                save_sweep(sweep_target)
            if sweep_delete is not None:
                delete_sweep_file(sweep_delete)
            return self._send(200, resp)
        self._send(404, {"error": "not found"})


PAGE = r"""<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>Link Tester</title>
<script>try{var t=localStorage.getItem('wt-theme');if(t==='light'||t==='dark')document.documentElement.setAttribute('data-theme',t)}catch(e){}</script>
<style>
:root{color-scheme:light;--bg:#f5f6f8;--panel:#fff;--ink:#14171f;--mute:#667085;--line:#e4e7ec;--acc:#3b6cf6;--accink:#fff;
--good:#13a05b;--ok:#6aa91f;--warn:#d98a0b;--bad:#d64545;--grid:#e9ecf1;--chip:#eef1f6;--shadow:0 1px 2px rgba(16,24,40,.06)}
@media (prefers-color-scheme:dark){:root:not([data-theme=light]){color-scheme:dark;--bg:#0f1218;--panel:#171b23;--ink:#e8ebf2;--mute:#8d96a8;--line:#272d39;--acc:#6b93ff;--accink:#0b1020;
--good:#35c47d;--ok:#9acd4c;--warn:#f0a93a;--bad:#f06b6b;--grid:#222834;--chip:#202633;--shadow:none}}
:root[data-theme=dark]{color-scheme:dark;--bg:#0f1218;--panel:#171b23;--ink:#e8ebf2;--mute:#8d96a8;--line:#272d39;--acc:#6b93ff;--accink:#0b1020;
--good:#35c47d;--ok:#9acd4c;--warn:#f0a93a;--bad:#f06b6b;--grid:#222834;--chip:#202633;--shadow:none}
*{box-sizing:border-box}
body{margin:0;background:var(--bg);color:var(--ink);font:14px/1.45 ui-sans-serif,system-ui,"Segoe UI Variable","Segoe UI",Roboto,sans-serif}
header{display:flex;align-items:center;gap:12px;padding:14px 20px;background:var(--panel);border-bottom:1px solid var(--line);flex-wrap:wrap}
.brand{font-weight:650;font-size:16px;letter-spacing:-.01em;display:flex;align-items:center;gap:9px}
.dot{width:10px;height:10px;border-radius:50%;background:var(--mute)}
.dot.on{background:var(--good);box-shadow:0 0 0 4px color-mix(in srgb,var(--good) 25%,transparent)}
.sp{flex:1}
main{max-width:1100px;margin:0 auto;padding:18px 16px 60px;display:grid;gap:16px}
.pill{background:var(--chip);border-radius:999px;padding:5px 12px;color:var(--mute);font-size:13px}
select,input{font:inherit;color:var(--ink);background:var(--panel);border:1px solid var(--line);border-radius:8px;padding:7px 10px;min-width:0}
input:focus,select:focus{outline:2px solid color-mix(in srgb,var(--acc) 45%,transparent);border-color:var(--acc)}
button{font:inherit;font-weight:550;border:1px solid var(--line);background:var(--panel);color:var(--ink);border-radius:8px;padding:7px 14px;cursor:pointer}
button:hover{background:var(--chip)}
button.pri{background:var(--acc);color:var(--accink);border-color:var(--acc)}
button.pri:hover{filter:brightness(1.07);background:var(--acc)}
button.rec{background:var(--bad);border-color:var(--bad);color:#fff}
button:disabled{opacity:.5;cursor:default}
.cards{display:grid;grid-template-columns:repeat(4,1fr);gap:12px}
.card,.panel{background:var(--panel);border:1px solid var(--line);border-radius:12px;box-shadow:var(--shadow)}
.card{padding:14px 16px}.panel{padding:16px}
.k{color:var(--mute);font-size:12px;text-transform:uppercase;letter-spacing:.06em}
.v{font-size:30px;font-weight:650;letter-spacing:-.02em;margin-top:2px;font-variant-numeric:tabular-nums}
.v small{font-size:14px;font-weight:500;color:var(--mute);margin-left:3px}
.sub{color:var(--mute);font-size:12.5px;min-height:18px}
.good{color:var(--good)}.ok{color:var(--ok)}.warn{color:var(--warn)}.bad{color:var(--bad)}
h2{font-size:14px;margin:0 0 10px;font-weight:650}
canvas{width:100%;display:block}
#c1{height:230px}#c2{height:90px;margin-top:6px}#c3{height:230px}
.row{display:grid;grid-template-columns:1fr 1fr;gap:16px}
.ctl{display:flex;gap:8px;flex-wrap:wrap;align-items:center;margin-bottom:8px}
.ctl input{flex:1;min-width:150px}
.note{color:var(--mute);font-size:12.5px}
.sess{display:flex;gap:12px;align-items:center;padding:10px 0;border-top:1px solid var(--line)}
.sess:first-of-type{border-top:0}
.sess .t{flex:1;min-width:0}.sess b{font-weight:600}
.sess .m{color:var(--mute);font-size:12.5px;font-variant-numeric:tabular-nums}
.sess input[type=checkbox]{width:17px;height:17px;accent-color:var(--acc)}
table{border-collapse:collapse;width:100%;font-variant-numeric:tabular-nums}
th,td{text-align:right;padding:7px 10px;border-top:1px solid var(--line)}
th:first-child,td:first-child{text-align:left;color:var(--mute)}
thead th{border-top:0;font-weight:600}
.d{font-size:12px;margin-left:6px}
.sw{display:inline-block;width:10px;height:10px;border-radius:3px;margin-right:6px}
.empty{color:var(--mute);padding:8px 0}
.banner{background:color-mix(in srgb,var(--warn) 16%,var(--panel));border:1px solid color-mix(in srgb,var(--warn) 40%,var(--line));padding:8px 12px;border-radius:10px;font-size:13px}
.scroll{overflow-x:auto}
header button{padding:6px 12px}
#aim{position:fixed;inset:0;z-index:50;background:var(--bg);display:flex;flex-direction:column;padding:16px;overflow:auto}
#aim[hidden]{display:none}
.aimtop{display:flex;gap:12px;align-items:center;flex-wrap:wrap}
.aimtop label{display:flex;gap:6px;align-items:center;cursor:pointer;color:var(--mute)}
.aimtop select{padding:5px 8px}
.aimtop input[type=range]{width:90px;padding:0;accent-color:var(--acc)}
.aimmain{flex:1;display:flex;flex-direction:column;justify-content:center;max-width:900px;width:100%;margin:0 auto;gap:12px;text-align:center}
.aimnum{font-size:clamp(72px,22vw,210px);font-weight:700;letter-spacing:-.04em;line-height:1;font-variant-numeric:tabular-nums}
.aimnum small{font-size:.2em;font-weight:500;color:var(--mute);letter-spacing:0;margin-left:8px}
.aimq{font-size:20px;font-weight:600;min-height:28px}
.meter{position:relative;height:30px;border-radius:15px;overflow:hidden;background:linear-gradient(90deg,var(--bad) 0%,var(--bad) 15%,var(--warn) 35%,var(--ok) 55%,var(--good) 75%)}
.meter .mask{position:absolute;top:0;bottom:0;right:0;background:var(--panel);opacity:.88;transition:width .25s}
.meter .peak{position:absolute;top:0;bottom:0;width:4px;margin-left:-2px;background:var(--ink);transition:left .25s}
.aimscale{display:flex;justify-content:space-between;color:var(--mute);font-size:12px}
.aimpeaktxt{font-size:18px;min-height:26px}
#c4{height:150px}
.nets{max-height:300px;overflow:auto}
.nets td,.nets th{padding:5px 10px}
.nets td:first-child{color:var(--ink)}
tr.you{background:color-mix(in srgb,var(--acc) 10%,transparent)}
.tag{display:inline-block;font-size:11px;font-weight:600;background:var(--acc);color:var(--accink);border-radius:6px;padding:0 6px;margin-left:6px}
.sbar{display:inline-block;height:6px;border-radius:3px;background:var(--acc);vertical-align:middle;margin-right:6px}
#c5{height:200px}
#c6{height:340px;max-width:340px;margin:0 auto}
.sweep{text-align:left;margin-top:6px}
.sweep .note{white-space:pre-line}
.roamwarn{background:color-mix(in srgb,var(--bad) 18%,var(--panel));border:1px solid color-mix(in srgb,var(--bad) 50%,var(--line));padding:10px 14px;border-radius:10px;font-weight:600}
.roamwarn[hidden]{display:none}
@media (max-width:820px){.cards{grid-template-columns:repeat(2,1fr)}.row{grid-template-columns:1fr}}
</style></head>
<body>
<header>
  <div class="brand"><span class="dot" id="dot"></span>Link Tester</div>
  <div class="sp"></div>
  <button id="aimbtn" title="Full-screen signal meter for pointing the antenna">Aim mode</button>
  <button id="theme" title="Switch between automatic, light and dark colours"></button>
  <span class="pill" id="conn">Starting...</span>
  <select id="iface" title="Wi-Fi adapter to measure"></select>
</header>
<main>
  <div id="demo" class="banner" hidden>Demo mode: these numbers are made up. Run without --demo on Windows for real readings.</div>
  <div id="diag" class="banner" hidden></div>

  <section class="cards">
    <div class="card"><div class="k">Signal</div><div class="v" id="s-rssi">--</div><div class="sub" id="s-q"></div></div>
    <div class="card"><div class="k">Latency</div><div class="v" id="s-ping">--</div><div class="sub" id="s-ping2"></div></div>
    <div class="card"><div class="k">Weak spots</div><div class="v" id="s-weak">--</div><div class="sub" id="s-weak2"></div></div>
    <div class="card"><div class="k">Packet loss</div><div class="v" id="s-loss">--</div><div class="sub" id="s-loss2"></div></div>
  </section>

  <section class="panel">
    <h2>Live signal <span class="note" id="livemeta">last 5 minutes</span></h2>
    <canvas id="c1"></canvas>
    <canvas id="c2"></canvas>
  </section>

  <section class="panel">
    <div class="ctl" style="justify-content:space-between;margin-bottom:4px">
      <h2 style="margin:0">Nearby networks <span class="note" id="netmeta"></span></h2>
      <div style="display:flex;gap:8px;align-items:center">
        <select id="netband" title="Band shown in the channel chart"></select>
        <button id="scanbtn">Scan now</button>
      </div>
    </div>
    <div class="note" id="netmsg"></div>
    <div class="scroll nets"><table id="nettbl"></table></div>
    <h2 style="margin-top:14px">Channel congestion <span class="note" id="chmeta"></span></h2>
    <canvas id="c5"></canvas>
    <div class="note" id="chtxt"></div>
  </section>

  <section class="row">
    <div class="panel">
      <h2>Record a test</h2>
      <div class="ctl">
        <input id="label" placeholder="Label, e.g. Stock antenna at 50 m" maxlength="60">
        <select id="recdur" title="Optional auto-stop recording timer">
          <option value="0">Manual stop</option>
          <option value="30">30s</option>
          <option value="60">1 min</option>
          <option value="120">2 min</option>
          <option value="300">5 min</option>
        </select>
        <button id="rec" class="pri">Start</button>
      </div>
      <div class="note" id="recinfo">Hold the antenna steady and record at least a minute. Name each test so you can compare later.</div>
      <div class="ctl" style="margin-top:12px">
        <input id="target" placeholder="Ping target (blank = router)">
        <select id="weakthr" title="Signal level below this counts as a weak spot">
          <option value="-60">-60 dBm (strict)</option>
          <option value="-65">-65 dBm</option>
          <option value="-70">-70 dBm (default)</option>
          <option value="-75">-75 dBm</option>
          <option value="-80">-80 dBm (long range)</option>
        </select>
      </div>
      <div class="note" id="gw"></div>
    </div>
    <div class="panel">
      <h2>Throughput (iperf3)</h2>
      <div class="ctl">
        <input id="isrv" placeholder="iperf3 server IP, e.g. 192.168.1.50">
        <button id="irun">Run test</button>
      </div>
      <div class="note" id="imsg">Needs iperf3 running as a server (<code>iperf3 -s</code>) on another device on the same network. Takes about 25 seconds. Results are saved into the recording if one is active.</div>
      <div class="v" id="ires" style="font-size:20px;margin-top:10px"></div>
    </div>
  </section>

  <section class="panel">
    <div class="ctl" style="justify-content:space-between;margin-bottom:4px">
      <h2 style="margin:0">Saved tests</h2>
      <button id="cmplast" title="Select the most recent test and the one before it" disabled>Compare latest two</button>
    </div>
    <div id="sessions"><div class="empty">Nothing recorded yet.</div></div>
  </section>

  <section class="panel" id="cmp" hidden>
    <div class="ctl" style="justify-content:space-between;margin-bottom:8px">
      <h2 style="margin:0">Compare</h2>
      <div style="display:flex;gap:8px;align-items:center">
        <label class="note" for="cmplim">Chart length</label>
        <select id="cmplim" title="Limit the comparison chart time length">
          <option value="0">Full length</option>
          <option value="30">First 30s</option>
          <option value="60">First 1 min</option>
          <option value="120">First 2 min</option>
          <option value="300">First 5 min</option>
          <option value="600">First 10 min</option>
          <option value="-1">Shortest test</option>
        </select>
      </div>
    </div>
    <div class="scroll"><table id="ct"></table></div>
    <canvas id="c3" style="margin-top:14px;cursor:crosshair"></canvas>
    <div class="note" id="c3hover" style="margin-top:6px;min-height:18px">Move pointer over the chart to inspect values at a specific time.</div>
    <div class="note" style="margin-top:4px">Signal over time since each recording started. Higher (closer to 0) is better.</div>
  </section>
</main>
<div id="aim" hidden>
  <div class="aimtop"><b>Aim mode</b><span class="note" id="aimssid"></span><div class="sp"></div>
    <label>Sound <select id="aimsound">
      <option value="off">Off</option><option value="pitch">Pitch beeps</option><option value="clicks">Clicks</option>
      <option value="tone">Continuous tone</option><option value="peak">Peak chirp</option><option value="voice">Voice</option></select></label>
    <label>Speed <select id="aimspeed"><option value="normal">Normal</option><option value="fast">Fast (experimental)</option></select></label>
    <label>Volume <input type="range" id="aimvol" min="0" max="100" value="50"></label>
    <button id="aimlockbtn" title="Lock to the access point you are connected to right now">Lock AP</button>
    <button id="aimreset">Reset peak</button><button id="aimexit" class="pri">Exit</button></div>
  <div class="aimmain">
    <div class="roamwarn" id="aimroam" hidden></div>
    <div class="aimnum" id="aimnum">--</div>
    <div class="aimq" id="aimq"></div>
    <div class="meter"><div class="mask" id="aimmask"></div><div class="peak" id="aimpeak"></div></div>
    <div class="aimscale"><span>-90</span><span>-70</span><span>-50</span><span>-30 dBm</span></div>
    <div class="aimpeaktxt" id="aimpeaktxt"></div>
    <div class="note" id="aimlocktxt"></div>
    <canvas id="c4"></canvas>
    <div class="panel sweep">
      <h2>Direction sweep</h2>
      <div class="ctl">
        <label class="note">Bearing <input id="swbear" type="number" step="1" value="0" style="width:80px"></label>
        <label class="note">Step <input id="swstep" type="number" step="5" value="15" style="width:70px"></label>
        <button id="swlog" class="pri" title="Average the last 1.5 s of readings and log them at this bearing">Log reading (Space)</button>
        <button id="swundo">Undo</button><button id="swclear">Clear</button>
      </div>
      <canvas id="c6"></canvas>
      <div class="note" id="swinfo"></div>
      <div class="ctl" style="margin-top:8px">
        <input id="swlabel" placeholder="Name this sweep, e.g. Yagi at 20 m" maxlength="60">
        <button id="swsave">Save sweep</button>
        <select id="swover" title="Draw a saved sweep on top for comparison"></select>
        <button id="swdel">Delete overlay</button>
        <button id="swcsv" title="Download the current sweep and the overlay as CSV">Export CSV</button>
        <button id="swpng" title="Download the polar plot as an image">Save PNG</button>
      </div>
      <div class="note">Rotate the antenna by your step, press Space, repeat. Bearing 0 is straight ahead (or north if you use a compass); it advances by the step after each log. Saving clears the current sweep and shows it as the overlay, so you can sweep the next antenna against it.</div>
    </div>
    <div class="note" id="aimhint"></div>
    <div class="note" id="aimrate"></div>
    <div class="note">Turn the antenna slowly and wait for the number to settle. Pings and any active recording continue in the background.</div>
  </div>
</div>
<script>
const $=id=>document.getElementById(id);
let ST=null,SES=[],SEL=new Set(),CACHE={},MAIN={buf:[],lastT:0,now:0,mode:'',err:''},CMP_CHART=null,CMP_HOVER=null,CMP_RAF=0;
const COLORS=['#3b6cf6','#e8590c','#13a05b','#a855f7','#d6336c'];
async function api(p,b){const r=await fetch(p,b?{method:'POST',headers:{'Content-Type':'application/json','X-WT':'1'},body:JSON.stringify(b)}:{});return r.json()}
const css=n=>getComputedStyle(document.documentElement).getPropertyValue(n).trim();
function qual(r){if(r==null)return['No signal','bad'];if(r>=-60)return['Excellent','good'];if(r>=-70)return['Good','ok'];if(r>=-80)return['Marginal','warn'];return['Poor','bad']}
const f1=v=>v==null?'--':(Math.round(v*10)/10).toString();
function fmtDur(s){s=Math.round(s);const m=Math.floor(s/60);return m?m+'m '+(s%60)+'s':s+'s'}

function timeWeightedStats(win,thr){
  const n=win.length;
  if(!n)return null;
  const w=new Array(n);
  if(n===1){w[0]=1}
  else{
    const dts=new Array(n-1);
    for(let i=0;i<n-1;i++)dts[i]=Math.max(0,win[i+1].t-win[i].t);
    w[0]=dts[0];
    for(let i=1;i<n-1;i++)w[i]=(dts[i-1]+dts[i])*0.5;
    w[n-1]=dts[n-2];
  }
  let tw=0,ww=0;const valid=[];
  for(let i=0;i<n;i++){
    const wi=w[i],x=win[i];
    tw+=wi;
    if(x.rssi==null||x.rssi<thr)ww+=wi;
    else valid.push([x.rssi,wi]);
  }
  const wp=tw>0?(100*ww/tw):(100*win.filter(x=>x.rssi==null||x.rssi<thr).length/n);
  let p5=null;
  if(valid.length){
    valid.sort((a,b)=>a[0]-b[0]);
    const vw=valid.reduce((a,b)=>a+b[1],0);
    if(vw>0){
      const target=0.05*vw;let cum=0;
      for(const[r,wi]of valid){cum+=wi;if(cum>=target){p5=r;break}}
      if(p5==null)p5=valid[valid.length-1][0];
    }else{p5=valid[Math.min(valid.length-1,Math.round(.05*(valid.length-1)))][0]}
  }
  return{wp,p5};
}

function chart(cv,o){
  const dpr=window.devicePixelRatio||1,w=cv.clientWidth,h=cv.clientHeight;
  cv.width=w*dpr;cv.height=h*dpr;const c=cv.getContext('2d');c.scale(dpr,dpr);
  const L=o.left??44,R=22,T=6,B=o.noX?6:20,pw=w-L-R,ph=h-T-B;
  const X=x=>L+(x-o.x[0])/(o.x[1]-o.x[0])*pw,Y=y=>T+(1-(y-o.y[0])/(o.y[1]-o.y[0]))*ph;
  (o.bands||[]).forEach(b=>{c.fillStyle=css(b[2]);c.globalAlpha=.10;
    const y1=Y(Math.min(b[1],o.y[1])),y0=Y(Math.max(b[0],o.y[0]));c.fillRect(L,y1,pw,y0-y1);c.globalAlpha=1});
  c.font='11px system-ui,sans-serif';c.fillStyle=css('--mute');c.strokeStyle=css('--grid');c.lineWidth=1;
  (o.yt||[]).forEach(y=>{const py=Math.round(Y(y))+.5;c.beginPath();c.moveTo(L,py);c.lineTo(w-R,py);c.stroke();
    c.textAlign='right';c.textBaseline='middle';c.fillText(o.yf?o.yf(y):y,L-6,py)});
  if(!o.noX){c.textAlign='center';c.textBaseline='top';(o.xt||[]).forEach(x=>{c.fillText(o.xf(x),X(x),h-B+5)})}
  c.save();c.beginPath();c.rect(L,T,pw,ph);c.clip();
  (o.series||[]).forEach(s=>{c.strokeStyle=s.color;c.lineWidth=s.w||1.8;c.lineJoin='round';c.beginPath();let pen=false;
    s.pts.forEach(p=>{if(p[1]==null){pen=false;return}const px=X(p[0]),py=Y(p[1]);if(!pen){c.moveTo(px,py);pen=true}else c.lineTo(px,py)});c.stroke()});
  (o.marks||[]).forEach(x=>{c.strokeStyle=css('--bad');c.lineWidth=2;c.beginPath();c.moveTo(X(x),T+ph-8);c.lineTo(X(x),T+ph);c.stroke()});
  if(o.hoverX!=null){
    const hx=X(o.hoverX);
    c.strokeStyle=css('--mute');c.lineWidth=1;c.setLineDash([4,3]);c.beginPath();c.moveTo(hx,T);c.lineTo(hx,T+ph);c.stroke();c.setLineDash([]);
    (o.hoverPts||[]).forEach(hp=>{if(hp.y==null)return;c.fillStyle=hp.color;c.strokeStyle=css('--panel');c.lineWidth=2;
      c.beginPath();c.arc(X(hp.x),Y(hp.y),4,0,Math.PI*2);c.fill();c.stroke()});
  }
  c.restore();
}

function render(){
  if(!ST)return;
  const live=ST.recent[ST.recent.length-1]||{};
  $('demo').hidden=!ST.demo;
  // interface list
  const sel=$('iface');
  if(document.activeElement!==sel){
    const label=i=>i.name+(i.desc?' - '+i.desc:'')+(i.state&&i.state.toLowerCase()!=='connected'?' ('+i.state+')':'');
    const sig=ST.interfaces.map(label).join('|')+'>'+ST.config.interface;
    if(sel.dataset.sig!==sig){sel.dataset.sig=sig;sel.innerHTML='';
      if(!ST.interfaces.length){const o=document.createElement('option');o.textContent='No Wi-Fi adapters found';sel.appendChild(o);sel.disabled=true}
      else{sel.disabled=false;ST.interfaces.forEach(i=>{const o=document.createElement('option');o.value=i.name;o.textContent=label(i);sel.appendChild(o)});
        sel.value=ST.config.interface}}}
  const dg=$('diag');dg.hidden=!(ST.diag&&!ST.demo);
  if(!dg.hidden)dg.innerHTML='<b>No Wi-Fi adapters were found.</b> Windows said: <code></code><br>Check that the USB adapter is plugged in and its driver is installed. On Windows 11, Wi-Fi details can need <i>Settings, Privacy &amp; security, Location</i> to be switched on. Then run <code>python wifi_tester.py --diagnose</code> and send me the output.',dg.querySelector('code').textContent=ST.diag;
  const on=!!live.ssid;
  $('dot').className='dot'+(on?' on':'');
  $('conn').textContent=on?`${live.ssid}${live.band?' · '+live.band:''}${live.ch?' · channel '+live.ch:''}${live.radio?' · '+live.radio:''}`:(ST.interfaces.length||ST.demo?'Not connected':'No Wi-Fi adapter found');
  $('conn').title=live.bssid?('AP BSSID: '+live.bssid):'';
  // cards
  // smooth over the last 0.8 s (same as aim mode) so the number and line follow the signal without jitter
  const sm=[];let sw=[];
  ST.recent.forEach(x=>{if(x.rssi==null){sw=[];sm.push([x.t,null]);return}sw.push([x.t,x.rssi]);while(sw.length&&sw[0][0]<x.t-0.8)sw.shift();
    sm.push([x.t,sw.reduce((a,b)=>a+b[1],0)/sw.length])});
  const r=sm.length?sm[sm.length-1][1]:null,[ql,qc]=qual(r);
  // newest ping result from the last few seconds (pings ride on about one sample a second)
  let lp={};for(let i=ST.recent.length-1;i>=0;i--){const x=ST.recent[i];if('ping' in x){if(x.t>ST.now-5)lp=x;break}}
  $('s-rssi').innerHTML=r==null?'--':`${live.est?'~':''}${Math.round(r)}<small>dBm</small>`;
  $('s-rssi').className='v '+qc;
  $('s-q').textContent=r==null?'':ql+(live.est?' (estimated from %)':'');
  const rec=ST.recent.filter(x=>x.t>ST.now-60&&'ping' in x);
  const okp=rec.filter(x=>x.ping!=null).map(x=>x.ping);
  $('s-ping').innerHTML=lp.ping!=null?`${f1(lp.ping)}<small>ms</small>`:('ping' in lp?'<span class="bad">lost</span>':'--');
  $('s-ping2').textContent=okp.length?`avg ${f1(okp.reduce((a,b)=>a+b,0)/okp.length)} ms, last minute`:'';
  // weak spots: time-weighted share of the last minute below weak_dbm (dropouts count)
  const thr=(ST.config&&ST.config.weak_dbm!=null)?ST.config.weak_dbm:-70;
  const win=ST.recent.filter(x=>x.t>ST.now-60);
  if(win.length>=3){
    const tw=timeWeightedStats(win,thr),wp=tw.wp,p5=tw.p5;
    $('s-weak').innerHTML=`${f1(wp)}<small>%</small>`;$('s-weak').className='v '+(wp===0?'good':wp<10?'warn':'bad');
    $('s-weak2').textContent=`below ${thr} dBm, last minute`+(p5!=null?` · low ${Math.round(p5)} dBm`:'');
  }else{$('s-weak').textContent='--';$('s-weak').className='v';$('s-weak2').textContent=''}
  if(rec.length){const lost=rec.length-okp.length,p=100*lost/rec.length;
    $('s-loss').innerHTML=`${f1(p)}<small>%</small>`;$('s-loss').className='v '+(p===0?'good':p<2?'warn':'bad');
    $('s-loss2').textContent=`${lost} of ${rec.length} pings, last minute`}
  else{$('s-loss').textContent='--';$('s-loss2').textContent=ST.gateway||ST.config.target?'':'No ping target yet'}
  // live rate indicator
  const rw=ST.recent.filter(x=>x.t>ST.now-3);
  let rtxt='';
  if(rw.length>2){const span=Math.max(.001,rw[rw.length-1].t-rw[0].t);rtxt=` · ${f1((rw.length-1)/span)}/s`}
  const msrc=MAIN.mode==='api'?' · direct Wi-Fi API':MAIN.mode==='demo'?' · demo data':MAIN.mode==='netsh'?' · netsh':'';
  $('livemeta').textContent=`last 5 minutes${msrc}${rtxt}`;
  // charts
  const now=ST.now,pts=sm.map(p=>[p[0]-now,p[1]]);
  chart($('c1'),{x:[-300,0],y:[-95,-30],yt:[-90,-80,-70,-60,-50,-40],yf:v=>v+' dBm',left:62,
    xt:[-300,-240,-180,-120,-60,0],xf:v=>v===0?'now':(v/60)+' min',
    bands:[[-60,-30,'--good'],[-70,-60,'--ok'],[-80,-70,'--warn'],[-95,-80,'--bad']],
    series:[{pts,color:css('--acc')}]});
  const pp=ST.recent.filter(x=>'ping' in x),pv=pp.filter(x=>x.ping!=null).map(x=>x.ping);
  const pmax=Math.max(20,Math.min(200,(pv.length?[...pv].sort((a,b)=>a-b)[Math.floor(pv.length*.97)]:0)*1.4));
  chart($('c2'),{x:[-300,0],y:[0,pmax],yt:[0,Math.round(pmax/2),Math.round(pmax)],yf:v=>v+' ms',left:62,noX:true,
    series:[{pts:pp.map(x=>[x.t-now,x.ping]),color:css('--warn'),w:1.4}],marks:pp.filter(x=>x.ping==null).map(x=>x.t-now)});
  // controls
  const recd=ST.recording;
  $('rec').textContent=recd?'Stop':'Start';$('rec').className=recd?'rec':'pri';
  $('label').disabled=!!recd;$('recdur').disabled=!!recd;
  const remTxt=(recd&&recd.remaining!=null)?` (${fmtDur(recd.remaining)} left)`:'';
  $('recinfo').textContent=recd?`Recording "${recd.label}": ${fmtDur(recd.duration||0)}${remTxt}, ${recd.samples} samples`:'Hold the antenna steady and record at least a minute. Name each test so you can compare later.';
  if(document.activeElement!==$('target'))$('target').value=ST.config.target;
  if(document.activeElement!==$('isrv'))$('isrv').value=ST.config.iperf_server;
  if(document.activeElement!==$('weakthr')){
    const ws=$('weakthr');
    if(!Array.from(ws.options).some(o=>+o.value===thr)){const o=document.createElement('option');o.value=thr;o.textContent=thr+' dBm';ws.appendChild(o)}
    ws.value=String(thr);
  }
  $('gw').textContent=ST.config.target?'':(ST.gateway?`Using your router at ${ST.gateway}`:'');
  const ip=ST.iperf;
  $('irun').disabled=ip.status==='running'||!ST.iperf_available;
  $('imsg').textContent=!ST.iperf_available?'iperf3 not found. Download it and put iperf3.exe next to this script.':(ip.status==='running'?ip.message:(ip.status==='error'?ip.message:'Needs iperf3 running as a server (iperf3 -s) on another device on the same network. Takes about 25 seconds. Results are saved into the recording if one is active.'));
  $('imsg').className='note '+(ip.status==='error'?'bad':'');
  $('ires').innerHTML=ip.last?`↓ ${ip.last.down??'--'} Mbps &nbsp; ↑ ${ip.last.up??'--'} Mbps`:'';
}

function compareTwo(older,newer){
  if(!older||!newer)return;
  SEL.clear();SEL.add(older.id);SEL.add(newer.id);
  renderSessions();
  $('cmp').scrollIntoView({behavior:'smooth',block:'start'});
}
$('cmplast').onclick=()=>{const done=SES.filter(s=>!s.recording);if(done.length>=2)compareTwo(done[1],done[0])};
function renderSessions(){
  const box=$('sessions');
  $('cmplast').disabled=SES.filter(s=>!s.recording).length<2;
  if(!SES.length){box.innerHTML='<div class="empty">Nothing recorded yet.</div>';renderCompare();return}
  box.innerHTML='';
  SES.forEach((s,idx)=>{
    const d=document.createElement('div');d.className='sess';
    const when=new Date(s.started*1000).toLocaleString([], {month:'short',day:'numeric',hour:'numeric',minute:'2-digit'});
    const bits=[];
    if(s.rssi_mean!=null)bits.push(`${s.estimated?'~':''}${f1(s.rssi_mean)} dBm avg`);
    if(s.weak_pct!=null)bits.push(`${f1(s.weak_pct)}% weak`);
    if(s.roams>0)bits.push(`${s.roams} roam${s.roams>1?'s':''}`);
    if(s.loss!=null)bits.push(`${f1(s.loss)}% loss`);
    if(s.down!=null)bits.push(`↓ ${f1(s.down)} Mbps`);
    d.innerHTML=`<input type="checkbox" ${SEL.has(s.id)?'checked':''} title="Compare"><div class="t"><b title="Double-click to rename"></b><div class="m">${when} · ${fmtDur(s.duration)}${s.recording?' · recording':''} · ${bits.join(' · ')||'no data'}</div></div><button class="vsprev">vs previous</button><button>Rename</button><button>CSV</button><button>Delete</button>`;
    const titleEl=d.querySelector('b');
    titleEl.textContent=s.label;
    const [cb,vp,ren,csv,del]=[d.querySelector('input'),...d.querySelectorAll('button')];
    const doRename=async()=>{
      const next=prompt('Rename test:',s.label);
      if(next===null)return;
      const trimmed=next.trim();
      if(!trimmed||trimmed===s.label)return;
      const r=await api('/api/rename',{id:s.id,label:trimmed});
      if(r.error){alert(r.error);return}
      if(CACHE[s.id])CACHE[s.id].label=r.label;
      loadSessions();
    };
    titleEl.ondblclick=doRename;
    ren.onclick=doRename;
    cb.onchange=()=>{cb.checked?SEL.add(s.id):SEL.delete(s.id);renderCompare()};
    // SES is newest first, so the test recorded just before this one is the next item
    const prev=SES[idx+1];
    vp.disabled=!prev||s.recording||prev.recording;
    vp.title=prev?'Compare with "'+prev.label+'"':'No earlier test to compare with';
    vp.onclick=()=>compareTwo(prev,s);
    csv.onclick=()=>location.href='/api/export/'+s.id;
    del.onclick=async()=>{if(confirm('Delete "'+s.label+'"?')){await api('/api/delete',{id:s.id});SEL.delete(s.id);delete CACHE[s.id];loadSessions()}};
    box.appendChild(d)});
  renderCompare();
}
async function renderCompare(){
  const list=SES.filter(s=>SEL.has(s.id)).reverse();$('cmp').hidden=!list.length;if(!list.length)return;  // oldest first: the first test is the baseline
  const base=list[0];
  const thr=(ST&&ST.config&&ST.config.weak_dbm!=null)?ST.config.weak_dbm:-70;
  const rows=[['Signal (avg)','rssi_mean',' dBm',1],['Strongest','rssi_max',' dBm',1],['Weakest','rssi_min',' dBm',1],['Weak-spot time (below '+thr+' dBm)','weak_pct','%',-1],['Weak-spot level (5th percentile)','rssi_p5',' dBm',1],['Signal wobble (std dev)','rssi_sd',' dB',-1],
    ['AP roams','roams','',-1],['Latency (median)','ping_med',' ms',-1],['Latency (95th pct)','ping_p95',' ms',-1],['Packet loss','loss','%',-1],['Download','down',' Mbps',1],['Upload','up',' Mbps',1],['Length','duration','',0]];
  let h='<thead><tr><th></th>'+list.map((s,i)=>`<th><span class="sw" style="background:${COLORS[i%5]}"></span>${s.label.replace(/</g,'&lt;')}</th>`).join('')+'</tr></thead><tbody>';
  rows.forEach(([name,k,u,dir])=>{h+=`<tr><td>${name}</td>`+list.map((s,i)=>{const v=s[k];
    let cell=v==null?'--':(k==='duration'?fmtDur(v):f1(v)+u);
    if(i>0&&v!=null&&base[k]!=null&&dir!==0){const dv=v-base[k];if(Math.abs(dv)>=0.05){const good=dir>0?dv>0:dv<0;
      cell+=`<span class="d ${good?'good':'bad'}">${dv>0?'+':''}${f1(dv)}</span>`}}
    return`<td>${cell}</td>`}).join('')+'</tr>'});
  $('ct').innerHTML=h+'</tbody>';
  const lim=+$('cmplim').value||0;
  let maxT=lim>0?lim:0;
  if(lim===-1){const ds=list.map(s=>s.duration||0).filter(d=>d>0);maxT=ds.length?Math.max(5,Math.min(...ds)):60}
  const series=[];let xmax=maxT>0?maxT:60;
  for(const[i,s]of list.entries()){
    if(!CACHE[s.id]||CACHE[s.id].total_samples!==s.samples||CACHE[s.id]._maxT!==maxT){
      CACHE[s.id]=await api('/api/session/'+s.id+'?max_pts=800&max_t='+maxT);
      CACHE[s.id]._maxT=maxT;
    }
    const f=CACHE[s.id];const pts=f.samples.map(x=>[x.t-f.started,x.rssi??null]);
    if(maxT===0)xmax=Math.max(xmax,pts.length?pts[pts.length-1][0]:0);
    series.push({pts,color:COLORS[i%5]})}
  const step=xmax>600?120:xmax>180?60:xmax>60?30:10,xt=[];for(let x=0;x<=xmax;x+=step)xt.push(x);
  CMP_CHART={xmax,xt,series,labels:list.map(s=>s.label)};
  drawCompareChart();
}
function nearestPt(pts,tx,tol){
  if(!pts.length)return null;
  let lo=0,hi=pts.length-1;
  while(lo<hi){const mid=(lo+hi)>>1;if(pts[mid][0]<tx)lo=mid+1;else hi=mid}
  let best=lo;
  if(lo>0&&Math.abs(pts[lo-1][0]-tx)<Math.abs(pts[lo][0]-tx))best=lo-1;
  return Math.abs(pts[best][0]-tx)<=tol?pts[best]:null;
}
function drawCompareChart(){
  if(!CMP_CHART)return;
  const{xmax,xt,series,labels}=CMP_CHART;
  let hoverPts=null;
  if(CMP_HOVER!=null){
    const tol=Math.max(2,xmax/80);
    hoverPts=series.map(s=>{const p=nearestPt(s.pts,CMP_HOVER,tol);return p?{x:p[0],y:p[1],color:s.color}:{x:CMP_HOVER,y:null,color:s.color}});
    const baseVal=hoverPts[0]?hoverPts[0].y:null;
    const parts=hoverPts.map((hp,i)=>{
      const nm=labels[i].replace(/</g,'&lt;');
      const val=hp.y==null?'--':f1(hp.y)+' dBm';
      let delta='';
      if(i>0&&hp.y!=null&&baseVal!=null){const dv=hp.y-baseVal;if(Math.abs(dv)>=0.05)delta=` (${dv>0?'+':''}${f1(dv)} dB)`}
      return `<span class="sw" style="background:${hp.color}"></span><b>${nm}</b>: ${val}${delta}`;
    });
    $('c3hover').innerHTML=`@ ${f1(CMP_HOVER)}s: &nbsp; ${parts.join(' &nbsp;·&nbsp; ')}`;
  }else{
    $('c3hover').textContent='Move pointer over the chart to inspect values at a specific time.';
  }
  chart($('c3'),{x:[0,xmax],y:[-95,-30],yt:[-90,-80,-70,-60,-50,-40],yf:v=>v+' dBm',left:62,xt,xf:v=>fmtDur(v),
    bands:[[-60,-30,'--good'],[-70,-60,'--ok'],[-80,-70,'--warn'],[-95,-80,'--bad']],series,hoverX:CMP_HOVER,hoverPts});
}
$('c3').onmousemove=e=>{
  if(!CMP_CHART)return;
  const cv=$('c3'),pw=cv.clientWidth-62-22;
  if(pw<=0)return;
  const tx=Math.max(0,Math.min(CMP_CHART.xmax,(e.offsetX-62)/pw*CMP_CHART.xmax));
  CMP_HOVER=tx;
  if(!CMP_RAF)CMP_RAF=requestAnimationFrame(()=>{CMP_RAF=0;drawCompareChart()});
};
$('c3').onmouseleave=()=>{CMP_HOVER=null;if(CMP_RAF){cancelAnimationFrame(CMP_RAF);CMP_RAF=0}drawCompareChart()};
async function loadSessions(){SES=await api('/api/sessions');renderSessions()}
async function tick(){try{const wasRec=!!(ST&&ST.recording);const s=await api('/api/state');s.recent=MAIN.buf;if(MAIN.now)s.now=MAIN.now;ST=s;render();renderAim();if(ST.recording||wasRec||ST.iperf.status==='running')loadSessions()}catch(e){$('conn').textContent='Lost connection to the tool'}}

$('iface').onchange=e=>api('/api/config',{interface:e.target.value});
$('target').onchange=e=>api('/api/config',{target:e.target.value}).then(r=>{if(r.error)alert(r.error)});
$('weakthr').onchange=async e=>{const r=await api('/api/config',{weak_dbm:+e.target.value});if(r.error){alert(r.error);return}await tick();loadSessions()};
$('cmplim').onchange=e=>{try{localStorage.setItem('wt-cmplim',e.target.value)}catch(err){}CMP_HOVER=null;renderCompare()};
try{const cl=localStorage.getItem('wt-cmplim');if(cl!==null&&$('cmplim').querySelector('option[value="'+cl+'"]'))$('cmplim').value=cl}catch(e){}
$('recdur').onchange=e=>{try{localStorage.setItem('wt-recdur',e.target.value)}catch(err){}};
try{const rd=localStorage.getItem('wt-recdur');if(rd!==null&&$('recdur').querySelector('option[value="'+rd+'"]'))$('recdur').value=rd}catch(e){}
$('isrv').onchange=e=>api('/api/config',{iperf_server:e.target.value}).then(r=>{if(r.error)alert(r.error)});
$('irun').onclick=async()=>{await api('/api/config',{iperf_server:$('isrv').value});const r=await api('/api/iperf',{});if(r.error)alert(r.error);tick()};
$('rec').onclick=async()=>{if(ST&&ST.recording){await api('/api/stop',{})}else{await api('/api/start',{label:$('label').value,duration:+$('recdur').value||0})}await tick();loadSessions()};
// ---- colour theme: auto (follow system) / light / dark
const THEMES=['auto','light','dark'];let theme='auto';
try{theme=localStorage.getItem('wt-theme')||'auto'}catch(e){}
if(!THEMES.includes(theme))theme='auto';
function applyTheme(){if(theme==='auto')document.documentElement.removeAttribute('data-theme');else document.documentElement.setAttribute('data-theme',theme);
  $('theme').textContent='Theme: '+theme[0].toUpperCase()+theme.slice(1)}
$('theme').onclick=()=>{theme=THEMES[(THEMES.indexOf(theme)+1)%3];try{localStorage.setItem('wt-theme',theme)}catch(e){}
  applyTheme();render();renderCompare();renderAim();drawChannels();swDraw()};
applyTheme();

// ---- aim mode: big live reading with peak hold, for pointing the antenna
let AIM={on:false,peak:null,t0:0,beepT:0,buf:[],lastT:0,fast:false,now:0,mode:'',err:'',beepAt:0,sound:'off',cur:null,lastPeak:null,low:false,speakT:0,chirpT:0,osc:null,og:null,clickTimer:0,lock:null,wasOff:false},AC=null,MASTER=null;
async function aimSet(on){
  const r=await api('/api/aim',{on,fast:AIM.fast});if(r.error){alert(r.error);return}
  AIM.on=on;AIM.t0=0;AIM.beepT=0;AIM.cur=null;AIM.buf=[];AIM.lastT=0;AIM.lock=null;AIM.wasOff=false;$('aim').hidden=!on;document.body.style.overflow=on?'hidden':'';
  if(on){soundStart();swDraw();swUpdateCtl(false)}else{soundStop();MAIN.now=0;tick()}}
// ---- sound engine (all modes use the same master volume)
function audioInit(){
  try{if(!AC){AC=new (window.AudioContext||window.webkitAudioContext)();MASTER=AC.createGain();MASTER.connect(AC.destination);setVol()}
    if(AC.state!=='running')AC.resume();return true}catch(e){return false}}
function setVol(){if(MASTER)MASTER.gain.value=(+$('aimvol').value||0)/50}
function ready(){return !!(AC&&MASTER&&AC.state==='running')}
const hz=d=>200+Math.max(0,Math.min(1,(d+90)/60))*1000;   // -90 dBm = 200 Hz, -30 dBm = 1200 Hz
function note(f,start,dur,vol,type){
  const o=AC.createOscillator(),g=AC.createGain(),t=AC.currentTime+start;
  o.type=type||'sine';o.frequency.value=f;g.gain.setValueAtTime(0,t);g.gain.linearRampToValueAtTime(vol,t+.008);g.gain.linearRampToValueAtTime(0,t+dur);
  o.connect(g);g.connect(MASTER);o.start(t);o.stop(t+dur+.02)}
function beep(dbm){if(ready())note(hz(dbm),0,.14,.15)}
function soundStop(){
  clearTimeout(AIM.clickTimer);AIM.clickTimer=0;
  if(AIM.osc){try{AIM.osc.stop()}catch(e){}AIM.osc=null;AIM.og=null}
  try{if('speechSynthesis' in window)speechSynthesis.cancel()}catch(e){}}
function soundStart(){
  soundStop();AIM.lastPeak=null;AIM.low=false;
  const m=AIM.sound;if(!AIM.on||m==='off')return;
  if(!audioInit()&&m!=='voice')return;
  if(m==='clicks')clickLoop();
  if(m==='tone'&&ready()){const o=AC.createOscillator(),g=AC.createGain();o.type='triangle';o.frequency.value=400;g.gain.value=0;o.connect(g);g.connect(MASTER);o.start();AIM.osc=o;AIM.og=g}}
function clickLoop(){
  if(!AIM.on||AIM.sound!=='clicks')return;
  let wait=300;
  if(AIM.cur!=null&&ready()){const fr=Math.max(0,Math.min(1,(AIM.cur+90)/60));note(1800,0,.025,.25,'square');wait=1000/(1.5+13*fr)}
  AIM.clickTimer=setTimeout(clickLoop,wait)}
function soundUpdate(cur,peak,last){
  AIM.cur=cur;const m=AIM.sound;if(!AIM.on||m==='off')return;
  const fresh=!!last.t&&last.t>AIM.beepT;AIM.beepT=last.t||AIM.beepT;
  if(m==='pitch'){if(fresh&&cur!=null&&Date.now()-AIM.beepAt>250){AIM.beepAt=Date.now();beep(cur)}}
  else if(m==='tone'){if(AIM.osc&&ready()){const t=AC.currentTime;
    if(cur==null)AIM.og.gain.setTargetAtTime(0,t,.1);else{AIM.osc.frequency.setTargetAtTime(hz(cur),t,.12);AIM.og.gain.setTargetAtTime(.18,t,.05)}}}
  else if(m==='peak'){if(cur!=null&&peak!=null&&ready()){const now=Date.now();
    if(AIM.lastPeak==null)AIM.lastPeak=peak;
    if(peak>AIM.lastPeak+.4&&now-AIM.chirpT>800){AIM.chirpT=now;AIM.lastPeak=peak;note(hz(cur),0,.1,.18);note(hz(cur)+300,.1,.14,.18);AIM.low=false}
    else if(!AIM.low&&peak-cur>=6){AIM.low=true;note(180,0,.16,.2,'triangle');note(150,.2,.2,.2,'triangle')}
    else if(AIM.low&&peak-cur<3)AIM.low=false}}
  else if(m==='voice'&&'speechSynthesis' in window){const now=Date.now();
    if(now-AIM.speakT>2500&&!speechSynthesis.speaking){AIM.speakT=now;
      const u=new SpeechSynthesisUtterance(cur==null?'no signal':'minus '+Math.abs(Math.round(cur)));u.rate=1.3;u.volume=Math.min(1,(+$('aimvol').value||0)/50);speechSynthesis.speak(u)}}}
function renderAim(){
  if(!AIM.on||!AIM.buf.length)return;
  const rec=AIM.buf,last=rec[rec.length-1]||{},ser=[];let win=[];
  // lock to the first access point seen; readings from any other AP are flagged and kept out of the peak
  const bk=x=>(x.bssid||'').toLowerCase();
  if(!AIM.lock){const f=rec.find(x=>x.rssi!=null&&bk(x));if(f)AIM.lock={bssid:bk(f),ssid:f.ssid||''}}
  const onLock=x=>!AIM.lock||!bk(x)||bk(x)===AIM.lock.bssid;
  // smooth over the last 0.8 s, whatever the reading rate is (the window restarts when the AP changes)
  let wb=null;
  rec.forEach(x=>{if(x.rssi==null){win=[];return}const b=bk(x);if(b!==wb){win=[];wb=b}
    win.push([x.t,x.rssi]);while(win.length&&win[0][0]<x.t-0.8)win.shift();
    ser.push([x.t,win.reduce((a,b)=>a+b[1],0)/win.length,onLock(x)])});
  const cur=(last.rssi==null||!ser.length)?null:ser[ser.length-1][1];
  const off=last.rssi!=null&&!onLock(last);
  const since=ser.filter(p=>p[0]>=AIM.t0&&p[2]),peak=since.length?Math.max(...since.map(p=>p[1])):null;
  if(off&&!AIM.wasOff)roamAlert();
  AIM.wasOff=off;
  const rb=$('aimroam');rb.hidden=!off;
  if(off)rb.textContent=`Roamed to a different access point (${bk(last)}). The peak and sweep logging only count the locked AP (${AIM.lock.bssid}).`;
  $('aimlocktxt').textContent=AIM.lock?`Locked to ${AIM.lock.bssid}${AIM.lock.ssid?' ('+AIM.lock.ssid+')':''}. This tool can warn about a roam but cannot stop Windows from switching access points.`:'Waiting for an access point to lock to...';
  swUpdateCtl(off);
  const [ql,qc]=qual(cur);
  $('aimssid').textContent=last.ssid?`${last.ssid}${last.band?' · '+last.band:''}${last.ch?' · channel '+last.ch:''}${last.radio?' · '+last.radio:''}`:'';
  $('aimssid').title=last.bssid?('AP BSSID: '+last.bssid):'';
  $('aimnum').innerHTML=cur==null?'--':`${Math.round(cur)}<small>dBm</small>`;$('aimnum').className='aimnum '+qc;
  $('aimq').textContent=cur==null?'No signal':(off?'Different AP: '+ql:ql);$('aimq').className='aimq '+qc;
  const pc=v=>Math.max(0,Math.min(100,(v+90)/60*100));
  $('aimmask').style.width=(cur==null?100:100-pc(cur))+'%';
  $('aimpeak').style.left=(peak==null?0:pc(peak))+'%';$('aimpeak').style.display=peak==null?'none':'block';
  $('aimpeaktxt').textContent=(cur==null||peak==null||off)?'':(peak-cur<0.5?`At your peak: ${Math.round(peak)} dBm`:`${f1(peak-cur)} dB below your peak of ${Math.round(peak)} dBm`);
  const nowT=last.t||AIM.now,pts=ser.filter(p=>p[0]>nowT-30).map(p=>[p[0]-nowT,p[1]]);
  if(pts.length){const vs=pts.map(p=>p[1]);let lo=Math.min(...vs)-3,hi=Math.max(...vs)+3;if(hi-lo<12){const m=(hi+lo)/2;lo=m-6;hi=m+6}
    chart($('c4'),{x:[-30,0],y:[lo,hi],yt:[lo,(lo+hi)/2,hi],yf:v=>Math.round(v),left:40,xt:[-30,-20,-10,0],xf:v=>v===0?'now':v+'s',series:[{pts,color:css('--acc'),w:2.2}]})}
  // how fast readings arrive, and how often the number really changes (the driver sets that limit)
  const w=rec.filter(x=>x.t>last.t-3);let txt='';
  if(w.length>2){const span=Math.max(.001,w[w.length-1].t-w[0].t);let ch=0;for(let i=1;i<w.length;i++)if(w[i].rssi!==w[i-1].rssi)ch++;
    txt=`${f1((w.length-1)/span)} readings/s, number changes ${f1(ch/span)}/s`}
  const src=AIM.mode==='api'?'direct Wi-Fi API':AIM.mode==='demo'?'demo data':(AIM.fast?'netsh, as fast as it answers':'netsh');
  $('aimrate').textContent=`Source: ${src}${txt?' · '+txt:''}`+(AIM.mode==='netsh'&&AIM.err?` · ${AIM.err}`:'');
  soundUpdate(cur,peak,last)}
$('aimbtn').onclick=()=>aimSet(!AIM.on);
$('aimexit').onclick=()=>aimSet(false);
$('aimreset').onclick=()=>{AIM.t0=AIM.buf.length?AIM.buf[AIM.buf.length-1].t:0;AIM.lastPeak=null;AIM.low=false;renderAim()};
const HINTS={off:'',pitch:'One beep per reading. Higher pitch means a stronger signal.',
  clicks:'Clicks speed up as the signal gets stronger, like a Geiger counter.',
  tone:'A steady tone that glides up in pitch as the signal gets stronger.',
  peak:'Quiet until you beat your peak (rising chirp). Two low blips if you drift 6 dB or more below it.',
  voice:'Speaks the signal in dBm every few seconds. Good when you cannot see the screen.'};
function setSound(m,save){AIM.sound=m;$('aimsound').value=m;$('aimhint').textContent=HINTS[m]||'';
  if(save){try{localStorage.setItem('wt-sound',m)}catch(e){}}
  soundStart()}
$('aimsound').onchange=e=>{if(e.target.value!=='off')audioInit();setSound(e.target.value,true)};
$('aimvol').oninput=setVol;
$('aimvol').onchange=()=>{try{localStorage.setItem('wt-vol',$('aimvol').value)}catch(e){}if(ready())beep(-60)};
if(!('speechSynthesis' in window))$('aimsound').querySelector('option[value=voice]').remove();
try{const v=localStorage.getItem('wt-vol');if(v!==null)$('aimvol').value=v;
  const m=localStorage.getItem('wt-sound');if(m&&HINTS[m]!==undefined&&$('aimsound').querySelector('option[value='+m+']'))setSound(m,false)}catch(e){}
document.addEventListener('keydown',e=>{if(e.key==='Escape'&&AIM.on)aimSet(false);
  if(e.code==='Space'&&AIM.on&&!/^(INPUT|SELECT|BUTTON|TEXTAREA)$/.test(e.target.tagName||'')){e.preventDefault();swLog()}});

// ---- roam alert and AP lock (aim mode). Windows decides which AP to use; this can only warn.
function roamAlert(){
  if(AIM.sound==='off')return;
  if(AIM.sound==='voice'&&'speechSynthesis' in window){try{speechSynthesis.cancel();const u=new SpeechSynthesisUtterance('Access point changed');u.rate=1.2;u.volume=Math.min(1,(+$('aimvol').value||0)/50);speechSynthesis.speak(u)}catch(e){}return}
  if(ready()){note(300,0,.18,.25,'square');note(220,.22,.18,.25,'square');note(300,.44,.18,.25,'square')}}
$('aimlockbtn').onclick=()=>{const last=AIM.buf[AIM.buf.length-1];
  if(last&&last.bssid){AIM.lock={bssid:last.bssid.toLowerCase(),ssid:last.ssid||''};AIM.t0=last.t;AIM.lastPeak=null;AIM.low=false;AIM.wasOff=false;renderAim()}};

// ---- direction sweep: one averaged reading per bearing, drawn as a polar plot
let SW={pts:[],saved:[],over:''};
try{const d=JSON.parse(localStorage.getItem('wt-sweep')||'null');
  if(d&&Array.isArray(d.pts))SW.pts=d.pts.filter(p=>p&&isFinite(p.b)&&isFinite(p.rssi))}catch(e){}
function swPersist(){try{localStorage.setItem('wt-sweep',JSON.stringify({pts:SW.pts}))}catch(e){}}
function swUpdateCtl(off){
  $('swlog').disabled=!(AIM.on&&AIM.buf.length&&!off);
  $('swlog').title=off?'Paused: connected to a different access point than the locked one':'Average the last 1.5 s of readings and log them at this bearing';
  $('swundo').disabled=$('swclear').disabled=$('swsave').disabled=!SW.pts.length;
  $('swdel').disabled=!SW.over;
  $('swcsv').disabled=$('swpng').disabled=!(SW.pts.length||SW.over)}
function swLog(){
  const last=AIM.buf[AIM.buf.length-1];if(!AIM.on||!last)return;
  const bk=x=>(x.bssid||'').toLowerCase();
  if(AIM.lock&&bk(last)&&bk(last)!==AIM.lock.bssid)return;
  const w=AIM.buf.filter(x=>x.t>last.t-1.5&&x.rssi!=null&&(!AIM.lock||!bk(x)||bk(x)===AIM.lock.bssid));
  if(!w.length)return;
  const r=w.reduce((a,x)=>a+x.rssi,0)/w.length;
  const b=(((+$('swbear').value||0)%360)+360)%360;
  SW.pts.push({b,rssi:Math.round(r*10)/10,t:last.t,bssid:bk(last),ch:last.ch||''});
  const step=+$('swstep').value;$('swbear').value=(((b+(isFinite(step)?step:15))%360)+360)%360;
  swPersist();swDraw();swUpdateCtl(AIM.wasOff)}
function swStats(pts){
  if(!pts.length)return null;
  const P=pts.slice().sort((a,b)=>a.b-b.b),n=P.length;
  let bi=0;P.forEach((p,i)=>{if(p.rssi>P[bi].rssi)bi=i});
  const thr=P[bi].rssi-3;let l=bi,r=bi,cnt=1;
  while(cnt<n&&P[(l-1+n)%n].rssi>=thr){l=(l-1+n)%n;cnt++}
  while(cnt<n&&P[(r+1)%n].rssi>=thr){r=(r+1)%n;cnt++}
  const width=cnt>=n?360:(((P[r].b-P[l].b)%360)+360)%360;
  const ref=(pts.find(p=>p.bssid)||{}).bssid||'';
  return{n,best:P[bi],from:P[l].b,to:P[r].b,width,cnt,other:ref?pts.filter(p=>p.bssid&&p.bssid!==ref).length:0}}
function swLine(name,s){
  if(!s)return name+': no readings yet.';
  let t=`${name}: ${s.n} point${s.n>1?'s':''}. Best ${Math.round(s.best.b)}° at ${f1(s.best.rssi)} dBm.`;
  if(s.n>=3)t+=s.cnt>=s.n?' Every point is within 3 dB of the best, so no clear direction.':` Within 3 dB of best: ${Math.round(s.from)}° to ${Math.round(s.to)}° (about ${Math.round(s.width)}° wide, limited by your step size).`;
  if(s.other)t+=` ${s.other} point${s.other>1?'s were':' was'} on a different AP (hollow).`;
  return t}
function swDraw(){
  if(!AIM.on)return;
  const sets=[],ov=SW.saved.find(s=>s.id===SW.over);
  if(ov)sets.push({label:ov.label,color:COLORS[1],pts:ov.points});
  sets.push({label:'Current sweep',color:css('--acc'),pts:SW.pts,best:true});
  drawPolar($('c6'),sets);
  const lines=[swLine('Current sweep',swStats(SW.pts))];
  if(ov)lines.push(swLine(ov.label,swStats(ov.points)));
  $('swinfo').textContent=lines.join('\n')}
function drawPolar(cv,sets){
  const dpr=window.devicePixelRatio||1,w=cv.clientWidth,h=cv.clientHeight;
  if(!w||!h)return;
  cv.width=w*dpr;cv.height=h*dpr;const c=cv.getContext('2d');c.scale(dpr,dpr);
  const all=sets.flatMap(s=>s.pts.map(p=>p.rssi));
  let lo=-90,hi=-30;
  if(all.length){hi=Math.ceil((Math.max(...all)+3)/10)*10;lo=Math.floor((Math.min(...all)-3)/10)*10;if(hi-lo<20)lo=hi-20}
  const cx=w/2,cy=h/2+8,R=Math.min(w,h)/2-30;
  const rad=v=>Math.max(0,Math.min(1,(v-lo)/(hi-lo)))*R;
  const pos=(b,v)=>{const a=(b-90)*Math.PI/180,r=rad(v);return[cx+r*Math.cos(a),cy+r*Math.sin(a)]};
  c.font='11px system-ui,sans-serif';c.lineWidth=1;c.strokeStyle=css('--grid');c.fillStyle=css('--mute');
  for(let v=lo+10;v<=hi;v+=10){c.beginPath();c.arc(cx,cy,rad(v),0,Math.PI*2);c.stroke();c.textAlign='left';c.textBaseline='bottom';c.fillText(v,cx+3,cy-rad(v))}
  c.textAlign='center';c.textBaseline='middle';
  for(let b=0;b<360;b+=45){const[x1,y1]=pos(b,hi),a=(b-90)*Math.PI/180;
    c.beginPath();c.moveTo(cx,cy);c.lineTo(x1,y1);c.stroke();c.fillText(b+'°',cx+(R+14)*Math.cos(a),cy+(R+14)*Math.sin(a))}
  c.textAlign='right';c.textBaseline='bottom';c.fillText('centre = '+lo+' dBm',w-4,h-2);
  sets.forEach(s=>{
    if(!s.pts.length)return;
    const P=s.pts.slice().sort((a,b)=>a.b-b.b),n=P.length;
    let gap=0;for(let i=0;i<n;i++){gap=Math.max(gap,i<n-1?P[i+1].b-P[i].b:P[0].b+360-P[n-1].b)}
    c.strokeStyle=s.color;c.lineWidth=2;c.beginPath();
    P.forEach((p,i)=>{const[x,y]=pos(p.b,p.rssi);i?c.lineTo(x,y):c.moveTo(x,y)});
    if(n>=3&&gap<=60)c.closePath();
    c.stroke();
    const ref=(s.pts.find(p=>p.bssid)||{}).bssid||'';
    P.forEach(p=>{const[x,y]=pos(p.b,p.rssi);c.beginPath();c.arc(x,y,3.5,0,Math.PI*2);
      if(ref&&p.bssid&&p.bssid!==ref){c.fillStyle=css('--panel');c.fill();c.strokeStyle=css('--bad');c.lineWidth=2;c.stroke()}
      else{c.fillStyle=s.color;c.fill()}});
    if(s.best){const st=swStats(s.pts),[x,y]=pos(st.best.b,st.best.rssi);
      c.setLineDash([4,3]);c.strokeStyle=s.color;c.lineWidth=1;c.beginPath();c.moveTo(cx,cy);c.lineTo(x,y);c.stroke();c.setLineDash([])}});
  c.textAlign='left';c.textBaseline='middle';let ly=10;
  sets.forEach(s=>{if(!s.pts.length)return;c.fillStyle=s.color;c.fillRect(4,ly-4,10,8);c.fillStyle=css('--ink');c.fillText(s.label,18,ly);ly+=14});
  if(!all.length){c.fillStyle=css('--mute');c.textAlign='center';c.fillText('Log a reading to start the plot',cx,cy)}}
async function loadSweeps(){
  try{SW.saved=await api('/api/sweeps')}catch(e){return}
  const sel=$('swover');sel.innerHTML='';
  const o0=document.createElement('option');o0.value='';o0.textContent='Overlay: none';sel.appendChild(o0);
  SW.saved.forEach(s=>{const o=document.createElement('option');o.value=s.id;
    o.textContent=s.label+' ('+new Date(s.started*1000).toLocaleDateString([], {month:'short',day:'numeric'})+')';sel.appendChild(o)});
  if(!SW.saved.some(s=>s.id===SW.over))SW.over='';
  sel.value=SW.over;swDraw();swUpdateCtl(AIM.wasOff)}
$('swover').onchange=e=>{SW.over=e.target.value;swDraw();swUpdateCtl(AIM.wasOff)};
$('swlog').onclick=swLog;
$('swundo').onclick=()=>{const p=SW.pts.pop();if(p)$('swbear').value=p.b;swPersist();swDraw();swUpdateCtl(AIM.wasOff)};
$('swclear').onclick=()=>{if(SW.pts.length&&confirm('Clear the current sweep?')){SW.pts=[];swPersist();swDraw();swUpdateCtl(AIM.wasOff)}};
$('swsave').onclick=async()=>{
  if(!SW.pts.length)return;
  const label=$('swlabel').value.trim()||('Sweep '+new Date().toLocaleTimeString([], {hour:'2-digit',minute:'2-digit'}));
  const r=await api('/api/sweep/save',{label,points:SW.pts});
  if(r.error){alert(r.error);return}
  SW.pts=[];swPersist();$('swlabel').value='';$('swbear').value=0;SW.over=r.id;await loadSweeps()};
$('swdel').onclick=async()=>{
  const s=SW.saved.find(x=>x.id===SW.over);if(!s||!confirm('Delete saved sweep "'+s.label+'"?'))return;
  await api('/api/sweep/delete',{id:s.id});SW.over='';await loadSweeps()};
// ---- sweep export (done in the browser, nothing leaves your computer)
function csvText(v){let s=String(v==null?'':v);if(/^[=+\-@\t\r]/.test(s))s="'"+s;  // stop spreadsheets treating labels as formulas
  return /[",\n]/.test(s)?'"'+s.replace(/"/g,'""')+'"':s}
function downloadBlob(name,blob){const a=document.createElement('a');a.href=URL.createObjectURL(blob);a.download=name;
  document.body.appendChild(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(a.href),2000)}
function swFile(s){return(s||'').replace(/[^A-Za-z0-9._-]+/g,'_').replace(/^_+|_+$/g,'')||'sweep'}
$('swcsv').onclick=()=>{
  const sets=[],ov=SW.saved.find(s=>s.id===SW.over);
  if(ov)sets.push([ov.label,ov.points]);
  if(SW.pts.length)sets.push(['Current sweep',SW.pts]);
  if(!sets.length)return;
  const rows=[['sweep','bearing_deg','rssi_dbm','bssid','channel','time_utc']];
  sets.forEach(([name,pts])=>pts.slice().sort((a,b)=>a.b-b.b).forEach(p=>
    rows.push([csvText(name),p.b,p.rssi,csvText(p.bssid),csvText(p.ch),p.t>0?new Date(p.t*1000).toISOString():''])));
  downloadBlob((sets.length>1?'sweeps':swFile(sets[0][0]))+'_sweep.csv',new Blob([rows.map(r=>r.join(',')).join('\r\n')+'\r\n'],{type:'text/csv'}))};
$('swpng').onclick=()=>{
  const cv=$('c6');if(!cv.width)return;
  const o=document.createElement('canvas');o.width=cv.width;o.height=cv.height;
  const c=o.getContext('2d');c.fillStyle=css('--panel');c.fillRect(0,0,o.width,o.height);c.drawImage(cv,0,0);   // the plot itself is transparent
  const ov=SW.saved.find(s=>s.id===SW.over);
  o.toBlob(b=>{if(b)downloadBlob(swFile(ov?ov.label:'current')+'_polar.png',b)},'image/png')};

// ---- nearby networks and channel congestion
let NETS={list:[],busy:false,t:0,now:0,src:'',err:'',own:{}};
function ageTxt(s){s=Math.max(0,Math.round(s));return s<60?s+'s':Math.floor(s/60)+'m'}
async function netsFetch(){try{const r=await api('/api/networks');
  NETS={list:r.networks||[],busy:r.busy,t:r.t,now:r.now,src:r.src,err:r.err,own:r.own||{}};renderNets()}catch(e){}}
function netsPoll(){netsFetch().then(()=>{if(NETS.busy)setTimeout(netsPoll,700)})}
$('scanbtn').onclick=async()=>{NETS.busy=true;renderNets();await api('/api/scan',{});netsPoll()};
$('netband').onchange=()=>drawChannels();
function renderNets(){
  const L=NETS.list;
  $('netmeta').textContent=NETS.busy?'· scanning...':(NETS.t?`· ${L.length} access points · ${ageTxt(NETS.now-NETS.t)} ago · ${NETS.src==='api'?'Wi-Fi API (dBm)':NETS.src==='netsh'?'netsh (dBm estimated from %)':'demo data'}`:'');
  $('scanbtn').disabled=NETS.busy;$('scanbtn').textContent=NETS.busy?'Scanning...':'Scan now';
  const msg=$('netmsg');msg.className='note'+(NETS.err?' warn':'');
  msg.textContent=NETS.err||(NETS.t?'A scan can cause a brief ping blip, so avoid scanning in the middle of a recording.':'Press "Scan now" to list nearby access points and see which channels are crowded. It takes a few seconds.');
  const tbl=$('nettbl');tbl.textContent='';
  if(L.length){
    // SSIDs come from neighbours' routers, so everything here goes in as text, never as HTML
    const hr=tbl.createTHead().insertRow();
    ['Network','Channel','Band','Signal','Radio','BSSID'].forEach(t=>{const th=document.createElement('th');th.textContent=t;hr.appendChild(th)});
    const tb=tbl.createTBody();
    L.slice().sort((a,b)=>b.rssi-a.rssi).forEach(n=>{
      const tr=tb.insertRow();if(n.own)tr.className='you';
      const c0=tr.insertCell();c0.textContent=n.ssid||'(hidden)';
      if(n.own){const t=document.createElement('span');t.className='tag';t.textContent='you';c0.appendChild(t)}
      tr.insertCell().textContent=n.ch==null?'--':n.ch;
      tr.insertCell().textContent=n.band?n.band+' GHz':'--';
      const cs=tr.insertCell(),bar=document.createElement('span');bar.className='sbar';
      bar.style.width=Math.round(Math.max(0,Math.min(1,(n.rssi+95)/55))*60)+'px';
      cs.appendChild(bar);cs.appendChild(document.createTextNode((n.est?'~':'')+Math.round(n.rssi)+' dBm'));
      tr.insertCell().textContent=n.radio||'';
      tr.insertCell().textContent=n.bssid})}
  drawChannels()}
function drawChannels(){
  const L=NETS.list,sel=$('netband'),cv=$('c5');
  const bands=['2.4','5','6'].filter(b=>L.some(n=>n.band===b&&n.ch!=null));
  const sig=bands.join(',');
  if(sel.dataset.sig!==sig){const prev=sel.value;sel.dataset.sig=sig;sel.innerHTML='';
    bands.forEach(b=>{const o=document.createElement('option');o.value=b;o.textContent=b+' GHz';sel.appendChild(o)});
    const on=L.find(n=>n.own),want=bands.includes(prev)?prev:(on&&bands.includes(on.band)?on.band:bands[0]);if(want)sel.value=want}
  const band=sel.value,dpr=window.devicePixelRatio||1,w=cv.clientWidth,h=cv.clientHeight;
  if(!w||!h)return;
  cv.width=w*dpr;cv.height=h*dpr;const c=cv.getContext('2d');c.scale(dpr,dpr);
  if(!band){$('chtxt').textContent='';$('chmeta').textContent='';return}
  $('chmeta').textContent='· estimated load, 20 MHz channels assumed; 1 ≈ one strong AP';
  const ownN=L.find(n=>n.own),ownSsid=ownN?ownN.ssid:(NETS.own.ssid||'');
  const ownHere=!!ownN&&ownN.band===band&&ownN.ch!=null,ownCh=ownHere?ownN.ch:null;
  const aps=L.filter(n=>n.band===band&&n.ch!=null);
  const isMine=n=>!!ownSsid&&n.ssid===ownSsid;
  const wgt=n=>Math.max(0,Math.min(1,(n.rssi+95)/45));
  const cand=band==='2.4'?[1,6,11]:band==='5'?[36,40,44,48,149,153,157,161]:[];
  let chans=[];
  if(band==='2.4'){for(let k=1;k<=13;k++)chans.push(k);if(aps.some(n=>n.ch===14))chans.push(14)}
  else chans=[...new Set([...cand,...aps.map(n=>n.ch)])].sort((a,b)=>a-b);
  const other={},mine={},cnt={};chans.forEach(k=>{other[k]=0;mine[k]=0;cnt[k]=0});
  aps.forEach(n=>{const tgt=isMine(n)?mine:other,wt=wgt(n);
    if(band==='2.4'&&n.ch<=13){for(let k=1;k<=13;k++){const d=Math.abs(n.ch-k);if(d<5)tgt[k]+=wt*(1-d/5)}}
    else if(tgt[n.ch]!==undefined)tgt[n.ch]+=wt;
    if(cnt[n.ch]!==undefined)cnt[n.ch]++});
  const L0=34,R0=8,T0=14,B0=30,pw=w-L0-R0,ph=h-T0-B0;
  const ymax=Math.max(2,Math.ceil(Math.max(...chans.map(k=>other[k]+mine[k]))*1.1)),Y=v=>T0+(1-v/ymax)*ph;
  c.font='11px system-ui,sans-serif';c.strokeStyle=css('--grid');c.fillStyle=css('--mute');c.lineWidth=1;c.textAlign='right';c.textBaseline='middle';
  const ystep=Math.max(1,Math.ceil(ymax/4));
  for(let v=0;v<=ymax;v+=ystep){const py=Math.round(Y(v))+.5;c.beginPath();c.moveTo(L0,py);c.lineTo(w-R0,py);c.stroke();c.fillText(v,L0-6,py)}
  const slot=pw/chans.length,bw=Math.max(4,Math.min(34,slot*0.7));
  chans.forEach((k,i)=>{
    const x=L0+slot*i+(slot-bw)/2,yo=Y(other[k]),ym=Y(other[k]+mine[k]);
    c.fillStyle=css(other[k]<1?'--good':other[k]<2.5?'--warn':'--bad');c.fillRect(x,yo,bw,Y(0)-yo);
    c.fillStyle=css('--acc');c.fillRect(x,ym,bw,yo-ym);
    if(cnt[k]){c.fillStyle=css('--ink');c.font='11px system-ui,sans-serif';c.textAlign='center';c.textBaseline='bottom';c.fillText(cnt[k],x+bw/2,ym-2)}
    const isOwn=ownHere&&k===ownCh;
    c.fillStyle=isOwn?css('--acc'):css('--mute');c.font=(isOwn?'bold ':'')+'11px system-ui,sans-serif';c.textAlign='center';c.textBaseline='top';
    c.fillText(k,x+bw/2,h-B0+5);if(isOwn)c.fillText('you',x+bw/2,h-B0+17)});
  const lines=[],bestC=cand.length?cand.reduce((a,k)=>other[k]<other[a]?k:a,cand[0]):null;
  if(ownHere){
    const same=aps.filter(n=>!isMine(n)&&n.ch===ownCh),ov=other[ownCh];
    lines.push(`Your AP is on channel ${ownCh}: ${same.length?`${same.length} other-network AP${same.length>1?'s':''} on the same channel (strongest ${Math.round(Math.max(...same.map(n=>n.rssi)))} dBm)`:'no other-network AP on the same channel'}; estimated load from other networks ${f1(ov)}.`);
    if(ownN.util!=null)lines.push(`Your AP reports ${ownN.util}% channel utilisation.`);
    if(bestC!=null&&bestC!==ownCh&&other[bestC]<ov*0.6)lines.push(`Channel ${bestC} looks emptier (load ${f1(other[bestC])}). Changing it is a router setting and may be limited by your region or DFS rules.`);
    else if(bestC!=null)lines.push(`No clearly emptier channel among ${cand.join(', ')}.`)}
  else if(bestC!=null)lines.push(`Quietest of the usual channels on this band: ${bestC} (load ${f1(other[bestC])}). Pick the band you are connected on to see how your own channel compares.`);
  lines.push('Bar colour = load from other networks (green low, red high). Blue = access points sharing your network name. Number on top = APs centred on that channel.');
  $('chtxt').style.whiteSpace='pre-line';$('chtxt').textContent=lines.join('\n')}

window.addEventListener('resize',()=>{render();renderCompare();renderAim();drawChannels();swDraw()});
// aim mode pulls only the new readings, so it can poll fast
async function aimFetch(){
  try{const r=await api('/api/live?since='+AIM.lastT);
    if(r.samples.length){AIM.buf.push(...r.samples);AIM.lastT=r.samples[r.samples.length-1].t;
      if(AIM.buf.length>800)AIM.buf.splice(0,AIM.buf.length-800)}
    AIM.now=r.now;AIM.mode=r.mode;AIM.err=r.err;renderAim()}catch(e){}}
$('aimspeed').onchange=async e=>{AIM.fast=e.target.value==='fast';try{localStorage.setItem('wt-speed',e.target.value)}catch(err){}
  if(AIM.on)await api('/api/aim',{on:true,fast:AIM.fast})};
try{if(localStorage.getItem('wt-speed')==='fast'){AIM.fast=true;$('aimspeed').value='fast'}}catch(e){}
// main page: pulls incremental signal readings quickly via /api/live,
// while the heavier state (adapters, recording, iperf) is refreshed once a second
async function mainFetch(){
  try{const r=await api('/api/live?src=main&since='+MAIN.lastT);
    if(r.samples.length){MAIN.buf.push(...r.samples);MAIN.lastT=r.samples[r.samples.length-1].t}
    MAIN.now=r.now;MAIN.mode=r.mode;MAIN.err=r.err;
    while(MAIN.buf.length&&MAIN.buf[0].t<r.now-320)MAIN.buf.shift();
    if(ST){ST.recent=MAIN.buf;ST.now=r.now;render()}}catch(e){}}
loadSessions();tick();netsFetch();loadSweeps();
setInterval(()=>{if(!AIM.on)tick()},1000);
(async function loop(){
  if(AIM.on){await aimFetch();setTimeout(loop,AIM.fast?60:200)}
  else{await mainFetch();setTimeout(loop,MAIN.mode==='netsh'?250:120)}})();
</script></body></html>
"""


def diagnose():
    print("=== netsh wlan show interfaces ===")
    out = run(["netsh", "wlan", "show", "interfaces"])
    print(out or "(no output)")
    infos = parse_netsh(out)
    print("=== what this tool understood ===")
    for i in infos:
        print(i)
    if not infos:
        print("No adapters understood.")
    print("=== ipconfig (router address) ===")
    ipc = run(["ipconfig"])
    for i in infos:
        print(i["name"], "->", parse_ipconfig(ipc, i["name"]))


def main():
    global DEMO
    ap = argparse.ArgumentParser(description="Wi-Fi Link Tester")
    ap.add_argument("--diagnose", action="store_true", help="print what Windows reports, then exit")
    ap.add_argument("--demo", action="store_true", help="use fake data (any OS)")
    ap.add_argument("--no-wlanapi", action="store_true",
                    help="never use the direct Windows Wi-Fi API (netsh only)")
    ap.add_argument("--port", type=int, default=8765)
    ap.add_argument("--no-browser", action="store_true")
    a = ap.parse_args()
    DEMO = a.demo
    FAST["disabled"] = a.no_wlanapi
    if not DEMO and not IS_WIN:
        print("Real readings need Windows (it uses netsh). Use --demo to preview the UI.")
        sys.exit(1)
    if a.diagnose:
        diagnose()
        return
    load_config()
    load_sessions()
    load_sweeps()
    if DEMO:
        IFACES[:] = [
            {"name": "Wi-Fi", "state": "connected", "ssid": "DemoNet", "desc": "Built-in Wi-Fi 6E (demo)"},
            {"name": "Wi-Fi 2", "state": "connected", "ssid": "DemoNet", "desc": "ALFA AWUS036ACHM (demo)"}]
        if CFG["interface"] not in ("Wi-Fi", "Wi-Fi 2"):
            CFG["interface"] = "Wi-Fi 2"
    threading.Thread(target=sampler, daemon=True).start()
    threading.Thread(target=pinger, daemon=True).start()
    srv = ThreadingHTTPServer(("127.0.0.1", a.port), H)
    url = f"http://127.0.0.1:{a.port}/"
    print(f"Link Tester running at {url}  (Ctrl+C to quit)")
    if not a.no_browser:
        threading.Timer(0.8, lambda: webbrowser.open(url)).start()
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        stopped = None
        with LOCK:
            global CURRENT
            if CURRENT:
                CURRENT["ended"] = time.time()
                stopped = CURRENT
                SESSIONS.append(stopped)
                CURRENT = None
        if stopped is not None:
            save_session(stopped)
        close_api()
        print("\nSaved. Bye.")


if __name__ == "__main__":
    main()
