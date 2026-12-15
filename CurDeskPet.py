"""
Pet Cursor Studio v2
====================
Turn ANY image / GIF into a desktop pet that follows your cursor.

Run:        python pet_cursor.py
Needs:      Python 3.8+ and Pillow          (pip install pillow)
Optional:   pip install pystray             -> system tray icon
            pip install tkinterdnd2         -> drag & drop files onto the window
Make .exe:  pip install pyinstaller
            pyinstaller --onefile --noconsole --collect-all tkinterdnd2 pet_cursor.py

Global hotkeys (Windows):  Ctrl+Alt+Shift + H = hide/show pets
                           Ctrl+Alt+Shift + T = drop a treat at the cursor
                           Ctrl+Alt+Shift + S = show/hide this settings window
                           Ctrl+Alt+Shift + P = pause / resume all pets
                           Ctrl+Alt+Shift + F = treat mode (click anywhere to drop treats)
"""

import collections
import copy
import ctypes
import hashlib
import io
import json
import math
import os
import queue
import random
import re
import struct
import subprocess
import sys
import threading
import time
import traceback
import urllib.error
import urllib.request
import wave
import webbrowser
import zipfile

import tkinter as tk
from tkinter import filedialog, messagebox, simpledialog, ttk

from PIL import Image, ImageDraw, ImageFilter, ImageFont, ImageSequence

try:
    from PIL import ImageTk
except Exception:
    ImageTk = None
try:
    import pystray
    HAVE_TRAY = True
except Exception:
    pystray = None
    HAVE_TRAY = False
try:
    from tkinterdnd2 import TkinterDnD, DND_FILES
    HAVE_DND = True
except Exception:
    HAVE_DND = False

IS_WIN = sys.platform.startswith("win")
IS_MAC = sys.platform == "darwin"

if IS_WIN:  # must happen before Tk is created so pixel coordinates are real pixels
    try:
        ctypes.windll.shcore.SetProcessDpiAwareness(1)
    except Exception:
        try:
            ctypes.windll.user32.SetProcessDPIAware()
        except Exception:
            pass

# ------------------------------------------------------------------ constants
HOME = os.path.expanduser("~")
APP_DIR = os.path.join(HOME, ".pet_cursor_studio")
CONFIG_PATH = os.path.join(HOME, ".pet_cursor_studio.json")
DEMO = "__demo__"
KEY_RGB, KEY_HEX = (1, 2, 3), "#010203"
MAX_SIZE = 1024          # biggest displayed sprite edge
MAX_SRC = 512            # source images larger than this are shrunk on load
MAX_FRAMES = 400
ALLOWED_EXT = {".png", ".gif", ".webp", ".jpg", ".jpeg", ".bmp", ".apng"}
CURSOR = "@cursor"
APP_VERSION = "1.0.0"          # bump this each time you publish a new GitHub release
EFFECTS = ["hop", "spin", "shake"]

SLOTS = [("main", "Main / walk"), ("left", "Walk left"), ("right", "Walk right"),
         ("up", "Walk up"), ("down", "Walk down"), ("idle", "Idle (cursor still)"),
         ("sleep", "Sleeping"), ("fidget", "Fidget (idle extra)"), ("react", "Reaction")]
SLOT_KEYS = [s for s, _ in SLOTS]

try:
    RESAMPLE = Image.Resampling.LANCZOS
    NEAREST = Image.Resampling.NEAREST
    BICUBIC = Image.Resampling.BICUBIC
    FLIP_LR = Image.Transpose.FLIP_LEFT_RIGHT
except AttributeError:
    RESAMPLE, NEAREST, BICUBIC, FLIP_LR = (Image.LANCZOS, Image.NEAREST,
                                           Image.BICUBIC, Image.FLIP_LEFT_RIGHT)

DEFAULTS = {
    "name": "Pet", "visible": True, "sprites": {},
    "scale": 100, "opacity": 100, "pixel": False, "match_sizes": True,
    "tilt": 0, "wobble": False, "shadow": False, "trail": 0,
    "flip": True, "faces_right": True,
    "follow": CURSOR, "speed": 40, "off_x": 40, "off_y": 40, "anim": 100, "bounce": False,
    "idle_on": True, "idle_after": 4,
    "sleep_on": False, "sleep_after": 30,
    "wander_on": False, "wander_after": 10,
    "react_click": True, "react_hover": True, "react_fast": False, "react_effect": "hop",
    "treats": True, "flee": False,
    "needs_on": False, "n_food": 80, "n_joy": 80, "n_energy": 100,
    "fidget_on": True, "night_on": False, "night_from": 23, "night_to": 7,
    "perch_on": False, "perch_after": 8, "throw": True, "speech": True,
    "peek_on": False, "peek_after": 15, "hotkey": "",
}
RANGES = {"scale": (5, 500), "opacity": (10, 100), "tilt": (0, 45), "trail": (0, 10),
          "speed": (1, 100), "off_x": (-400, 400), "off_y": (-400, 400), "anim": (10, 400),
          "idle_after": (1, 60), "sleep_after": (5, 300), "wander_after": (3, 120),
          "n_food": (0, 100), "n_joy": (0, 100), "n_energy": (0, 100),
          "night_from": (0, 23), "night_to": (0, 23), "perch_after": (2, 120), "peek_after": (3, 300)}
RESERVED_KEYS = set("HTSPF")
HOTKEY_CHOICES = [""] + [ch for ch in "ABCDEGIJKLMNOQRUVWXYZ0123456789"]

PRESETS = {
    "Lazy cat": dict(speed=10, bounce=False, tilt=4, wobble=False, idle_on=True, idle_after=3,
                     sleep_on=True, sleep_after=15, wander_on=True, wander_after=7, shadow=True),
    "Hyper puppy": dict(speed=85, bounce=True, tilt=25, wobble=True, react_fast=True,
                        react_effect="spin", wander_on=True, wander_after=4, sleep_on=False),
    "Chill turtle": dict(speed=4, bounce=False, tilt=0, sleep_on=True, sleep_after=10,
                         wander_on=False, shadow=True),
    "Ghost": dict(opacity=55, speed=18, trail=6, wobble=True, tilt=10, shadow=False, bounce=False),
    "Bouncy ball": dict(speed=60, bounce=True, tilt=0, wobble=False, react_effect="spin", shadow=True),
    "Needy kitten": dict(speed=45, needs_on=True, fidget_on=True, sleep_on=True, sleep_after=20,
                         react_effect="hop", shadow=True, tilt=6),
    "Window sitter": dict(speed=30, perch_on=True, perch_after=5, sleep_on=True, sleep_after=40,
                          shadow=True, fidget_on=True),
    "Shy shadow": dict(speed=30, off_x=0, off_y=70, opacity=70, shadow=True, react_hover=False),
}


def log(msg, _seen=set()):
    if msg in _seen:
        return
    _seen.add(msg)
    try:
        os.makedirs(APP_DIR, exist_ok=True)
        p = os.path.join(APP_DIR, "log.txt")
        if os.path.exists(p) and os.path.getsize(p) > 200000:
            os.remove(p)
        with open(p, "a", encoding="utf-8") as f:
            f.write("%s  %s\n" % (time.strftime("%Y-%m-%d %H:%M:%S"), msg))
    except Exception:
        pass


def clean_cfg(d):
    """Merge a (possibly old / hostile) dict with defaults and clamp values."""
    cfg = copy.deepcopy(DEFAULTS)
    if not isinstance(d, dict):
        return cfg
    d = dict(d)
    if "path" in d and "sprites" not in d:            # v1 config migration
        d["sprites"] = {"main": d["path"]}
    for k, dv in DEFAULTS.items():
        if k not in d:
            continue
        v = d[k]
        if k == "sprites":
            if isinstance(v, dict):
                cfg[k] = {s: p for s, p in v.items() if s in SLOT_KEYS and isinstance(p, str)}
        elif isinstance(dv, bool):
            cfg[k] = bool(v)
        elif isinstance(dv, int):
            try:
                v = int(v)
            except (TypeError, ValueError):
                continue
            lo, hi = RANGES.get(k, (-10 ** 6, 10 ** 6))
            cfg[k] = max(lo, min(hi, v))
        elif isinstance(dv, str) and isinstance(v, str):
            cfg[k] = v[:40]
    if cfg["react_effect"] not in EFFECTS:
        cfg["react_effect"] = "hop"
    if cfg["hotkey"] not in HOTKEY_CHOICES:
        cfg["hotkey"] = ""
    if not cfg["sprites"].get("main"):
        cfg["sprites"]["main"] = DEMO
    return cfg


# =========================================================== Win32 layered layer
class LayeredError(Exception):
    pass


class POINT(ctypes.Structure):
    _fields_ = [("x", ctypes.c_int32), ("y", ctypes.c_int32)]


class RECT(ctypes.Structure):
    _fields_ = [("left", ctypes.c_long), ("top", ctypes.c_long),
                ("right", ctypes.c_long), ("bottom", ctypes.c_long)]


class SIZE(ctypes.Structure):
    _fields_ = [("cx", ctypes.c_int32), ("cy", ctypes.c_int32)]


class BLENDFUNCTION(ctypes.Structure):
    _fields_ = [("BlendOp", ctypes.c_ubyte), ("BlendFlags", ctypes.c_ubyte),
                ("SourceConstantAlpha", ctypes.c_ubyte), ("AlphaFormat", ctypes.c_ubyte)]


class BITMAPINFOHEADER(ctypes.Structure):
    _fields_ = [("biSize", ctypes.c_uint32), ("biWidth", ctypes.c_int32),
                ("biHeight", ctypes.c_int32), ("biPlanes", ctypes.c_uint16),
                ("biBitCount", ctypes.c_uint16), ("biCompression", ctypes.c_uint32),
                ("biSizeImage", ctypes.c_uint32), ("biXPelsPerMeter", ctypes.c_int32),
                ("biYPelsPerMeter", ctypes.c_int32), ("biClrUsed", ctypes.c_uint32),
                ("biClrImportant", ctypes.c_uint32)]


class BITMAPINFO(ctypes.Structure):
    _fields_ = [("bmiHeader", BITMAPINFOHEADER), ("bmiColors", ctypes.c_uint32 * 1)]


if IS_WIN:
    u32 = ctypes.WinDLL("user32", use_last_error=True)
    g32 = ctypes.WinDLL("gdi32", use_last_error=True)
    _VP, _I, _U, _D = ctypes.c_void_p, ctypes.c_int, ctypes.c_uint, ctypes.c_uint32
    u32.CreateWindowExW.argtypes = [_D, ctypes.c_wchar_p, ctypes.c_wchar_p, _D,
                                    _I, _I, _I, _I, _VP, _VP, _VP, _VP]
    u32.CreateWindowExW.restype = _VP
    u32.DestroyWindow.argtypes = [_VP]
    u32.DestroyWindow.restype = _I
    u32.ShowWindow.argtypes = [_VP, _I]
    u32.ShowWindow.restype = _I
    u32.SetWindowPos.argtypes = [_VP, _VP, _I, _I, _I, _I, _U]
    u32.SetWindowPos.restype = _I
    u32.UpdateLayeredWindow.argtypes = [_VP, _VP, ctypes.POINTER(POINT), ctypes.POINTER(SIZE),
                                        _VP, ctypes.POINTER(POINT), _D,
                                        ctypes.POINTER(BLENDFUNCTION), _D]
    u32.UpdateLayeredWindow.restype = _I
    u32.GetCursorPos.argtypes = [ctypes.POINTER(POINT)]
    u32.GetCursorPos.restype = _I
    u32.GetAsyncKeyState.argtypes = [_I]
    u32.GetAsyncKeyState.restype = ctypes.c_short
    u32.GetSystemMetrics.argtypes = [_I]
    u32.GetSystemMetrics.restype = _I
    u32.GetForegroundWindow.argtypes = []
    u32.GetForegroundWindow.restype = _VP
    u32.GetWindowRect.argtypes = [_VP, ctypes.POINTER(RECT)]
    u32.GetWindowRect.restype = _I
    u32.IsZoomed.argtypes = [_VP]
    u32.IsZoomed.restype = _I
    u32.IsIconic.argtypes = [_VP]
    u32.IsIconic.restype = _I
    g32.CreateCompatibleDC.argtypes = [_VP]
    g32.CreateCompatibleDC.restype = _VP
    g32.CreateDIBSection.argtypes = [_VP, ctypes.POINTER(BITMAPINFO), _U,
                                     ctypes.POINTER(_VP), _VP, _D]
    g32.CreateDIBSection.restype = _VP
    g32.SelectObject.argtypes = [_VP, _VP]
    g32.SelectObject.restype = _VP
    g32.DeleteObject.argtypes = [_VP]
    g32.DeleteObject.restype = _I
    g32.DeleteDC.argtypes = [_VP]
    g32.DeleteDC.restype = _I
    HWND_TOPMOST = ctypes.c_void_p(-1)
    WS_POPUP = 0x80000000
    WS_EX_TOPMOST, WS_EX_TOOLWINDOW, WS_EX_TRANSPARENT = 0x8, 0x80, 0x20
    WS_EX_LAYERED, WS_EX_NOACTIVATE = 0x80000, 0x08000000
    SWP_NOSIZE, SWP_NOMOVE, SWP_NOZORDER, SWP_NOACTIVATE = 0x1, 0x2, 0x4, 0x10


def key_down(vk):
    return IS_WIN and bool(u32.GetAsyncKeyState(vk) & 0x8000)


class Entry:
    """One ready-to-show image (RGBA canvas). Converts lazily to what the window needs."""
    __slots__ = ("img", "size", "_bgra", "photo")

    def __init__(self, img):
        self.img, self.size, self._bgra, self.photo = img, img.size, None, None

    def bgra(self):
        if self._bgra is None:
            r, g, b, a = self.img.convert("RGBa").split()      # premultiplied alpha
            self._bgra = Image.merge("RGBA", (b, g, r, a)).tobytes()
        return self._bgra


class LayeredWindow:
    """Borderless, click-through, per-pixel-alpha window (smooth edges)."""

    def __init__(self):
        if not IS_WIN:
            raise LayeredError("not windows")
        ex = (WS_EX_LAYERED | WS_EX_TRANSPARENT | WS_EX_TOOLWINDOW |
              WS_EX_TOPMOST | WS_EX_NOACTIVATE)
        self.hwnd = u32.CreateWindowExW(ex, "Static", None, WS_POPUP, 0, 0, 1, 1,
                                        None, None, None, None)
        if not self.hwnd:
            raise LayeredError("CreateWindowEx failed %s" % ctypes.get_last_error())
        self.memdc = g32.CreateCompatibleDC(None)
        self.bmp, self.bits, self.dib_size = None, ctypes.c_void_p(), (0, 0)
        self.entry, self.alpha, self.shown = None, 255, False

    def _ensure(self, w, h):
        if self.bmp and self.dib_size == (w, h):
            return
        bi = BITMAPINFO()
        bi.bmiHeader.biSize = ctypes.sizeof(BITMAPINFOHEADER)
        bi.bmiHeader.biWidth, bi.bmiHeader.biHeight = w, -h        # top-down
        bi.bmiHeader.biPlanes, bi.bmiHeader.biBitCount = 1, 32
        bits = ctypes.c_void_p()
        bmp = g32.CreateDIBSection(self.memdc, ctypes.byref(bi), 0, ctypes.byref(bits), None, 0)
        if not bmp:
            raise LayeredError("CreateDIBSection failed")
        g32.SelectObject(self.memdc, bmp)
        if self.bmp:
            g32.DeleteObject(self.bmp)
        self.bmp, self.bits, self.dib_size = bmp, bits, (w, h)

    def draw(self, entry, left, top, alpha):
        w, h = entry.size
        self._ensure(w, h)
        data = entry.bgra()
        ctypes.memmove(self.bits, data, len(data))
        pt, sz, src = POINT(int(left), int(top)), SIZE(w, h), POINT(0, 0)
        bf = BLENDFUNCTION(0, 0, max(0, min(255, int(alpha))), 1)   # SRC_OVER, per-pixel alpha
        ok = u32.UpdateLayeredWindow(self.hwnd, None, ctypes.byref(pt), ctypes.byref(sz),
                                     self.memdc, ctypes.byref(src), 0, ctypes.byref(bf), 2)
        if not ok:
            raise LayeredError("UpdateLayeredWindow failed %s" % ctypes.get_last_error())
        self.entry, self.alpha = entry, alpha
        if not self.shown:
            self.show(True)

    def move(self, left, top):
        u32.SetWindowPos(self.hwnd, None, int(left), int(top), 0, 0,
                         SWP_NOSIZE | SWP_NOZORDER | SWP_NOACTIVATE)

    def show(self, flag):
        u32.ShowWindow(self.hwnd, 4 if flag else 0)      # SW_SHOWNOACTIVATE / SW_HIDE
        self.shown = flag

    def raise_top(self):
        u32.SetWindowPos(self.hwnd, HWND_TOPMOST, 0, 0, 0, 0,
                         SWP_NOMOVE | SWP_NOSIZE | SWP_NOACTIVATE)

    def destroy(self):
        try:
            u32.DestroyWindow(self.hwnd)
            if self.bmp:
                g32.DeleteObject(self.bmp)
            g32.DeleteDC(self.memdc)
        except Exception:
            pass


class TkWindow:
    """Fallback (colour-key transparency, hard edges). Used if layered windows fail / non-Windows."""

    def __init__(self, root):
        self.win = tk.Toplevel(root)
        self.win.overrideredirect(True)
        self.win.attributes("-topmost", True)
        bg = KEY_HEX
        if IS_MAC:
            bg = "systemTransparent"
            self.win.attributes("-transparent", True)
        else:
            try:
                self.win.attributes("-transparentcolor", KEY_HEX)
            except tk.TclError:
                pass
        self.win.configure(bg=bg)
        self.lbl = tk.Label(self.win, bg=bg, bd=0, highlightthickness=0)
        self.lbl.pack()
        self.entry, self.alpha, self.shown = None, 255, False
        self.win.withdraw()
        if IS_WIN:      # make the fallback window click-through too
            try:
                self.win.update_idletasks()
                hwnd = ctypes.windll.user32.GetParent(self.win.winfo_id()) or self.win.winfo_id()
                st = ctypes.windll.user32.GetWindowLongW(hwnd, -20)
                ctypes.windll.user32.SetWindowLongW(hwnd, -20, st | 0x80000 | 0x20 | 0x80)
            except Exception:
                pass

    def _photo(self, entry):
        im = entry.img
        if IS_MAC:
            return ImageTk.PhotoImage(im)
        mask = im.getchannel("A").point(lambda a: 255 if a >= 128 else 0)
        bg = Image.new("RGB", im.size, KEY_RGB)
        bg.paste(im.convert("RGB"), mask=mask)
        return ImageTk.PhotoImage(bg)

    def draw(self, entry, left, top, alpha):
        if entry.photo is None:
            entry.photo = self._photo(entry)
        self.lbl.configure(image=entry.photo)
        self.win.geometry("+%d+%d" % (left, top))
        try:
            self.win.attributes("-alpha", max(0.05, alpha / 255.0))
        except tk.TclError:
            pass
        self.entry, self.alpha = entry, alpha
        if not self.shown:
            self.show(True)

    def move(self, left, top):
        self.win.geometry("+%d+%d" % (left, top))

    def show(self, flag):
        (self.win.deiconify if flag else self.win.withdraw)()
        self.shown = flag

    def raise_top(self):
        try:
            self.win.attributes("-topmost", True)
            self.win.lift()
        except tk.TclError:
            pass

    def destroy(self):
        try:
            self.win.destroy()
        except Exception:
            pass


def safe_draw(owner, entry, left, top, alpha):
    """Draw; if layered windows misbehave, switch this owner to the Tk fallback."""
    global LAYERED_OK
    try:
        owner.win.draw(entry, left, top, alpha)
    except LayeredError as e:
        log("layered draw failed, falling back to Tk windows: %s" % e)
        LAYERED_OK = False
        owner.win.destroy()
        owner.win = TkWindow(owner.app.root)
        owner.win.draw(entry, left, top, alpha)


LAYERED_OK = IS_WIN


# ================================================================ image helpers
class LRU:
    def __init__(self, max_bytes):
        self.d, self.bytes, self.max = collections.OrderedDict(), 0, max_bytes

    def get(self, k):
        v = self.d.get(k)
        if v is None:
            return None
        self.d.move_to_end(k)
        return v[0]

    def put(self, k, v, cost):
        if k in self.d:
            self.bytes -= self.d.pop(k)[1]
        self.d[k] = (v, cost)
        self.bytes += cost
        while self.bytes > self.max and len(self.d) > 1:
            _, (_, c) = self.d.popitem(last=False)
            self.bytes -= c


FRAMES = LRU(120 * 1024 * 1024)
ENTRIES = LRU(160 * 1024 * 1024)
SPRITES = {}


def demo_frames():
    frames = []
    for blink in (False, True):
        im = Image.new("RGBA", (128, 128), (0, 0, 0, 0))
        d = ImageDraw.Draw(im)
        d.polygon([(22, 50), (30, 8), (58, 34)], fill=(240, 160, 70, 255))
        d.polygon([(106, 50), (98, 8), (70, 34)], fill=(240, 160, 70, 255))
        d.ellipse([14, 26, 114, 118], fill=(250, 180, 90, 255), outline=(120, 70, 20, 255), width=3)
        if blink:
            d.line([34, 66, 54, 66], fill=(40, 25, 10, 255), width=4)
            d.line([74, 66, 94, 66], fill=(40, 25, 10, 255), width=4)
        else:
            d.ellipse([34, 56, 54, 78], fill=(40, 25, 10, 255))
            d.ellipse([74, 56, 94, 78], fill=(40, 25, 10, 255))
        d.polygon([(58, 84), (70, 84), (64, 92)], fill=(220, 90, 110, 255))
        d.line([64, 92, 64, 100], fill=(120, 70, 20, 255), width=3)
        d.arc([48, 94, 64, 108], 0, 180, fill=(120, 70, 20, 255), width=3)
        d.arc([64, 94, 80, 108], 0, 180, fill=(120, 70, 20, 255), width=3)
        frames.append(im)
    return frames, [2000, 150]


class Sprite:
    def __init__(self, path, frames, durs):
        self.path, self.frames, self.durs = path, frames, durs
        self.n = len(frames)
        self.w, self.h = frames[0].size


def load_sprite(path):
    if path in SPRITES:
        return SPRITES[path]
    if path == DEMO:
        frames, durs = demo_frames()
    else:
        frames, durs = [], []
        with Image.open(path) as im:
            for i, fr in enumerate(ImageSequence.Iterator(im)):
                if i >= MAX_FRAMES:
                    break
                durs.append(max(20, int(fr.info.get("duration", 100) or 100)))
                f = fr.convert("RGBA")
                if max(f.size) > MAX_SRC:
                    f.thumbnail((MAX_SRC, MAX_SRC), RESAMPLE)
                frames.append(f.copy())
        if not frames:
            raise ValueError("no frames in image")
    SPRITES[path] = Sprite(path, frames, durs)
    return SPRITES[path]


def get_frame(sp, idx, pxs, mirror, pixel):
    key = (sp.path, idx, pxs, mirror, pixel)
    im = FRAMES.get(key)
    if im is None:
        fr = sp.frames[idx]
        w = max(1, min(MAX_SIZE, int(round(fr.width * pxs))))
        h = max(1, min(MAX_SIZE, int(round(fr.height * pxs))))
        im = fr.resize((w, h), NEAREST if pixel else RESAMPLE)
        if mirror:
            im = im.transpose(FLIP_LR)
        FRAMES.put(key, im, w * h * 4)
    return im


def _draw_z(d, x, y, s):
    pts = [((x, y), (x + s, y)), ((x + s, y), (x, y + s)), ((x, y + s), (x + s, y + s))]
    wd = max(2, s // 4)
    for col, extra in (((30, 40, 90, 255), 3), ((205, 228, 255, 255), 0)):
        for a, b in pts:
            d.line([a, b], fill=col, width=wd + extra)


def build_entry(frame, angle, shadow, zzz):
    """Compose sprite (+ tilt, shadow, Zzz) onto a transparent canvas centred on the sprite."""
    w, h = frame.size
    m = max(w, h)
    pad = 3
    if shadow:
        pad = max(pad, int(0.16 * m) + 3)
    if zzz >= 0:
        pad = max(pad, int(0.6 * m))
    side = int(math.ceil(math.hypot(w, h))) + 2 * pad + 4
    cx = cy = side // 2
    if shadow:
        canvas = Image.new("RGBA", (side, side), (0, 0, 0, 0))
        ry, rx = 0.07 * h + 2, 0.38 * w
        ys = cy + h / 2.0 - ry * 0.3
        ImageDraw.Draw(canvas).ellipse([cx - rx, ys - ry, cx + rx, ys + ry], fill=(0, 0, 0, 105))
        canvas = canvas.filter(ImageFilter.GaussianBlur(max(2, ry * 0.6)))
    else:
        canvas = Image.new("RGBA", (side, side), (0, 0, 0, 0))
    spr = frame.rotate(angle, resample=BICUBIC, expand=True) if angle else frame
    x, y = (side - spr.width) // 2, (side - spr.height) // 2
    if x < 0 or y < 0:
        spr = spr.crop((max(0, -x), max(0, -y), spr.width - max(0, -x), spr.height - max(0, -y)))
        x, y = max(0, x), max(0, y)
    canvas.alpha_composite(spr, (x, y))
    if zzz >= 0:
        d = ImageDraw.Draw(canvas)
        base = max(8, int(0.16 * m))
        for i in range(3):
            s = int(base * (0.6 + 0.3 * i))
            _draw_z(d, cx + int(0.28 * w) + i * int(base * 0.9),
                    cy - int(0.5 * h) - i * int(base * 0.9) - zzz * int(base * 0.25), s)
    return Entry(canvas)


_TREAT = []


def treat_entry():
    if not _TREAT:
        S = 128
        im = Image.new("RGBA", (S, S), (0, 0, 0, 0))
        d = ImageDraw.Draw(im)
        d.ellipse([10, 10, 118, 118], fill=(222, 170, 90, 255), outline=(140, 90, 40, 255), width=6)
        for x, y in [(44, 42), (78, 56), (52, 82), (86, 88), (40, 66)]:
            d.ellipse([x - 9, y - 9, x + 9, y + 9], fill=(70, 40, 20, 255))
        _TREAT.append(Entry(im.resize((30, 30), RESAMPLE)))
    return _TREAT[0]


def effect_offsets(effect, p, w, h):
    """(dx, dy, angle) for a reaction at progress p in 0..1."""
    if effect == "spin":
        e = p * p * (3 - 2 * p)
        return 0.0, 0.0, 360.0 * e
    if effect == "shake":
        s = math.sin(p * math.pi * 14)
        return s * 0.15 * w * (1 - p), 0.0, s * 10 * (1 - p)
    return 0.0, -abs(math.sin(p * math.pi * 2)) * 0.5 * h * (1 - 0.5 * p), 0.0   # hop


REACT_DUR = {"hop": 0.8, "spin": 0.7, "shake": 0.7}


# ==================================================================== behaviour
# ======================================================================= sound
SOUND_ON = [True]
SOUNDS = {}
try:
    import winsound
except Exception:
    winsound = None


def _synth(kind):
    sr, out = 22050, []

    def tone(f0, f1, dur, vol=0.4, noise=0.0):
        n, ph = int(sr * dur), 0.0
        for i in range(n):
            t = i / float(n)
            ph += 2 * math.pi * (f0 + (f1 - f0) * t) / sr
            amp = min(1.0, i / 200.0) * (1 - t) ** 1.5
            v = math.sin(ph) * (1 - noise) + random.uniform(-1, 1) * noise
            out.append(int(32767 * vol * amp * v))

    if kind == "munch":
        tone(0, 0, 0.06, 0.5, 1.0)
        out.extend([0] * 900)
        tone(0, 0, 0.06, 0.5, 1.0)
    elif kind == "squeak":
        tone(600, 1250, 0.14)
    elif kind == "boing":
        tone(320, 110, 0.25)
    else:                                       # "whee"
        tone(480, 1000, 0.3)
    buf = io.BytesIO()
    w = wave.open(buf, "wb")
    w.setnchannels(1)
    w.setsampwidth(2)
    w.setframerate(sr)
    w.writeframes(struct.pack("<%dh" % len(out), *out))
    w.close()
    return buf.getvalue()


def play(kind):
    if not (IS_WIN and winsound and SOUND_ON[0]):
        return
    try:
        data = SOUNDS.get(kind)
        if data is None:
            data = SOUNDS[kind] = _synth(kind)
        winsound.PlaySound(data, winsound.SND_MEMORY | winsound.SND_ASYNC)
    except Exception:
        pass


# ============================================================== speech bubbles
_FONT = []
BUBBLES = {}


def _font():
    if not _FONT:
        for name in ("segoeui.ttf", "arial.ttf", "DejaVuSans.ttf"):
            try:
                _FONT.append(ImageFont.truetype(name, 15))
                break
            except Exception:
                pass
        else:
            try:
                _FONT.append(ImageFont.load_default(15))
            except Exception:
                _FONT.append(ImageFont.load_default())
    return _FONT[0]


def bubble_entry(text):
    e = BUBBLES.get(text)
    if e is not None:
        return e
    f = _font()
    bb = ImageDraw.Draw(Image.new("RGBA", (1, 1))).multiline_textbbox((0, 0), text, font=f)
    tw, th = bb[2] - bb[0], bb[3] - bb[1]
    pad, tail = 8, 9
    W, H = tw + 2 * pad + 4, th + 2 * pad + tail + 4
    im = Image.new("RGBA", (W, H), (0, 0, 0, 0))
    d = ImageDraw.Draw(im)
    body = [1, 1, W - 2, H - tail - 2]
    try:
        d.rounded_rectangle(body, radius=10, fill=(255, 255, 255, 245), outline=(55, 55, 55, 255), width=2)
    except AttributeError:
        d.rectangle(body, fill=(255, 255, 255, 245), outline=(55, 55, 55, 255))
    mx, by = W // 2, H - tail - 2
    d.polygon([(mx - 6, by), (mx + 6, by), (mx, H - 2)], fill=(255, 255, 255, 245), outline=(55, 55, 55, 255))
    d.line([(mx - 5, by), (mx + 5, by)], fill=(255, 255, 255, 245), width=3)
    d.multiline_text((pad + 2 - bb[0], pad + 2 - bb[1]), text, font=f, fill=(25, 25, 25, 255))
    if len(BUBBLES) > 48:
        BUBBLES.clear()
    e = BUBBLES[text] = Entry(im)
    return e


# ================================================== starter pets + sprite sheets
STARTERS = {
    "Slime": dict(scale=80, bounce=True, speed=35, shadow=True),
    "Ghost": dict(scale=80, opacity=80, wobble=True, speed=18, trail=3, tilt=8),
    "Robot": dict(scale=80, speed=28, tilt=5, shadow=True),
}
GALLERY_DIR = os.path.join(APP_DIR, "gallery")


def starter_frames(kind):
    frames = []
    for ph in (0, 1):
        im = Image.new("RGBA", (128, 128), (0, 0, 0, 0))
        d = ImageDraw.Draw(im)
        if kind == "Slime":
            sq = 6 * ph
            d.ellipse([14 - sq, 54 + sq, 114 + sq, 118], fill=(110, 220, 120, 255),
                      outline=(40, 130, 70, 255), width=3)
            for ex in (38, 76):
                d.ellipse([ex, 72 + sq // 2, ex + 16, 90 + sq // 2], fill=(255, 255, 255, 255))
                d.ellipse([ex + 5, 78 + sq // 2, ex + 12, 88 + sq // 2], fill=(20, 50, 30, 255))
            d.arc([54, 88 + sq // 2, 74, 102 + sq // 2], 0, 180, fill=(30, 80, 40, 255), width=3)
        elif kind == "Ghost":
            b = 4 * ph
            col = (236, 242, 255, 240)
            d.ellipse([24, 14 + b, 104, 94 + b], fill=col)
            d.rectangle([24, 54 + b, 104, 104 + b], fill=col)
            for i in range(4):
                d.ellipse([24 + i * 20, 94 + b, 44 + i * 20, 116 + b], fill=col)
            for ex in (44, 72):
                d.ellipse([ex, 44 + b, ex + 12, 62 + b], fill=(30, 30, 50, 255))
            d.ellipse([58, 70 + b, 70, 84 + b], fill=(30, 30, 50, 255))
        else:                                   # Robot
            d.line([(64, 30), (64, 14)], fill=(90, 90, 110, 255), width=4)
            d.ellipse([56, 6, 72, 22], fill=(235, 60, 60, 255) if ph else (110, 30, 30, 255))
            d.rounded_rectangle([26, 30, 102, 100], radius=12, fill=(150, 170, 200, 255),
                                outline=(70, 80, 110, 255), width=3)
            for ex in (42, 72):
                d.rectangle([ex, 50, ex + 14, 64], fill=(90, 240, 255, 255))
            d.line([(46, 82), (82, 82)], fill=(60, 70, 100, 255), width=4)
            d.rectangle([40, 100, 54, 114 + 2 * ph], fill=(90, 100, 130, 255))
            d.rectangle([74, 100, 88, 116 - 2 * ph], fill=(90, 100, 130, 255))
        frames.append(im)
    return frames, [400, 400]


def starter_path(kind):
    path = os.path.join(APP_DIR, "starters", kind.lower() + ".png")
    if not os.path.exists(path):
        os.makedirs(os.path.dirname(path), exist_ok=True)
        frames, durs = starter_frames(kind)
        frames[0].save(path, "PNG", save_all=True, append_images=frames[1:], duration=durs, loop=0)
    return path


def slice_sheet(path, cols, rows, ms, tag="sheet"):
    """Cut a sprite-sheet grid into frames and save it as an animated PNG."""
    im = Image.open(path).convert("RGBA")
    fw, fh = im.width // cols, im.height // rows
    if fw < 1 or fh < 1:
        raise ValueError("grid is bigger than the image")
    frames = []
    for r in range(rows):
        for c in range(cols):
            fr = im.crop((c * fw, r * fh, (c + 1) * fw, (r + 1) * fh))
            if fr.getchannel("A").getbbox() is not None:        # skip empty cells
                frames.append(fr)
    if not frames:
        raise ValueError("no visible frames found in that grid")
    frames = frames[:MAX_FRAMES]
    d = os.path.join(APP_DIR, "sheets")
    os.makedirs(d, exist_ok=True)
    out = os.path.join(d, "%s_%d.png" % (tag, int(time.time() * 1000)))
    frames[0].save(out, "PNG", save_all=True, append_images=frames[1:], duration=int(ms), loop=0, disposal=2)
    return out, len(frames)


def parse_ver(tag):
    nums = re.findall(r"\d+", tag or "")
    return tuple(int(n) for n in nums[:4]) or (0,)


def fetch_latest(repo):
    """Ask GitHub for the newest release of 'owner/name'. Returns (tag, page_url)."""
    if not re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", repo or ""):
        raise ValueError("The repo must look like  owner/name  (for example  alex/pet-cursor)")
    req = urllib.request.Request(
        "https://api.github.com/repos/%s/releases/latest" % repo,
        headers={"User-Agent": "PetCursorStudio", "Accept": "application/vnd.github+json"})
    try:
        with urllib.request.urlopen(req, timeout=8) as r:
            data = json.loads(r.read().decode("utf-8"))
    except urllib.error.HTTPError as e:
        if e.code == 404:
            raise ValueError("No published release found for %s yet" % repo)
        raise
    return str(data.get("tag_name", "")), str(data.get("html_url", "https://github.com/" + repo))


def open_folder(path):
    try:
        os.makedirs(path, exist_ok=True)
        if IS_WIN:
            os.startfile(path)
        else:
            subprocess.Popen(["open" if IS_MAC else "xdg-open", path])
    except Exception as e:
        log("open folder failed: %s" % e)


class Env:
    now = dt = px = py = pspeed = cursor_idle = 0.0
    click = hidden = down = alt = False
    sw, sh, ox, oy = 1920, 1080, 0, 0
    treats, by_name, pets = (), {}, ()
    eat = None
    paused = False
    winrect = None
    grab_owner = None


class Treat:
    def __init__(self, app, x, y, now):
        self.app, self.x, self.y, self.born = app, x, y, now
        self.win = app.new_window()
        safe_draw(self, treat_entry(), int(x - 15), int(y - 15), 255)

    def destroy(self):
        self.win.destroy()


class Pet:
    def __init__(self, app, cfg):
        self.app, self.cfg = app, cfg
        self.errors, self.sprites = [], {}
        for slot in SLOT_KEYS:
            self.load_slot(slot)
        self.win, self.ghosts = app.new_window(), []
        px, py = app.pointer()
        self.x, self.y = float(px + cfg["off_x"]), float(py + cfg["off_y"])
        self.vx = self.vy = 0.0
        self.w = self.h = 64
        self.state, self.moving, self.still_t = "follow", False, 0.0
        self.hdir, self.react, self.react_cool, self.hover_t, self.hover_cool = "right", None, 0, 0.0, 0
        self.ang, self.bt = 0.0, 0.0
        self.cur_slot, self.fidx, self.anim_t = None, 0, 0.0
        self.wtarget, self.wwait = None, 0.0
        self.ftarget, self.fexpire = None, 0.0
        self.now, self.slow = 0.0, 1.0
        self.grab, self.thrown, self.tumble = None, None, 0.0
        self.gh = collections.deque(maxlen=8)
        self.food, self.joy, self.energy = (float(cfg["n_food"]), float(cfg["n_joy"]),
                                            float(cfg["n_energy"]))
        self.nsync, self.hungry_say = 0.0, 0.0
        self.pfx, self.fidget_until, self.next_fidget = None, 0.0, 0.0
        self.pk, self.pang = None, 0.0
        self.bubble, self.bwin = None, None
        self.hist = collections.deque(maxlen=64)
        self.shown_entry, self.shown_alpha, self.on_screen = None, -1, False
        self.last_entry, self.last_raise = None, 0.0

    # ---- sprites
    def load_slot(self, slot):
        path = self.cfg["sprites"].get(slot)
        self.sprites.pop(slot, None)
        if not path:
            return
        try:
            self.sprites[slot] = load_sprite(path)
        except Exception as e:
            self.errors.append("%s: %s" % (slot, e))
            log("load %s failed: %s" % (path, e))
            if slot == "main":
                self.cfg["sprites"]["main"] = DEMO
                self.sprites["main"] = load_sprite(DEMO)
            else:
                self.cfg["sprites"].pop(slot, None)
        if "main" not in self.sprites:
            self.cfg["sprites"]["main"] = DEMO
            self.sprites["main"] = load_sprite(DEMO)

    def norm(self, slot):
        if slot == "main" or not self.cfg["match_sizes"]:
            return 1.0
        m, s = self.sprites["main"], self.sprites[slot]
        return max(0.1, min(10.0, math.sqrt((m.w * m.h) / float(s.w * s.h))))

    def cfg_changed(self):
        self.shown_entry = None

    # ---- helpers
    def hit(self, px, py, margin=10):
        return abs(px - self.x) <= self.w / 2 + margin and abs(py - self.y) <= self.h / 2 + margin

    def start_react(self, now, effect=None):
        if self.react is None:
            e = effect or self.cfg["react_effect"]
            self.react = (e, now, REACT_DUR[e])

    def say(self, text, secs=2.5):
        if self.cfg["speech"]:
            self.bubble = (text, self.now + secs)

    def on_petted(self):
        if self.cfg["needs_on"]:
            self.joy = min(100.0, self.joy + 18)
        self.say(random.choice(("<3", "Hehe!", "More!", "Purr~")), 1.8)
        play("squeak")

    def on_fed(self):
        self.food = min(100.0, self.food + 35)
        self.joy = min(100.0, self.joy + 10)
        self.say("Yum!", 1.8)
        play("munch")

    def mood(self):
        if not self.cfg["needs_on"]:
            return ""
        if self.energy < 10:
            return "sleepy"
        if self.food < 20:
            return "hungry"
        if self.joy < 20:
            return "sad"
        if self.joy > 70 and self.food > 50:
            return "happy"
        return "ok"

    @staticmethod
    def is_night(c):
        h = time.localtime().tm_hour
        a, b = c["night_from"], c["night_to"]
        return (h >= a or h < b) if a > b else (a <= h < b)

    def _fly(self, env, dt):
        vx, vy = self.thrown
        vy += 2600.0 * dt
        self.x += vx * dt
        self.y += vy * dt
        hw, hh = self.w / 2.0, self.h / 2.0
        left, right = env.ox + hw, env.ox + env.sw - hw
        top, floor = env.oy + hh, env.oy + env.sh - hh - 40
        if self.x < left:
            self.x, vx = left, abs(vx) * 0.7
        elif self.x > right:
            self.x, vx = right, -abs(vx) * 0.7
        if self.y < top:
            self.y, vy = top, abs(vy) * 0.7
        on_floor = False
        if self.y >= floor:
            self.y = floor
            if vy > 350:
                play("boing")
            vy = -vy * 0.55
            if abs(vy) < 250:
                vy = 0.0
            vx *= 0.88
            on_floor = True
        else:
            self.tumble -= vx * 0.4 * dt
        if on_floor and abs(vx) < 40 and vy == 0.0:
            self.thrown = None
            self.tumble = ((self.tumble + 180.0) % 360.0) - 180.0
            self.react = None
            self.start_react(self.now, "shake")
        else:
            self.thrown = [vx, vy]

    def _smooth(self, tx, ty, dt):
        dx, dy = tx - self.x, ty - self.y
        d = math.hypot(dx, dy)
        if d < 0.01:
            return
        rate = (0.6 + self.cfg["speed"] * 0.17) * self.slow
        step = min(d * (1 - math.exp(-rate * dt)), (400 + self.cfg["speed"] * 40) * dt * self.slow)
        self.x += dx / d * step
        self.y += dy / d * step

    def _linear(self, tx, ty, pxps, dt):
        dx, dy = tx - self.x, ty - self.y
        d = math.hypot(dx, dy)
        if d < 0.01:
            return 0.0
        step = min(d, pxps * dt)
        self.x += dx / d * step
        self.y += dy / d * step
        return d - step

    def _wander(self, env, dt):
        if self.wtarget is None:
            if env.now < self.wwait:
                return
            m = 60
            self.wtarget = (random.randint(env.ox + m, max(env.ox + m + 1, env.ox + env.sw - m)),
                            random.randint(env.oy + m, max(env.oy + m + 1, env.oy + env.sh - m)))
        if self._linear(self.wtarget[0], self.wtarget[1], 70 + self.cfg["speed"] * 2, dt) <= 2:
            self.wtarget = None
            self.wwait = env.now + random.uniform(1.5, 5.0)

    def pick(self):
        s, c, st = self.sprites, self.cfg, self.state
        mir = c["flip"] and ((self.hdir == "left") if c["faces_right"] else (self.hdir == "right"))
        if (self.react or st in ("held", "thrown")) and "react" in s:
            return "react", mir
        if st == "sleep" and "sleep" in s:
            return "sleep", mir
        if (self.now < self.fidget_until and "fidget" in s and not self.moving
                and st in ("idle", "perch")):
            return "fidget", mir
        if "idle" in s and not self.moving and st in ("idle", "wander", "perch", "peek"):
            return "idle", mir
        if self.moving:
            if abs(self.vy) > 1.3 * abs(self.vx):
                d = "down" if self.vy > 0 else "up"
                if d in s:
                    return d, False
            if self.hdir == "left":
                if "left" in s:
                    return "left", False
                if "right" in s:
                    return "right", True
            else:
                if "right" in s:
                    return "right", False
                if "left" in s:
                    return "left", True
        return "main", mir

    def _hide(self):
        self.win.show(False)
        for g in self.ghosts:
            g.show(False)
        if self.bwin:
            self.bwin.show(False)
        self.on_screen, self.shown_entry = False, None

    def _sync_ghosts(self):
        n = self.cfg["trail"] if isinstance(self.win, LayeredWindow) else 0
        while len(self.ghosts) > n:
            self.ghosts.pop().destroy()
        while len(self.ghosts) < n:
            try:
                self.ghosts.append(LayeredWindow())
            except Exception:
                self.cfg["trail"] = len(self.ghosts)
                break
        return n

    # ---- main per-frame update
    def update(self, env):
        c, dt, now = self.cfg, env.dt, env.now
        self.now = now
        if not c["visible"] or env.hidden:
            if self.on_screen:
                self._hide()
            self.grab = None
            return
        if env.paused and self.on_screen:      # frozen in place, still visible
            return

        leader = None
        if c["follow"] != CURSOR:
            leader = env.by_name.get(c["follow"])
            if leader is self:
                leader = None
        ci = env.cursor_idle if leader is None else leader.still_t

        # ---- grab & throw: hold Alt and drag the pet, let go to throw it
        if c["throw"]:
            if (self.grab is None and self.thrown is None and env.alt and env.click
                    and env.grab_owner is None and self.hit(env.px, env.py, 0)):
                self.grab = (self.x - env.px, self.y - env.py)
                env.grab_owner = self
                self.gh.clear()
                self.react = None
            if self.grab is not None:
                if env.down:
                    self.x, self.y = env.px + self.grab[0], env.py + self.grab[1]
                    self.gh.append((now, self.x, self.y))
                else:
                    self.grab = None
                    env.grab_owner = None
                    vx = vy = 0.0
                    pts = [q for q in self.gh if q[0] >= now - 0.12]
                    if len(pts) >= 2 and pts[-1][0] - pts[0][0] > 0.015:
                        span = pts[-1][0] - pts[0][0]
                        vx, vy = (pts[-1][1] - pts[0][1]) / span, (pts[-1][2] - pts[0][2]) / span
                    sp = math.hypot(vx, vy)
                    if sp > 3500:
                        vx, vy = vx * 3500 / sp, vy * 3500 / sp
                    self.thrown = [vx, vy]
                    if sp > 600:
                        self.say("Wheee!", 1.5)
                        play("whee")
        elif self.grab is not None or self.thrown is not None:
            self.grab = self.thrown = None
            if env.grab_owner is self:
                env.grab_owner = None

        # ---- needs & mood
        self.slow = 1.0
        if c["needs_on"]:
            self.energy = max(0.0, min(100.0, self.energy + (2.0 if self.state == "sleep" else -0.03) * dt))
            self.food = max(0.0, self.food - 0.07 * dt)
            self.joy = max(0.0, self.joy - 0.04 * dt)
            if self.food < 20 and now > self.hungry_say:
                self.hungry_say = now + 45
                self.say("Hungry!", 2.5)
            if now - self.nsync > 2:
                self.nsync = now
                c["n_food"], c["n_joy"], c["n_energy"] = int(self.food), int(self.joy), int(self.energy)
            if self.joy < 20:
                self.slow = 0.5                      # sulking

        # ---- state
        treat = None
        if c["treats"] and env.treats:
            treat = min(env.treats, key=lambda t: (t.x - self.x) ** 2 + (t.y - self.y) ** 2)
        flee_from = None
        if c["flee"] and self.ftarget is None and self.grab is None and self.thrown is None:
            for o in env.pets:                      # game of tag: run from pets chasing me
                if o is self or not o.cfg["visible"] or o.cfg["follow"] != c["name"]:
                    continue
                if math.hypot(o.x - self.x, o.y - self.y) < 90 + 0.5 * max(self.w, self.h, o.w, o.h):
                    flee_from = o
                    break
        if flee_from is not None:
            ax, ay = self.x - flee_from.x, self.y - flee_from.y
            d = math.hypot(ax, ay)
            if d < 1:
                ang = random.uniform(0, 2 * math.pi)
                ax, ay, d = math.cos(ang), math.sin(ang), 1.0
            tx, ty = self.x + ax / d * 380, self.y + ay / d * 380
            tx = max(env.ox + 40, min(env.ox + env.sw - 40, tx))
            ty = max(env.oy + 40, min(env.oy + env.sh - 40, ty))
            if math.hypot(tx - self.x, ty - self.y) < 120:          # cornered: dash elsewhere
                tx = random.randint(env.ox + 60, max(env.ox + 61, env.ox + env.sw - 60))
                ty = random.randint(env.oy + 60, max(env.oy + 61, env.oy + env.sh - 60))
            self.ftarget, self.fexpire = (tx, ty), now + 2.5
        perch = None
        if c["perch_on"] and env.winrect and env.winrect[1] - env.oy > self.h + 4:
            perch = env.winrect
        night = c["night_on"] and self.is_night(c)
        tired = c["needs_on"] and self.energy < 8 and ci >= 3
        sleep_limit = min(c["sleep_after"], 6) if night else c["sleep_after"]
        if self.grab is not None:
            st = "held"
        elif self.thrown is not None:
            st = "thrown"
        elif treat:
            st = "treat"
        elif self.ftarget is not None:
            st = "flee"
        elif tired or ((c["sleep_on"] or night) and ci >= sleep_limit):
            st = "sleep"
        elif perch and ci >= c["perch_after"]:
            st = "perch"
        elif c["peek_on"] and ci >= c["peek_after"]:
            st = "peek"
        elif c["wander_on"] and ci >= c["wander_after"]:
            st = "wander"
        elif c["idle_on"] and ci >= c["idle_after"]:
            st = "idle"
        else:
            st = "follow"
        if st != self.state:
            self.state, self.wtarget, self.pfx, self.pk = st, None, None, None

        # ---- little idle fidgets (own sprite if set, otherwise a tiny hop/shake)
        if st in ("idle", "perch") and c["fidget_on"] and not self.moving:
            if not self.next_fidget:
                self.next_fidget = now + random.uniform(6, 16)
            elif now >= self.next_fidget:
                self.next_fidget = now + random.uniform(10, 24)
                fs = self.sprites.get("fidget")
                if fs:
                    self.fidget_until = now + max(1.5, min(8.0, sum(fs.durs) / 1000.0 * 100.0 / c["anim"]))
                elif self.react is None:
                    self.start_react(now, random.choice(("hop", "shake")))
        elif st not in ("idle", "perch"):
            self.next_fidget = 0.0

        # ---- movement
        ox, oy = self.x, self.y
        if st == "held":
            pass                                   # position already follows the cursor
        elif st == "thrown":
            self._fly(env, dt)
        elif st == "treat":
            self._linear(treat.x, treat.y, 260 + c["speed"] * 4, dt)
            if math.hypot(treat.x - self.x, treat.y - self.y) < max(14, 0.3 * max(self.w, self.h)):
                if env.eat and treat in env.treats:
                    env.eat(treat)
                    self.on_fed()
                self.react = None
                self.start_react(now, "hop")
        elif st == "flee":
            left = self._linear(self.ftarget[0], self.ftarget[1], 320 + c["speed"] * 4, dt)
            if left <= 4 or now > self.fexpire:
                self.ftarget = None
        elif st == "peek":
            if self.pk is None:                    # pick the nearest screen edge and lean over it
                gaps = ((self.x - env.ox, "L"), (env.ox + env.sw - self.x, "R"), (self.y - env.oy, "T"))
                edge = min(gaps)[1]
                ty = max(env.oy + self.h, min(env.oy + env.sh - 2 * self.h, self.y))
                tx = max(env.ox + self.w, min(env.ox + env.sw - self.w, self.x))
                if edge == "L":
                    self.pk = (env.ox + 0.22 * self.w, ty, -90.0)
                elif edge == "R":
                    self.pk = (env.ox + env.sw - 0.22 * self.w, ty, 90.0)
                else:
                    self.pk = (tx, env.oy + 0.22 * self.h, 180.0)
            self._linear(self.pk[0], self.pk[1], 180 + c["speed"] * 2, dt)
        elif st == "perch":
            pl, pt, pr, _pb = perch
            if self.pfx is None:
                self.pfx = random.uniform(0.15, 0.85)
            self._linear(pl + self.pfx * (pr - pl), pt - self.h / 2.0 + 6, 220 + c["speed"] * 2, dt)
        elif st == "wander":
            self._wander(env, dt)
        elif st != "sleep":
            if leader is not None:
                self._smooth(leader.x + c["off_x"], leader.y + c["off_y"], dt)
            else:
                self._smooth(env.px + c["off_x"], env.py + c["off_y"], dt)
        k = min(1.0, dt * 14)
        self.vx += ((self.x - ox) / dt - self.vx) * k
        self.vy += ((self.y - oy) / dt - self.vy) * k
        spd = math.hypot(self.vx, self.vy)
        if self.moving and spd < 15:
            self.moving = False
        elif not self.moving and spd > 35:
            self.moving = True
        self.still_t = 0.0 if self.moving else self.still_t + dt
        if spd > 25 and abs(self.vx) > 15:
            self.hdir = "right" if self.vx > 0 else "left"

        # ---- tilt / waddle / hop
        target = 0.0
        if self.moving:
            if c["tilt"]:
                target = -max(-c["tilt"], min(c["tilt"], self.vx * 0.025))
            if c["wobble"]:
                target += 6 * math.sin(now * 12)
        self.ang += (target - self.ang) * min(1.0, dt * 10)
        if self.thrown is None:
            self.tumble -= self.tumble * min(1.0, dt * 8)
        want = self.pk[2] if (st == "peek" and self.pk) else 0.0
        self.pang += (want - self.pang) * min(1.0, dt * 6)
        hop = 0.0
        if c["bounce"] and self.moving:
            self.bt += dt * 11
            hop = -abs(math.sin(self.bt)) * min(14.0, 0.15 * self.h)
        elif not self.moving:
            self.bt = 0.0

        # ---- reactions
        if self.react is None and self.grab is None and self.thrown is None:
            if c["react_click"] and env.click and not env.alt and self.hit(env.px, env.py):
                self.start_react(now)
                self.on_petted()
            if c["react_fast"] and env.pspeed > 3000 and now > self.react_cool:
                self.react_cool = now + 4
                self.start_react(now)
            if c["react_hover"] and math.hypot(c["off_x"], c["off_y"]) > 0.3 * max(self.w, self.h):
                if self.hit(env.px, env.py, 0) and env.pspeed < 60:
                    self.hover_t += dt
                else:
                    self.hover_t = 0.0
                if self.hover_t > 0.6 and now > self.hover_cool:
                    self.hover_cool, self.hover_t = now + 3, 0.0
                    self.start_react(now)
                    self.on_petted()
        rdx = rdy = rang = 0.0
        if self.react:
            e, t0, dur = self.react
            p = (now - t0) / dur
            if p >= 1:
                self.react = None
            else:
                rdx, rdy, rang = effect_offsets(e, p, self.w, self.h)

        # ---- sprite + animation
        slot, mirror = self.pick()
        sp = self.sprites[slot]
        if slot != self.cur_slot:
            self.cur_slot, self.fidx, self.anim_t = slot, 0, 0.0
        frozen = st == "sleep" and slot == "main"
        if frozen:
            self.fidx = 0
        elif sp.n > 1:
            self.anim_t += dt * 1000.0 * c["anim"] / 100.0
            guard = 0
            while self.anim_t >= sp.durs[self.fidx] and guard < 50:
                self.anim_t -= sp.durs[self.fidx]
                self.fidx = (self.fidx + 1) % sp.n
                guard += 1
        self.fidx %= sp.n

        # ---- build image
        pxs = round(c["scale"] / 100.0 * self.norm(slot), 3)
        frame = get_frame(sp, self.fidx, pxs, mirror, c["pixel"])
        self.w, self.h = frame.size
        q = int(round((self.ang + rang + self.tumble + self.pang) / 3.0) * 3) % 360
        shadow = bool(c["shadow"]) and isinstance(self.win, LayeredWindow)
        zz = int(now * 1.3) % 3 if frozen else -1
        key = (sp.path, self.fidx, pxs, mirror, c["pixel"], q, shadow, zz)
        entry = ENTRIES.get(key)
        if entry is None:
            entry = build_entry(frame, q, shadow, zz)
            ENTRIES.put(key, entry, entry.size[0] * entry.size[1] * 8)
        self.last_entry = entry

        # ---- show
        cx, cy = self.x + rdx, self.y + rdy + hop
        left, top = int(round(cx - entry.size[0] / 2.0)), int(round(cy - entry.size[1] / 2.0))
        alpha = int(255 * c["opacity"] / 100.0)
        if entry is not self.shown_entry or alpha != self.shown_alpha:
            safe_draw(self, entry, left, top, alpha)
            self.shown_entry, self.shown_alpha = entry, alpha
            changed = True
        else:
            self.win.move(left, top)
            changed = False
        self.on_screen = True

        # ---- trail ghosts
        n = self._sync_ghosts()
        self.hist.append((cx, cy))
        for i, g in enumerate(self.ghosts):
            idx = -(i + 1) * 4
            pos = self.hist[idx] if len(self.hist) >= -idx else self.hist[0]
            if math.hypot(pos[0] - cx, pos[1] - cy) < 6:
                if g.shown:
                    g.show(False)
                continue
            gl, gt = int(pos[0] - entry.size[0] / 2.0), int(pos[1] - entry.size[1] / 2.0)
            ga = int(alpha * 0.5 * (1 - i / (n + 0.5)))
            try:
                if g.entry is not entry or g.alpha != ga or not g.shown:
                    g.draw(entry, gl, gt, ga)
                else:
                    g.move(gl, gt)
            except LayeredError:
                self.cfg["trail"] = 0
                break
        # ---- speech bubble
        if self.bubble and now < self.bubble[1] and isinstance(self.win, LayeredWindow):
            be = bubble_entry(self.bubble[0])
            bx = int(cx - be.size[0] / 2.0)
            by = int(cy - self.h / 2.0 - be.size[1] + 2)
            bx = max(env.ox, min(env.ox + env.sw - be.size[0], bx))
            by = max(env.oy, by)
            if self.bwin is None:
                try:
                    self.bwin = LayeredWindow()
                except Exception:
                    self.bwin = False
            if self.bwin:
                try:
                    if self.bwin.entry is not be or not self.bwin.shown:
                        self.bwin.draw(be, bx, by, 255)
                    else:
                        self.bwin.move(bx, by)
                except LayeredError:
                    self.bwin = False
        elif self.bwin and self.bwin.shown:
            self.bwin.show(False)
        if now - self.last_raise > 1.5:
            self.last_raise = now
            for g in self.ghosts:
                g.raise_top()
            self.win.raise_top()
            if self.bwin and self.bwin.shown:
                self.bwin.raise_top()

    def destroy(self):
        for g in self.ghosts:
            g.destroy()
        if self.bwin:
            self.bwin.destroy()
        self.win.destroy()


# ===================================================================== packs
def demo_apng_bytes():
    frames, durs = demo_frames()
    buf = io.BytesIO()
    frames[0].save(buf, "PNG", save_all=True, append_images=frames[1:], duration=durs, loop=0)
    return buf.getvalue()


def export_pack(cfg, out_path):
    meta, files = copy.deepcopy(cfg), {}
    with zipfile.ZipFile(out_path, "w", zipfile.ZIP_DEFLATED) as z:
        for slot, p in cfg["sprites"].items():
            if p == DEMO:
                name, data = "assets/%s.png" % slot, demo_apng_bytes()
            else:
                ext = os.path.splitext(p)[1].lower()
                name = "assets/%s%s" % (slot, ext if ext in ALLOWED_EXT else ".png")
                with open(p, "rb") as f:
                    data = f.read()
            z.writestr(name, data)
            files[slot] = name
        meta["sprites"] = files
        z.writestr("pet.json", json.dumps(meta, indent=2))


def import_pack(zpath):
    with open(zpath, "rb") as f:
        raw = f.read()
    h = hashlib.sha1(raw).hexdigest()[:10]
    dest = os.path.join(APP_DIR, "packs", h)
    os.makedirs(dest, exist_ok=True)
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        meta = json.loads(z.read("pet.json").decode("utf-8"))
        cfg = clean_cfg(meta)
        sprites = {}
        files = meta.get("sprites", {}) if isinstance(meta, dict) else {}
        for slot, name in files.items():
            if slot not in SLOT_KEYS or not isinstance(name, str):
                continue
            if not name.startswith("assets/") or ".." in name or "\\" in name or name.count("/") != 1:
                continue
            ext = os.path.splitext(name)[1].lower()
            if ext not in ALLOWED_EXT or z.getinfo(name).file_size > 40 * 1024 * 1024:
                continue
            out = os.path.join(dest, slot + ext)
            with open(out, "wb") as f:
                f.write(z.read(name))
            sprites[slot] = out
    cfg["sprites"] = sprites if sprites.get("main") else dict(sprites, main=DEMO)
    return cfg


# ================================================================== autostart
RUN_KEY = r"Software\Microsoft\Windows\CurrentVersion\Run"


def autostart_get():
    if not IS_WIN:
        return False
    try:
        import winreg
        with winreg.OpenKey(winreg.HKEY_CURRENT_USER, RUN_KEY) as k:
            winreg.QueryValueEx(k, "PetCursorStudio")
        return True
    except Exception:
        return False


def autostart_set(on):
    if not IS_WIN:
        return
    import winreg
    with winreg.OpenKey(winreg.HKEY_CURRENT_USER, RUN_KEY, 0, winreg.KEY_SET_VALUE) as k:
        if on:
            if getattr(sys, "frozen", False):
                cmd = '"%s" --minimized' % sys.executable
            else:
                exe = sys.executable
                pyw = os.path.join(os.path.dirname(exe), "pythonw.exe")
                cmd = '"%s" "%s" --minimized' % (pyw if os.path.exists(pyw) else exe,
                                                  os.path.abspath(__file__))
            winreg.SetValueEx(k, "PetCursorStudio", 0, winreg.REG_SZ, cmd)
        else:
            try:
                winreg.DeleteValue(k, "PetCursorStudio")
            except FileNotFoundError:
                pass


# ========================================================================= App
class App:
    def __init__(self, minimized=False):
        self.root = (TkinterDnD.Tk if HAVE_DND else tk.Tk)()
        self.root.title("Pet Cursor Studio")
        self.root.geometry("840x720")
        self.root.minsize(800, 700)
        self.pets, self.treats = [], []
        self.q = queue.Queue()
        self.hidden = self.paused = False
        self.treat_overlay, self.treat_job = None, None
        self.settings = {"hotkeys": True, "sound": True, "reminder_min": 0,
                         "reminder_text": "Time for a break!",
                         "update_repo": "", "update_check": True}
        self.trash, self.recent = [], []
        self.last_win, self.last_remind = 0.0, time.perf_counter()
        self.vars, self.slot_lbl = {}, {}
        self.loading_ui = False
        self.save_job = None
        self.tray = None
        self.hk = {}
        self.env = Env()
        self.last_ptr = self.pointer()
        self.last_move = time.perf_counter()
        self.last_btn, self.last = False, time.perf_counter()
        self.preview_img = None
        self.screen_size()
        self.build_ui()
        self.load_config()
        self.start_tray()
        self.root.protocol("WM_DELETE_WINDOW", self.on_close)
        if HAVE_DND:
            try:
                self.root.drop_target_register(DND_FILES)
                self.root.dnd_bind("<<Drop>>", self.on_drop)
            except Exception as e:
                log("dnd failed: %s" % e)
        if minimized:
            (self.root.withdraw if self.tray else self.root.iconify)()
        self.root.after(16, self.tick)
        self.root.after(150, self.update_preview)
        if self.settings["update_check"] and self.settings["update_repo"]:
            self.root.after(4000, self.check_updates)

    # ---- system helpers
    def pointer(self):
        if IS_WIN:
            pt = POINT()
            u32.GetCursorPos(ctypes.byref(pt))
            return pt.x, pt.y
        return self.root.winfo_pointerxy()

    def screen_size(self):
        if IS_WIN:                                   # the whole virtual desktop (all monitors)
            self.ox, self.oy = u32.GetSystemMetrics(76), u32.GetSystemMetrics(77)
            self.sw, self.sh = u32.GetSystemMetrics(78), u32.GetSystemMetrics(79)
            if self.sw < 100 or self.sh < 100:
                self.ox = self.oy = 0
                self.sw, self.sh = u32.GetSystemMetrics(0), u32.GetSystemMetrics(1)
        else:
            self.ox = self.oy = 0
            self.sw, self.sh = self.root.winfo_screenwidth(), self.root.winfo_screenheight()

    def new_window(self):
        global LAYERED_OK
        if LAYERED_OK:
            try:
                return LayeredWindow()
            except Exception as e:
                log("layered window unavailable: %s" % e)
                LAYERED_OK = False
        return TkWindow(self.root)

    # ---- UI
    def build_ui(self):
        r = self.root
        left = ttk.Frame(r, padding=8)
        left.pack(side="left", fill="y")
        ttk.Label(left, text="Your pets", font=("", 11, "bold")).pack(anchor="w")
        self.listbox = tk.Listbox(left, width=22, height=6, exportselection=False)
        self.listbox.pack(fill="y", expand=True, pady=4)
        self.listbox.bind("<<ListboxSelect>>", lambda e: self.on_select())
        for text, cmd in (("Add image / GIF…", self.add_pet), ("Pet gallery…", self.open_gallery),
                          ("Duplicate", self.duplicate), ("Remove", self.remove),
                          ("Undo remove", self.undo_remove),
                          ("Import pet pack…", self.do_import), ("Export pet pack…", self.do_export)):
            ttk.Button(left, text=text, command=cmd).pack(fill="x", pady=2)
        ttk.Separator(left).pack(fill="x", pady=6)
        self.hide_btn = ttk.Button(left, text="Hide all pets", command=self.toggle_hidden)
        self.hide_btn.pack(fill="x", pady=2)
        self.pause_btn = ttk.Button(left, text="Pause pets", command=self.toggle_paused)
        self.pause_btn.pack(fill="x", pady=2)
        ttk.Button(left, text="Drop a treat 🍪", command=lambda: self.drop_treat(False)).pack(fill="x", pady=2)
        self.treat_btn = ttk.Button(left, text="Treat mode 🍪 (click)", command=self.toggle_treat_mode)
        self.treat_btn.pack(fill="x", pady=2)
        ttk.Button(left, text="Quit", command=self.quit).pack(fill="x", pady=2)

        right = ttk.Frame(r, padding=8)
        right.pack(side="left", fill="both", expand=True)
        top = ttk.Frame(right)
        top.pack(fill="x")
        self.canvas = tk.Canvas(top, width=150, height=150, highlightthickness=1,
                                highlightbackground="#888")
        self.canvas.pack(side="left")
        info = ttk.Frame(top, padding=(10, 0))
        info.pack(side="left", fill="x", expand=True)
        ttk.Label(info, text="Name").pack(anchor="w")
        nv = tk.StringVar()
        self.vars["name"] = nv
        nv.trace_add("write", self.on_name)
        ttk.Entry(info, textvariable=nv).pack(fill="x")
        self.state_lbl = ttk.Label(info, text="", foreground="gray")
        self.state_lbl.pack(anchor="w", pady=(4, 2))
        bf = ttk.Frame(info)
        bf.pack(fill="x", pady=(0, 6))
        self.bars = {}
        for i, (k, lab) in enumerate((("food", "Food"), ("joy", "Joy"), ("energy", "Energy"))):
            ttk.Label(bf, text=lab, width=7, foreground="gray").grid(row=i, column=0, sticky="w")
            pb = ttk.Progressbar(bf, maximum=100, length=150)
            pb.grid(row=i, column=1, sticky="we", pady=1)
            self.bars[k] = pb
        bf.columnconfigure(1, weight=1)
        ttk.Label(info, text="Preset").pack(anchor="w")
        pf = ttk.Frame(info)
        pf.pack(fill="x")
        self.preset_cb = ttk.Combobox(pf, values=list(PRESETS), state="readonly", width=16)
        self.preset_cb.pack(side="left")
        self.preset_cb.set(list(PRESETS)[0])
        ttk.Button(pf, text="Apply", command=self.apply_preset).pack(side="left", padx=4)

        nb = ttk.Notebook(right)
        nb.pack(fill="both", expand=True, pady=(8, 0))
        tabs = {}
        for t in ("Look", "Sprites", "Movement", "Behaviour", "Life", "App"):
            f = ttk.Frame(nb, padding=8)
            nb.add(f, text=t)
            tabs[t] = f

        f = tabs["Look"]
        self.slider(f, "scale", "Size (%)", 5, 500)
        self.slider(f, "opacity", "Opacity (%)", 10, 100)
        self.slider(f, "tilt", "Lean into motion (°)", 0, 45)
        self.slider(f, "trail", "Trail length", 0, 10)
        for k, t in (("shadow", "Soft shadow under pet"), ("wobble", "Waddle while moving"),
                     ("pixel", "Pixel-art sharp scaling"),
                     ("flip", "Mirror image to face the direction it moves"),
                     ("faces_right", "Original image faces RIGHT (untick if it faces left)"),
                     ("visible", "Visible")):
            self.check(f, k, t)

        f = tabs["Sprites"]
        ttk.Label(f, foreground="gray", wraplength=480,
                  text="Only 'Main' is required. Everything else is optional — missing ones fall back "
                       "to Main (mirrored when needed). Any image or GIF works.").pack(anchor="w", pady=(0, 6))
        for slot, label in SLOTS:
            row = ttk.Frame(f)
            row.pack(fill="x", pady=1)
            ttk.Label(row, text=label, width=20).pack(side="left")
            lb = ttk.Label(row, text="—", foreground="gray", width=22)
            lb.pack(side="left")
            self.slot_lbl[slot] = lb
            ttk.Button(row, text="Browse…", command=lambda s=slot: self.pick_slot(s)).pack(side="left", padx=2)
            if slot != "main":
                ttk.Button(row, text="Clear", command=lambda s=slot: self.clear_slot(s)).pack(side="left")
        self.check(f, "match_sizes", "Match other sprites' size to Main automatically")
        ttk.Separator(f).pack(fill="x", pady=6)
        row = ttk.Frame(f)
        row.pack(fill="x", pady=2)
        ttk.Label(row, text="Sprite sheet → slot").pack(side="left")
        self.sheet_slot = tk.StringVar(value="main")
        ttk.Combobox(row, textvariable=self.sheet_slot, values=SLOT_KEYS, state="readonly",
                     width=8).pack(side="left", padx=4)
        ttk.Button(row, text="Load sprite sheet…", command=self.load_sheet).pack(side="left")
        row = ttk.Frame(f)
        row.pack(fill="x", pady=2)
        ttk.Label(row, text="Recent files").pack(side="left")
        self.recent_cb = ttk.Combobox(row, state="readonly", width=24)
        self.recent_cb.pack(side="left", padx=4)
        ttk.Button(row, text="Use for slot above", command=self.use_recent).pack(side="left")

        f = tabs["Movement"]
        row = ttk.Frame(f)
        row.pack(fill="x", pady=2)
        ttk.Label(row, text="Follows", width=18).pack(side="left")
        fv = tk.StringVar(value="Cursor")
        self.vars["follow"] = fv
        self.follow_cb = ttk.Combobox(row, textvariable=fv, state="readonly", width=22)
        self.follow_cb.pack(side="left")
        self.follow_cb.bind("<<ComboboxSelected>>", self.on_change)
        self.slider(f, "speed", "Follow speed", 1, 100)
        self.slider(f, "off_x", "Offset X", -400, 400)
        self.slider(f, "off_y", "Offset Y", -400, 400)
        self.slider(f, "anim", "GIF speed (%)", 10, 400)
        self.check(f, "bounce", "Hop while moving")
        self.check(f, "flee", "Runs away when another pet is chasing it (game of tag)")

        f = tabs["Behaviour"]
        for on, secs, label, lo, hi in (("idle_on", "idle_after", "Idle pose after (s)", 1, 60),
                                        ("sleep_on", "sleep_after", "Fall asleep after (s)", 5, 300),
                                        ("wander_on", "wander_after", "Wander off after (s)", 3, 120)):
            self.check(f, on, label.split(" after")[0] + " when the cursor stops")
            self.slider(f, secs, "   " + label, lo, hi)
        ttk.Separator(f).pack(fill="x", pady=6)
        ttk.Label(f, text="Reactions", font=("", 10, "bold")).pack(anchor="w")
        self.check(f, "react_click", "React when you click on it")
        self.check(f, "react_hover", "React when the cursor rests on it")
        self.check(f, "react_fast", "React (startled) when you whip the mouse around")
        row = ttk.Frame(f)
        row.pack(fill="x", pady=2)
        ttk.Label(row, text="Reaction effect", width=18).pack(side="left")
        ev = tk.StringVar()
        self.vars["react_effect"] = ev
        cb = ttk.Combobox(row, textvariable=ev, values=EFFECTS, state="readonly", width=10)
        cb.pack(side="left")
        cb.bind("<<ComboboxSelected>>", self.on_change)
        ttk.Separator(f).pack(fill="x", pady=6)
        self.check(f, "treats", "Runs to treats and eats them (Ctrl+Alt+Shift+T drops one)")

        f = tabs["Life"]
        self.check(f, "needs_on", "Needs & mood: gets hungry, bored and tired")
        ttk.Label(f, foreground="gray", wraplength=520, justify="left",
                  text="Treats feed it, clicking or resting the cursor on it cheers it up, sleeping "
                       "restores energy. When Joy is very low it sulks and moves slowly. "
                       "Meters show beside the preview.").pack(anchor="w", pady=(0, 4))
        ttk.Separator(f).pack(fill="x", pady=6)
        self.check(f, "fidget_on", "Little fidgets while idle (uses the 'Fidget' sprite if you set one)")
        self.check(f, "night_on", "Sleeps early at night")
        self.slider(f, "night_from", "   Night starts (hour, 0-23)", 0, 23)
        self.slider(f, "night_to", "   Night ends (hour, 0-23)", 0, 23)
        ttk.Separator(f).pack(fill="x", pady=6)
        self.check(f, "perch_on", "Sits on top of your active window when the cursor is still")
        self.slider(f, "perch_after", "   Climb up after (s)", 2, 120)
        ttk.Separator(f).pack(fill="x", pady=6)
        self.check(f, "peek_on", "Peeks in from the edge of the screen when the cursor is still")
        self.slider(f, "peek_after", "   Go peek after (s)", 3, 300)
        ttk.Separator(f).pack(fill="x", pady=6)
        row = ttk.Frame(f)
        row.pack(fill="x", pady=2)
        ttk.Label(row, text="Show/hide this pet with Ctrl+Alt+Shift +", wraplength=300).pack(side="left")
        hv = tk.StringVar()
        self.vars["hotkey"] = hv
        hcb = ttk.Combobox(row, textvariable=hv, values=HOTKEY_CHOICES, state="readonly", width=4)
        hcb.pack(side="left", padx=6)
        hcb.bind("<<ComboboxSelected>>", self.on_change)
        ttk.Label(row, text="(blank = none)", foreground="gray").pack(side="left")
        self.check(f, "throw", "Hold Alt and drag a pet to pick it up and throw it")
        self.check(f, "speech", "Speech bubbles")

        f = tabs["App"]
        self.hk_var = tk.BooleanVar(value=True)
        ttk.Checkbutton(f, text="Enable global hotkeys (Windows)", variable=self.hk_var,
                        command=self.on_app_setting).pack(anchor="w")
        self.snd_var = tk.BooleanVar(value=True)
        ttk.Checkbutton(f, text="Sound effects (Windows)", variable=self.snd_var,
                        command=self.on_app_setting).pack(anchor="w", pady=2)
        rf = ttk.Frame(f)
        rf.pack(fill="x", pady=2)
        ttk.Label(rf, text="Break reminder every").pack(side="left")
        self.rem_var = tk.IntVar(value=0)
        sb = tk.Spinbox(rf, from_=0, to=240, width=5, textvariable=self.rem_var, command=self.on_app_setting)
        sb.pack(side="left", padx=4)
        sb.bind("<KeyRelease>", lambda e: self.on_app_setting())
        ttk.Label(rf, text="min (0 = off) saying").pack(side="left")
        self.rem_text = tk.StringVar(value="Time for a break!")
        en = ttk.Entry(rf, textvariable=self.rem_text, width=22)
        en.pack(side="left", padx=4)
        en.bind("<KeyRelease>", lambda e: self.on_app_setting())
        uf = ttk.Frame(f)
        uf.pack(fill="x", pady=2)
        ttk.Label(uf, text="Updates: GitHub repo").pack(side="left")
        self.repo_var = tk.StringVar()
        ue = ttk.Entry(uf, textvariable=self.repo_var, width=26)
        ue.pack(side="left", padx=4)
        ue.bind("<KeyRelease>", lambda e: self.on_app_setting())
        ttk.Button(uf, text="Check now", command=lambda: self.check_updates(True)).pack(side="left")
        ttk.Label(uf, text="v" + APP_VERSION, foreground="gray").pack(side="left", padx=6)
        self.upd_var = tk.BooleanVar(value=True)
        ttk.Checkbutton(f, text="Check for updates when the app starts (owner/name, e.g. alex/pet-cursor)",
                        variable=self.upd_var, command=self.on_app_setting).pack(anchor="w")
        self.auto_var = tk.BooleanVar(value=autostart_get())
        c = ttk.Checkbutton(f, text="Start with Windows", variable=self.auto_var,
                            command=self.on_autostart)
        c.pack(anchor="w", pady=2)
        if not IS_WIN:
            c.state(["disabled"])
        ttk.Label(f, justify="left", foreground="gray", text=(
            "\nHotkeys (hold Ctrl+Alt+Shift):\n   H  hide / show all pets\n   T  drop a treat at the cursor\n"
            "   S  show / hide this window\n   P  pause / resume pets\n"
            "   F  treat mode: click anywhere to drop treats (right-click or Esc to stop)\n"
            "\nMouse: hold Alt and drag a pet to pick it up; let go to throw it.\n\nOptional extras:\n"
            "   System tray icon: %s\n   Drag & drop files onto this window: %s\n"
            "   (install with: pip install pystray tkinterdnd2)\n\nSettings & packs live in: %s"
            % ("ON" if HAVE_TRAY else "off (pip install pystray)",
               "ON" if HAVE_DND else "off (pip install tkinterdnd2)", APP_DIR))).pack(anchor="w")

        # checker background for the preview
        self.checker = Image.new("RGB", (150, 150), (70, 70, 70))
        d = ImageDraw.Draw(self.checker)
        for y in range(0, 150, 15):
            for x in range(0, 150, 15):
                if (x // 15 + y // 15) % 2:
                    d.rectangle([x, y, x + 14, y + 14], fill=(95, 95, 95))

    def slider(self, parent, key, label, lo, hi):
        f = ttk.Frame(parent)
        f.pack(fill="x")
        ttk.Label(f, text=label, width=22).pack(side="left")
        v = tk.IntVar()
        self.vars[key] = v
        tk.Scale(f, from_=lo, to=hi, orient="horizontal", variable=v, showvalue=True, length=260,
                 command=lambda _v: self.on_change()).pack(side="left", fill="x", expand=True)

    def check(self, parent, key, label):
        v = tk.BooleanVar()
        self.vars[key] = v
        ttk.Checkbutton(parent, text=label, variable=v, command=self.on_change).pack(anchor="w", pady=1)

    # ---- selection / editing
    def selected(self):
        s = self.listbox.curselection()
        return self.pets[s[0]] if s else None

    def refresh_list(self, select=0):
        self.listbox.delete(0, "end")
        for p in self.pets:
            self.listbox.insert("end", p.cfg["name"])
        if self.pets:
            self.listbox.selection_set(max(0, min(select, len(self.pets) - 1)))
        self.on_select()

    def on_select(self):
        pet = self.selected()
        self.loading_ui = True
        try:
            names = ["Cursor"] + [p.cfg["name"] for p in self.pets if p is not pet]
            self.follow_cb["values"] = names
            if pet is None:
                return
            c = pet.cfg
            for k, v in self.vars.items():
                if k == "follow":
                    v.set("Cursor" if c["follow"] == CURSOR else c["follow"])
                else:
                    v.set(c[k])
            for slot, lb in self.slot_lbl.items():
                p = c["sprites"].get(slot)
                lb.config(text="—" if not p else ("built-in demo cat" if p == DEMO
                                                   else os.path.basename(p))[:26])
        finally:
            self.loading_ui = False

    def on_change(self, *_):
        if self.loading_ui:
            return
        pet = self.selected()
        if pet is None:
            return
        c = pet.cfg
        for k, v in self.vars.items():
            if k in ("name", "follow"):
                continue
            try:
                val = v.get()
            except tk.TclError:
                continue
            dv = DEFAULTS[k]
            c[k] = bool(val) if isinstance(dv, bool) else (int(val) if isinstance(dv, int) else str(val))
        fv = self.vars["follow"].get()
        c["follow"] = CURSOR if fv == "Cursor" else fv
        pet.cfg_changed()
        self.save_soon()

    def on_name(self, *_):
        if self.loading_ui:
            return
        pet = self.selected()
        if pet is None:
            return
        new = self.vars["name"].get().strip()[:30] or "Pet"
        old = pet.cfg["name"]
        if new == old:
            return
        pet.cfg["name"] = new
        for p in self.pets:
            if p.cfg["follow"] == old:
                p.cfg["follow"] = new
        i = self.listbox.curselection()[0]
        self.listbox.delete(i)
        self.listbox.insert(i, new)
        self.listbox.selection_set(i)
        self.save_soon()

    def apply_preset(self):
        pet = self.selected()
        if pet is None:
            return
        pet.cfg.update(PRESETS[self.preset_cb.get()])
        pet.cfg = clean_cfg(pet.cfg)
        pet.cfg_changed()
        self.on_select()
        self.save_soon()

    def pick_slot(self, slot):
        pet = self.selected()
        if pet is None:
            return
        path = filedialog.askopenfilename(title="Choose an image or GIF", filetypes=[
            ("Images", "*.png *.gif *.webp *.jpg *.jpeg *.bmp *.apng"), ("All files", "*.*")])
        if not path:
            return
        try:
            load_sprite(path)
        except Exception as e:
            messagebox.showerror("Can't open that file", str(e))
            return
        pet.cfg["sprites"][slot] = path
        pet.load_slot(slot)
        pet.cfg_changed()
        self.note_recent(path)
        self.on_select()
        self.save_soon()

    def note_recent(self, path):
        if not path or path == DEMO:
            return
        if path in self.recent:
            self.recent.remove(path)
        self.recent.insert(0, path)
        del self.recent[8:]
        self.recent_cb["values"] = [os.path.basename(r) for r in self.recent]
        self.save_soon()

    def use_recent(self):
        pet, i = self.selected(), self.recent_cb.current()
        slot = self.sheet_slot.get() if self.sheet_slot.get() in SLOT_KEYS else "main"
        if pet is None or i < 0 or i >= len(self.recent) or not os.path.exists(self.recent[i]):
            return
        try:
            load_sprite(self.recent[i])
        except Exception as e:
            messagebox.showerror("Can't open that file", str(e))
            return
        pet.cfg["sprites"][slot] = self.recent[i]
        pet.load_slot(slot)
        pet.cfg_changed()
        self.on_select()
        self.save_soon()

    def clear_slot(self, slot):
        pet = self.selected()
        if pet:
            pet.cfg["sprites"].pop(slot, None)
            pet.load_slot(slot)
            pet.cfg_changed()
            self.on_select()
            self.save_soon()

    # ---- pet management
    def unique_name(self, base):
        names = {p.cfg["name"] for p in self.pets} | {"Cursor"}
        if base not in names:
            return base
        i = 2
        while "%s %d" % (base, i) in names:
            i += 1
        return "%s %d" % (base, i)

    def spawn(self, cfg, select=True):
        cfg = clean_cfg(cfg)
        cfg["name"] = self.unique_name(cfg["name"])
        pet = Pet(self, cfg)
        self.pets.append(pet)
        if pet.errors:
            messagebox.showwarning("Some images couldn't load", "\n".join(pet.errors))
        if select:
            self.refresh_list(len(self.pets) - 1)
        self.save_soon()
        return pet

    def add_files(self, paths):
        for p in paths:
            ext = os.path.splitext(p)[1].lower()
            if ext in (".pet", ".zip"):
                self.import_path(p)
                continue
            if ext not in ALLOWED_EXT:
                continue
            try:
                sp = load_sprite(p)
            except Exception as e:
                messagebox.showerror("Can't open that file", "%s\n\n%s" % (p, e))
                continue
            cfg = dict(DEFAULTS, sprites={"main": p},
                       name=os.path.splitext(os.path.basename(p))[0][:24])
            cfg["scale"] = max(5, min(400, int(100 * 96 / max(sp.w, sp.h))))
            self.note_recent(p)
            self.spawn(cfg)

    def add_pet(self):
        paths = filedialog.askopenfilenames(title="Choose images or GIFs", filetypes=[
            ("Images", "*.png *.gif *.webp *.jpg *.jpeg *.bmp *.apng"), ("All files", "*.*")])
        self.add_files(paths)

    def on_drop(self, event):
        self.add_files(self.root.tk.splitlist(event.data))

    def add_demo(self):
        self.spawn(dict(DEFAULTS, name="Demo cat", scale=60, sprites={"main": DEMO}))

    def duplicate(self):
        pet = self.selected()
        if pet:
            cfg = copy.deepcopy(pet.cfg)
            cfg["name"] += " copy"
            cfg["off_x"] = max(-400, min(400, cfg["off_x"] + 40))
            cfg["speed"] = max(1, cfg["speed"] - 8)
            self.spawn(cfg)

    def remove(self):
        s = self.listbox.curselection()
        if not s:
            return
        pet = self.pets.pop(s[0])
        self.trash.append(copy.deepcopy(pet.cfg))
        del self.trash[:-10]
        for p in self.pets:
            if p.cfg["follow"] == pet.cfg["name"]:
                p.cfg["follow"] = CURSOR
        pet.destroy()
        self.refresh_list(max(0, s[0] - 1))
        self.save_soon()

    def undo_remove(self):
        if self.trash:
            self.spawn(self.trash.pop())

    def load_sheet(self):
        pet = self.selected()
        if pet is None:
            return
        path = filedialog.askopenfilename(title="Choose a sprite sheet image", filetypes=[
            ("Images", "*.png *.gif *.webp *.jpg *.jpeg *.bmp"), ("All files", "*.*")])
        if not path:
            return
        cols = simpledialog.askinteger("Sprite sheet", "Columns (frames across):", parent=self.root,
                                       minvalue=1, maxvalue=64, initialvalue=4)
        rows = cols and simpledialog.askinteger("Sprite sheet", "Rows (frames down):", parent=self.root,
                                                minvalue=1, maxvalue=64, initialvalue=1)
        ms = rows and simpledialog.askinteger("Sprite sheet", "Time per frame (ms):", parent=self.root,
                                              minvalue=20, maxvalue=2000, initialvalue=100)
        if not ms:
            return
        slot = self.sheet_slot.get() if self.sheet_slot.get() in SLOT_KEYS else "main"
        try:
            out, n = slice_sheet(path, cols, rows, ms, tag=slot)
            load_sprite(out)
        except Exception as e:
            messagebox.showerror("Can't use that sheet", str(e))
            return
        pet.cfg["sprites"][slot] = out
        pet.load_slot(slot)
        pet.cfg_changed()
        self.on_select()
        self.save_soon()
        messagebox.showinfo("Sprite sheet loaded", "%d frames set as '%s'." % (n, slot))

    def open_gallery(self):
        os.makedirs(GALLERY_DIR, exist_ok=True)
        win = tk.Toplevel(self.root)
        win.title("Pet gallery")
        win.geometry("340x380")
        ttk.Label(win, foreground="gray", wraplength=310, justify="left", text=(
            "Pick a pet and press Add. Drop .pet files into the gallery folder "
            "to see them listed here.")).pack(anchor="w", padx=8, pady=(8, 0))
        lb = tk.Listbox(win, exportselection=False)
        lb.pack(fill="both", expand=True, padx=8, pady=8)
        items = []

        def refresh():
            lb.delete(0, "end")
            del items[:]
            items.append(("demo", None))
            lb.insert("end", "Starter: Demo cat")
            for k in STARTERS:
                items.append(("starter", k))
                lb.insert("end", "Starter: " + k)
            try:
                names = sorted(os.listdir(GALLERY_DIR))
            except OSError:
                names = []
            for fn in names:
                if os.path.splitext(fn)[1].lower() in (".pet", ".zip"):
                    items.append(("pack", os.path.join(GALLERY_DIR, fn)))
                    lb.insert("end", "Pack: " + os.path.splitext(fn)[0])

        def add(*_):
            sel = lb.curselection()
            if not sel:
                return
            kind, val = items[sel[0]]
            if kind == "demo":
                self.add_demo()
            elif kind == "starter":
                cfg = dict(DEFAULTS, sprites={"main": starter_path(val)}, name=val)
                cfg.update(STARTERS[val])
                self.spawn(cfg)
            else:
                self.import_path(val)

        lb.bind("<Double-Button-1>", add)
        bf = ttk.Frame(win)
        bf.pack(fill="x", padx=8, pady=(0, 8))
        ttk.Button(bf, text="Add selected", command=add).pack(side="left")
        ttk.Button(bf, text="Open folder", command=lambda: open_folder(GALLERY_DIR)).pack(side="left", padx=4)
        ttk.Button(bf, text="Refresh", command=refresh).pack(side="left")
        refresh()

    def do_export(self):
        pet = self.selected()
        if pet is None:
            return
        path = filedialog.asksaveasfilename(defaultextension=".pet", initialfile=pet.cfg["name"] + ".pet",
                                            filetypes=[("Pet pack", "*.pet")])
        if path:
            try:
                export_pack(pet.cfg, path)
                messagebox.showinfo("Exported", "Saved pet pack:\n%s" % path)
            except Exception as e:
                messagebox.showerror("Export failed", str(e))

    def do_import(self):
        path = filedialog.askopenfilename(filetypes=[("Pet pack", "*.pet *.zip")])
        if path:
            self.import_path(path)

    def import_path(self, path):
        try:
            self.spawn(import_pack(path))
        except Exception as e:
            messagebox.showerror("Import failed", "%s\n\n%s" % (path, e))

    # ---- treats / visibility
    def drop_treat(self, at_pointer):
        if at_pointer:
            x, y = self.pointer()
        else:
            x = self.ox + random.randint(int(self.sw * 0.1), int(self.sw * 0.9))
            y = self.oy + random.randint(int(self.sh * 0.15), int(self.sh * 0.85))
        self.drop_treat_at(x, y)

    def drop_treat_at(self, x, y):
        self.treats.append(Treat(self, x, y, time.perf_counter()))
        while len(self.treats) > 8:
            self.treats.pop(0).destroy()

    # ---- treat mode: a near-invisible full-screen layer that catches clicks
    def toggle_treat_mode(self):
        if self.treat_overlay is not None:
            self.end_treat_mode()
        else:
            self.start_treat_mode()

    def start_treat_mode(self):
        try:
            ov = tk.Toplevel(self.root)
            ov.overrideredirect(True)
            ov.geometry("%dx%d+%d+%d" % (self.sw, self.sh, self.ox, self.oy))
            ov.configure(bg="black", cursor="hand2")
            ov.attributes("-topmost", True)
            ov.attributes("-alpha", 0.02)          # invisible, but still receives clicks
            ov.bind("<Button-1>", self._treat_click)
            ov.bind("<Button-3>", lambda e: self.end_treat_mode())
            ov.bind("<Escape>", lambda e: self.end_treat_mode())
            ov.focus_force()
        except tk.TclError as e:
            log("treat mode failed: %s" % e)
            return
        self.treat_overlay = ov
        self.treat_btn.config(text="Stop treat mode (right-click)")
        self._treat_timeout()

    def _treat_timeout(self):                       # safety net so you never get stuck in it
        if self.treat_job:
            self.root.after_cancel(self.treat_job)
        self.treat_job = self.root.after(45000, self.end_treat_mode)

    def _treat_click(self, e):
        self.drop_treat_at(e.x_root, e.y_root)
        self._treat_timeout()

    def end_treat_mode(self):
        if self.treat_job:
            try:
                self.root.after_cancel(self.treat_job)
            except tk.TclError:
                pass
            self.treat_job = None
        if self.treat_overlay is not None:
            try:
                self.treat_overlay.destroy()
            except tk.TclError:
                pass
            self.treat_overlay = None
        try:
            self.treat_btn.config(text="Treat mode 🍪 (click)")
        except tk.TclError:
            pass

    def toggle_paused(self):
        self.paused = not self.paused
        self.pause_btn.config(text="Resume pets" if self.paused else "Pause pets")

    def remove_treat(self, t):
        if t in self.treats:
            self.treats.remove(t)
            t.destroy()

    def toggle_hidden(self):
        self.hidden = not self.hidden
        self.hide_btn.config(text="Show all pets" if self.hidden else "Hide all pets")

    def toggle_panel(self):
        if self.root.state() == "normal":
            self.on_close(force_hide=True)
        else:
            self.root.deiconify()
            self.root.lift()

    # ---- tray / lifecycle
    def start_tray(self):
        if not HAVE_TRAY:
            return
        try:
            img = demo_frames()[0][0].resize((64, 64), RESAMPLE)
            q = self.q
            menu = pystray.Menu(
                pystray.MenuItem("Show settings", lambda i, it: q.put("show"), default=True),
                pystray.MenuItem("Hide / show pets", lambda i, it: q.put("hide")),
                pystray.MenuItem("Pause / resume pets", lambda i, it: q.put("pause")),
                pystray.MenuItem("Drop a treat", lambda i, it: q.put("treat_rand")),
                pystray.MenuItem("Treat mode (click to drop)", lambda i, it: q.put("treatmode")),
                pystray.MenuItem("Quit", lambda i, it: q.put("quit")))
            self.tray = pystray.Icon("PetCursorStudio", img, "Pet Cursor Studio", menu)
            threading.Thread(target=self.tray.run, daemon=True).start()
        except Exception as e:
            log("tray failed: %s" % e)
            self.tray = None

    def on_close(self, force_hide=False):
        if self.tray or force_hide:
            self.root.withdraw()
        else:
            self.quit()

    def quit(self):
        try:
            self.save_config()
            if self.tray:
                self.tray.stop()
            for t in self.treats:
                t.destroy()
            for p in self.pets:
                p.destroy()
        finally:
            self.root.destroy()

    def on_app_setting(self, *_):
        try:
            rm = max(0, min(240, int(self.rem_var.get())))
        except (tk.TclError, ValueError):
            rm = self.settings["reminder_min"]
        if rm != self.settings["reminder_min"]:
            self.last_remind = time.perf_counter()
        self.settings.update(update_repo=self.repo_var.get().strip()[:80],
                             update_check=bool(self.upd_var.get()))
        self.settings.update(hotkeys=bool(self.hk_var.get()), sound=bool(self.snd_var.get()),
                             reminder_min=rm,
                             reminder_text=(self.rem_text.get().strip() or "Time for a break!")[:60])
        SOUND_ON[0] = self.settings["sound"]
        self.save_soon()

    def check_updates(self, manual=False):
        repo = self.settings["update_repo"].strip()
        if not repo:
            if manual:
                messagebox.showinfo("Check for updates",
                                    "Type your GitHub repo (owner/name) in the box first.")
            return

        def work():
            try:
                tag, url = fetch_latest(repo)
                self.q.put(("update", tag, url, manual, None))
            except Exception as e:
                self.q.put(("update", "", "", manual, str(e)))
        threading.Thread(target=work, daemon=True).start()

    def show_update_result(self, tag, url, manual, err):
        if err:
            if manual:
                messagebox.showwarning("Check for updates", "Couldn't check: %s" % err)
            return
        if parse_ver(tag) > parse_ver(APP_VERSION):
            if messagebox.askyesno("Update available",
                                   "A newer version (%s) is available. You have %s.\n\n"
                                   "Open the download page?" % (tag, APP_VERSION)):
                webbrowser.open(url)
        elif manual:
            messagebox.showinfo("Check for updates", "You're up to date (version %s)." % APP_VERSION)

    def on_autostart(self):
        try:
            autostart_set(bool(self.auto_var.get()))
        except Exception as e:
            messagebox.showerror("Couldn't change startup setting", str(e))
            self.auto_var.set(autostart_get())

    # ---- config
    def save_soon(self):
        if self.save_job:
            self.root.after_cancel(self.save_job)
        self.save_job = self.root.after(500, self.save_config)

    def save_config(self):
        self.save_job = None
        try:
            with open(CONFIG_PATH, "w", encoding="utf-8") as f:
                json.dump({"version": 2, "app": dict(self.settings, recent=self.recent),
                           "pets": [p.cfg for p in self.pets]}, f, indent=2)
        except OSError:
            pass

    def load_config(self):
        try:
            with open(CONFIG_PATH, "r", encoding="utf-8") as f:
                data = json.load(f)
        except (OSError, ValueError):
            data = {}
        pets = data if isinstance(data, list) else data.get("pets", []) if isinstance(data, dict) else []
        if isinstance(data, dict) and isinstance(data.get("app"), dict):
            ap = data["app"]
            self.settings["hotkeys"] = bool(ap.get("hotkeys", True))
            self.settings["sound"] = bool(ap.get("sound", True))
            try:
                self.settings["reminder_min"] = max(0, min(240, int(ap.get("reminder_min", 0))))
            except (TypeError, ValueError):
                pass
            if isinstance(ap.get("reminder_text"), str) and ap["reminder_text"].strip():
                self.settings["reminder_text"] = ap["reminder_text"].strip()[:60]
        if isinstance(data, dict) and isinstance(data.get("app"), dict):
            rc = data["app"].get("recent", [])
            self.recent = [r for r in rc if isinstance(r, str) and os.path.exists(r)][:8] if isinstance(rc, list) else []
            self.recent_cb["values"] = [os.path.basename(r) for r in self.recent]
        self.hk_var.set(self.settings["hotkeys"])
        self.snd_var.set(self.settings["sound"])
        self.rem_var.set(self.settings["reminder_min"])
        self.rem_text.set(self.settings["reminder_text"])
        if isinstance(data, dict) and isinstance(data.get("app"), dict):
            ur = data["app"].get("update_repo", "")
            self.settings["update_repo"] = ur.strip()[:80] if isinstance(ur, str) else ""
            self.settings["update_check"] = bool(data["app"].get("update_check", True))
        self.repo_var.set(self.settings["update_repo"])
        self.upd_var.set(self.settings["update_check"])
        SOUND_ON[0] = self.settings["sound"]
        for raw in pets:
            cfg = clean_cfg(raw)
            ok = all(p == DEMO or os.path.exists(p) for p in cfg["sprites"].values())
            if not ok:
                cfg["sprites"] = {k: p for k, p in cfg["sprites"].items() if p == DEMO or os.path.exists(p)}
            cfg["name"] = self.unique_name(cfg["name"])
            self.pets.append(Pet(self, cfg))
        if not self.pets:
            self.add_demo()
        else:
            self.refresh_list(0)

    # ---- main loop
    def foreground_rect(self):
        if not IS_WIN:
            return None
        try:
            hwnd = u32.GetForegroundWindow()
            if not hwnd or u32.IsZoomed(hwnd) or u32.IsIconic(hwnd):
                return None
            r = RECT()
            if not u32.GetWindowRect(hwnd, ctypes.byref(r)):
                return None
            w, h = r.right - r.left, r.bottom - r.top
            if w < 200 or h < 100 or (w >= self.sw and h >= self.sh):
                return None
            return (r.left, r.top, r.right, r.bottom)
        except Exception:
            return None

    def poll_input(self, now, dt):
        e = self.env
        px, py = self.pointer()
        dist = math.hypot(px - self.last_ptr[0], py - self.last_ptr[1])
        e.pspeed = e.pspeed * 0.7 + (dist / dt) * 0.3
        if dist > 3:
            self.last_move = now
            self.last_ptr = (px, py)
        e.px, e.py, e.cursor_idle = px, py, now - self.last_move
        btn = key_down(0x01)
        e.click, self.last_btn = btn and not self.last_btn, btn
        e.down, e.alt = btn, key_down(0x12)
        if e.grab_owner is not None and (e.grab_owner not in self.pets or not e.grab_owner.on_screen):
            e.grab_owner = None
        if now - self.last_win > 0.4:
            self.last_win = now
            e.winrect = self.foreground_rect() if any(p.cfg["perch_on"] for p in self.pets) else None
        if IS_WIN and self.settings["hotkeys"]:
            mods = key_down(0x11) and key_down(0x12) and key_down(0x10)
            for ch, act in (("H", "hide"), ("T", "treat"), ("S", "panel"),
                            ("P", "pause"), ("F", "treatmode")):
                down = mods and key_down(ord(ch))
                if down and not self.hk.get(ch):
                    self.q.put(act)
                self.hk[ch] = down
            for p in list(self.pets):
                ch = p.cfg["hotkey"]
                if not ch:
                    continue
                down = mods and key_down(ord(ch))
                if down and not self.hk.get("pet" + ch):
                    p.cfg["visible"] = not p.cfg["visible"]
                    self.save_soon()
                    if p is self.selected():
                        self.on_select()
                self.hk["pet" + ch] = down

    def process_queue(self):
        while True:
            try:
                cmd = self.q.get_nowait()
            except queue.Empty:
                return
            if isinstance(cmd, tuple) and cmd and cmd[0] == "update":
                self.show_update_result(*cmd[1:])
            elif cmd == "hide":
                self.toggle_hidden()
            elif cmd == "treat":
                self.drop_treat(True)
            elif cmd == "treat_rand":
                self.drop_treat(False)
            elif cmd == "panel":
                self.toggle_panel()
            elif cmd == "pause":
                self.toggle_paused()
            elif cmd == "treatmode":
                self.toggle_treat_mode()
            elif cmd == "show":
                self.root.deiconify()
                self.root.lift()
            elif cmd == "quit":
                self.quit()
                return

    def tick(self):
        t0 = time.perf_counter()
        dt = max(0.001, min(0.1, t0 - self.last))
        self.last = t0
        try:
            self.process_queue()
            e = self.env
            e.now, e.dt, e.hidden, e.sw, e.sh = t0, dt, self.hidden, self.sw, self.sh
            e.ox, e.oy = self.ox, self.oy
            e.eat, e.treats = self.remove_treat, self.treats
            e.by_name = {p.cfg["name"]: p for p in self.pets}
            e.pets, e.paused = self.pets, self.paused
            self.poll_input(t0, dt)
            for t in list(self.treats):
                if t0 - t.born > 90:
                    self.remove_treat(t)
            rm = self.settings["reminder_min"]
            if rm > 0 and t0 - self.last_remind >= rm * 60:
                self.last_remind = t0
                for p in self.pets:
                    if p.cfg["visible"] and not self.hidden:
                        p.say(self.settings["reminder_text"], 7)
                        play("squeak")
                        break
            for pet in list(self.pets):
                try:
                    pet.update(e)
                except Exception:
                    log("pet update error: " + traceback.format_exc())
        except tk.TclError:
            return                                   # window closed
        except Exception:
            log("tick error: " + traceback.format_exc())
        try:
            delay = max(1, 16 - int((time.perf_counter() - t0) * 1000))
            self.root.after(delay, self.tick)
        except tk.TclError:
            pass

    def update_preview(self):
        try:
            pet = self.selected()
            if pet and pet.last_entry is not None and self.root.state() == "normal" and ImageTk:
                im = pet.last_entry.img
                bb = im.getchannel("A").getbbox()
                if bb:
                    im = im.crop(bb)
                im = im.copy()
                im.thumbnail((140, 140), RESAMPLE)
                bg = self.checker.convert("RGBA")
                bg.alpha_composite(im, ((150 - im.width) // 2, (150 - im.height) // 2))
                self.preview_img = ImageTk.PhotoImage(bg.convert("RGB"))
                self.canvas.delete("all")
                self.canvas.create_image(75, 75, image=self.preview_img)
                mood = pet.mood()
                self.state_lbl.config(text="state: %s%s%s" % (
                    pet.state, " (reacting)" if pet.react else "", "   mood: " + mood if mood else ""))
                for k, v in (("food", pet.food), ("joy", pet.joy), ("energy", pet.energy)):
                    self.bars[k]["value"] = v if pet.cfg["needs_on"] else 0
            self.root.after(120, self.update_preview)
        except tk.TclError:
            pass
        except Exception:
            log("preview error: " + traceback.format_exc())
            self.root.after(500, self.update_preview)

    def run(self):
        self.root.mainloop()


if __name__ == "__main__":
    App(minimized="--minimized" in sys.argv).run()
