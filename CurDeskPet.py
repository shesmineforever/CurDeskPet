"""
Pet Cursor Studio v2
====================
Turn ANY image / GIF into a desktop pet that follows your cursor.

Run:        python pet_cursor.py
Needs:      Python 3.8+ and Pillow          (pip install pillow)
Optional:   pip install miniaudio           -> MP3 and OGG custom sounds
            pip install pystray             -> system tray icon
            pip install tkinterdnd2         -> drag & drop files onto the window
Make .exe:  pip install pyinstaller
            pyinstaller --onefile --noconsole --collect-all tkinterdnd2 pet_cursor.py

Global hotkeys (Windows):  Ctrl+Alt+Shift + H = hide/show pets
                           Ctrl+Alt+Shift + T = drop a treat at the cursor
                           Ctrl+Alt+Shift + S = show/hide this settings window
                           Ctrl+Alt+Shift + P = pause / resume all pets
                           Ctrl+Alt+Shift + F = treat mode (click anywhere to drop treats)

Enable / disable pets: every pet can be switched off (hidden and frozen) and back on without losing its
settings - double-click it in the list, use the buttons under the list, right-click it, tick it in the
tray menu, or give it its own hotkey (Life tab). "Enable all" / "Disable all" do the whole group at once.

Community packs: pack previews and descriptions in the Community window, update tracking for packs
you downloaded, a Share dialog that writes a share-ready pack, and a custom voice per pet (inside packs).

Desktop life: pets can walk along the taskbar and window edges, fall when the window under
them closes, and leave fading paw prints (Behaviour tab).

Growth & collecting: daily goals with streaks (Goals tab) unlock reward hats and accessories;
the Wardrobe tab dresses each pet in a hat, glasses, scarf, cape and collar; the Look tab can
recolour any sprite (hue / saturation / brightness / colour overlay).

Stay mode (Stay tab): a pet can stand still on your desktop like a little companion instead of chasing the
cursor. Press and drag it to move it (it stays where you drop it), click it to pet it, and it chats in speech
bubbles every so often. Every pet has its own Stay settings.
"""

import collections
import colorsys
import copy
import ctypes
import datetime
import hashlib
import io
import json
import math
import os
import queue
import random
import re
import shutil
import struct
import subprocess
import sys
import textwrap
import threading
import time
import traceback
import urllib.error
import urllib.request
import wave
import webbrowser
import zipfile

import tkinter as tk
from tkinter import colorchooser, filedialog, messagebox, simpledialog, ttk

from PIL import Image, ImageChops, ImageDraw, ImageFilter, ImageFont, ImageSequence, ImageStat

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
_MB = 1024 * 1024
# How big pictures / GIFs are loaded: (label, memory budget for one sprite's frames, most frames kept).
# Longer GIFs keep every 2nd / 3rd... frame (same speed, less memory); the picture size itself is unchanged.
SPRITE_QUALITY = {"best": ("Best quality (more memory)", 512 * _MB, 400),
                  "balanced": ("Balanced (recommended)", 120 * _MB, 200),
                  "fast": ("Fastest (big GIFs)", 48 * _MB, 80)}
SPRITE_Q = ["balanced"]
ALLOWED_EXT = {".png", ".gif", ".webp", ".jpg", ".jpeg", ".bmp", ".apng"}
CURSOR = "@cursor"
DEFAULT_UPDATE_REPO = "shesmineforever/CurDeskPet"
DEFAULT_PACK_REPO = "shesmineforever/Cloud-pet-packs"
APP_VERSION = "2.2.0"          # must be >= the tag of your newest GitHub release; bump it whenever you publish one
EFFECTS = ["hop", "spin", "shake", "flip", "jelly", "wiggle", "zoomies", "nod", "triple hop", "swing", "dizzy",
           "bow", "moonwalk", "shiver", "figure eight", "pendulum", "pop", "flip twice"]
EFFECT_CHOICES = EFFECTS + ["random"]
# particles a pet can throw when you pet it
PET_FX = {"hearts": "heart", "sparkles": "sparkle", "stars": "stars", "confetti": "confetti",
          "bubbles": "bubbles", "flowers": "flowers", "surprised": "bang", "confused": "what",
          "angry": "angry", "random": None, "none": None}

SLOTS = [("main", "Main / walk"), ("left", "Walk left"), ("right", "Walk right"),
         ("up", "Walk up"), ("down", "Walk down"), ("idle", "Idle (cursor still)"),
         ("sleep", "Sleeping"), ("fidget", "Fidget (idle extra)"), ("react", "Reaction")]
# more poses: each one is optional and falls back to the usual sprites when it isn't set
POSE_SLOTS = [("happy", "Happy (petted)"), ("eat", "Eating a treat"), ("hungry", "Hungry"), ("sad", "Sad"),
              ("sleepy", "Sleepy / low battery"), ("dizzy", "Dizzy"), ("held", "Picked up"),
              ("thrown", "Thrown / falling"), ("flee", "Running away (tag)"), ("pounce", "Pouncing"),
              ("play", "Playing (friend / toy)"), ("dance", "Dancing"), ("sit", "Sitting (trick)"),
              ("music", "Hearing music"), ("excited", "Excited (fast typing)"), ("hot", "Hot (CPU maxed)"),
              ("round", "Too round (rolling)"), ("alarm", "Alarm / reminder")]
SLOTS = SLOTS + POSE_SLOTS
SLOT_KEYS = [s for s, _ in SLOTS]

try:
    RESAMPLE = Image.Resampling.LANCZOS
    NEAREST = Image.Resampling.NEAREST
    BICUBIC = Image.Resampling.BICUBIC
    BILINEAR = Image.Resampling.BILINEAR
    FLIP_LR = Image.Transpose.FLIP_LEFT_RIGHT
except AttributeError:
    RESAMPLE, NEAREST, BICUBIC, FLIP_LR = (Image.LANCZOS, Image.NEAREST,
                                           Image.BICUBIC, Image.FLIP_LEFT_RIGHT)
    BILINEAR = Image.BILINEAR
FAST_ROTATE = [False]                  # set by the pet being drawn: big sprites tilt with the cheaper filter

# what a pet in Stay mode says now and then (one bubble each; {name} becomes the pet's name)
STAY_LINES = ["Hi there!", "What are we up to today?", "Just hanging out here.", "Don't forget to drink some water!",
              "Psst... pet me.", "*yawn*", "I like this spot.", "{name} is watching over your desktop.",
              "You're doing great!", "Is it snack time yet?", "Hmm... what's that over there?",
              "Maybe take a little stretch?"]

DEFAULTS = {
    "name": "Pet", "visible": True, "sprites": {},
    "app": {},                      # this pet's own app-wide settings (PC reactions, focus, reminders, alive); {} = uses yours
    "scale": 100, "opacity": 100, "pixel": False, "match_sizes": True,
    "tilt": 0, "wobble": False, "shadow": False, "trail": 0,
    "flip": True, "faces_right": True,
    "follow": CURSOR, "speed": 40, "off_x": 40, "off_y": 40, "anim": 100, "bounce": False, "walk": "normal",
    "idle_on": True, "idle_after": 4,
    "sleep_on": False, "sleep_after": 30,
    "wander_on": False, "wander_after": 10,
    "react_click": True, "react_hover": True, "react_fast": False, "react_effect": "hop", "pet_fx": "hearts",
    "treats": True, "flee": False,
    "needs_on": False, "n_food": 80, "n_joy": 80, "n_energy": 100,
    "fidget_on": True, "night_on": False, "night_from": 23, "night_to": 7,
    "perch_on": False, "perch_after": 8, "perch_pos": -1, "throw": True, "speech": True,
    "peek_on": False, "peek_after": 15, "hotkey": "", "says": {}, "perch_always": False,
    "mood_fx": True, "season_hat": True,
    "pounce_on": False, "pounce_after": 6,
    "flock_on": False, "night_hat": True,
    "hat": "auto", "hat_adj": {},
    "friends_on": True, "toys": True,
    "acc": {},
    "voice": {}, "voice_pitch": 100, "pack_src": "", "say_sound": {},
    "ledge_on": False, "ledge_after": 6, "ledge_win": True, "prints_on": False, "print_life": 8,
    "tint_hue": 0, "tint_sat": 100, "tint_bright": 100, "tint_color": "", "tint_amt": 0,
    # Stay mode: the pet stands still (at stay_x / stay_y), can be dragged, petted, and chats now and then
    "stay_on": False, "stay_set": False, "stay_x": 0, "stay_y": 0,
    "stay_drag": True, "stay_fling": False, "stay_solid": True, "stay_eat": True,
    "stay_chat": True, "stay_chat_min": 25, "stay_chat_max": 70, "stay_chat_snd": True,
    "stay_lines": list(STAY_LINES),
    # Reactions tab: which reactions move the pet ("_move") and which show icons / particles ("_fx")
    "rx_anim": True, "rx_music_move": True, "rx_music_fx": True, "rx_excited_move": True,
    "rx_pet_move": True, "rx_pet_fx": True, "rx_fast_move": True, "rx_fast_fx": True,
    "rx_trick_move": True, "rx_trick_fx": True, "rx_hot_fx": True, "rx_batt_fx": True, "rx_event_move": True,
    "rx_off": [],                                   # reaction moves (names from EFFECTS) the pet may not use
    "perf_lite": True,                              # big pets: coarser tilt, cheaper rotate / squash
}
RANGES = {"scale": (5, 500), "opacity": (10, 100), "tilt": (0, 45), "trail": (0, 10),
          "speed": (1, 100), "off_x": (-400, 400), "off_y": (-400, 400), "anim": (10, 400),
          "idle_after": (1, 60), "sleep_after": (5, 300), "wander_after": (3, 120),
          "n_food": (0, 100), "n_joy": (0, 100), "n_energy": (0, 100),
          "night_from": (0, 23), "night_to": (0, 23), "perch_after": (2, 120), "perch_pos": (-1, 1000), "peek_after": (3, 300),
          "pounce_after": (3, 120),
          "voice_pitch": (50, 200), "ledge_after": (1, 120), "print_life": (2, 40),
          "tint_hue": (-180, 180), "tint_sat": (0, 200), "tint_bright": (30, 170), "tint_amt": (0, 100),
          "stay_chat_min": (5, 300), "stay_chat_max": (10, 900)}
RESERVED_KEYS = set("HTSPFG1234")

# ---- wardrobe: slots, built-in items and the streak rewards that unlock some of them
ACC_SLOTS = ("glasses", "scarf", "cape", "collar")            # accessory slots (the hat is its own slot)
ALL_SLOTS = ("hat",) + ACC_SLOTS
SLOT_LABELS = {"hat": "Hat", "glasses": "Glasses", "scarf": "Scarf", "cape": "Cape", "collar": "Collar"}
# (name, kind, slot, streak days needed to unlock it - 0 = free from the start)
BUILTIN_ITEMS = [
    ("Santa hat", "santa", "hat", 0), ("Nightcap", "night", "hat", 0), ("Witch hat", "witch", "hat", 0),
    ("Round glasses", "round", "glasses", 0), ("Red collar", "collar_red", "collar", 0),
    ("Party hat", "party", "hat", 1), ("Sunglasses", "sun", "glasses", 2),
    ("Red scarf", "scarf_red", "scarf", 3), ("Bell collar", "collar_bell", "collar", 4),
    ("Crown", "crown", "hat", 5), ("Hero cape", "cape_hero", "cape", 7),
    ("Striped scarf", "scarf_stripe", "scarf", 9), ("Top hat", "tophat", "hat", 10),
    ("Gold collar", "collar_gold", "collar", 14), ("Royal cape", "cape_royal", "cape", 21),
    ("Star glasses", "star", "glasses", 30),
    ('Green scarf', 'scarf_green', 'scarf', 0),
    ('Blue collar', 'collar_blue', 'collar', 0),
    ('Purple party hat', 'party_purple', 'hat', 0),
    ('Blue cape', 'cape_blue', 'cape', 0),
    ('Teal party hat', 'party_teal', 'hat', 6),
    ('Ruby crown', 'crown_ruby', 'hat', 12),
    ('Purple scarf', 'scarf_purple', 'scarf', 16),
    ('Violet star glasses', 'star_blue', 'glasses', 18),
    ('Emerald cape', 'cape_emerald', 'cape', 25),
    ('Amethyst crown', 'crown_amethyst', 'hat', 40),
    ('Galaxy cape', 'cape_galaxy', 'cape', 50),
    ('Pink star glasses', 'star_pink', 'glasses', 60),
    ('Legend crown', 'crown_legend', 'hat', 100),
    ('Golden party hat', 'party_gold', 'hat', 0),
    ('Crimson nightcap', 'night_pink', 'hat', 0),
    ('Poison witch hat', 'witch_green', 'hat', 0),
    ('Green top hat', 'tophat_red', 'hat', 0),
    ('Candy scarf', 'scarf_candy', 'scarf', 0),
    ('Yellow bell collar', 'collar_bell_green', 'collar', 0),
    ('Sunset cape', 'cape_sunset', 'cape', 0),
    ('Emerald crown', 'crown_emerald', 'hat', 0),
]
RECOLOR = {'scarf_green': ('scarf_red', 90), 'collar_blue': ('collar_red', 155), 'party_purple': ('party', 215), 'cape_blue': ('cape_hero', 160), 'party_teal': ('party', 135), 'crown_ruby': ('crown', 215), 'scarf_purple': ('scarf_red', 185), 'star_blue': ('star', 150), 'cape_emerald': ('cape_royal', 125), 'crown_amethyst': ('crown', 170), 'cape_galaxy': ('cape_royal', 220), 'star_pink': ('star', 200), 'crown_legend': ('crown', 80), 'party_gold': ('party', 70), 'night_pink': ('night', 90), 'witch_green': ('witch', 130), 'tophat_red': ('tophat', 100), 'scarf_candy': ('scarf_stripe', 90), 'collar_bell_green': ('collar_bell', 140), 'cape_sunset': ('cape_hero', 20), 'crown_emerald': ('crown', 65)}   # kind: (base drawing, hue shift)
SHOP_ITEMS = [('Golden party hat', 'party_gold', 50), ('Crimson nightcap', 'night_pink', 70), ('Poison witch hat', 'witch_green', 90), ('Green top hat', 'tophat_red', 120), ('Candy scarf', 'scarf_candy', 80), ('Yellow bell collar', 'collar_bell_green', 100), ('Sunset cape', 'cape_sunset', 160), ('Emerald crown', 'crown_emerald', 250)]
KIND_PRICE = {k: c for _n, k, c in SHOP_ITEMS}
KIND_SLOT = {k: s for _n, k, s, _d in BUILTIN_ITEMS}
KIND_DAYS = {k: d for _n, k, _s, d in BUILTIN_ITEMS}
KIND_NAME = {k: n for n, k, _s, _d in BUILTIN_ITEMS}
REWARDS = sorted((d, k) for _n, k, _s, d in BUILTIN_ITEMS if d)      # [(streak days, kind), ...]
WARDROBE_VERSION = 3
HEX_RE = re.compile(r"^#[0-9a-fA-F]{6}$")

# ---- daily goals: (id, stat, text, target choices).  The "out" goal counts minutes, not seconds.
GOAL_POOL = [
    ("treats", "treats", "Feed {n} treats", (3, 3, 5)),
    ("petted", "petted", "Pet your pets {n} times", (8, 12, 20)),
    ("tricks", "tricks", "Do {n} tricks", (2, 3)),
    ("throws", "throws", "Throw a pet {n} times", (2, 3)),
    ("docks", "docks", "Dock a pet onto a window", (1,)),
    ("focus", "focus_sessions", "Finish a focus session", (1,)),
    ("out", "seconds", "Keep your pets out for {n} minutes", (20, 30, 45)),
    ("catch", "catches", "Catch a pet {n} times in the catch game", (2, 3)),
]
GOAL_BY_ID = {g[0]: g for g in GOAL_POOL}
N_GOALS = 4                      # most goals a day can have

# things a pet can say: (key, label, default text).  "a|b|c" = one picked at random.
EVENTS = [
    ("petted", "Gets petted / clicked", "<3|Hehe!|More!|Purr~"),
    ("fed", "Eats a treat", "Yum!"),
    ("hungry", "Gets hungry", "Hungry!"),
    ("treat", "Spots a treat", "Ooh!"),
    ("grabbed", "Picked up (drag)", "Hey!"),
    ("thrown", "Thrown fast", "Wheee!"),
    ("landed", "Lands after a throw", "Oof!"),
    ("fell", "Window vanishes under it", "Whoa!|Aaah!|Hey, I was standing there!"),
    ("docked", "Docked onto a window", "Nice view!"),
    ("perch", "Sits on your window", "Comfy~"),
    ("peek", "Peeks from the screen edge", "Peekaboo!"),
    ("flee", "Runs away (tag)", "Eep!"),
    ("sleep", "Falls asleep", "Zzz..."),
    ("wake", "Wakes up", "Morning!"),
    ("trick", "Does a trick", "Ta-da!"),
    ("pounce", "Pounces on the cursor", "Gotcha!"),
    ("play", "Starts playing with a friend", "Tag, you're it!|Play with me, {friend}!|Catch me!"),
    ("nap", "Naps next to a friend", "Nap time, {friend}...|Scoot over~"),
    ("toy", "Spots a toy", "A toy!|Mine!|Ooh, shiny!"),
    ("caught", "Caught (catch game)", "Got me!|Ow!|Nooo!"),
    ("dizzy", "Clicked too many times", "So dizzy...|Woah...|Everything is spinning!"),
    ("typing", "You type fast", "Go go go!|So fast!|Type type type!"),
    ("music", "Hears music", "I love this song!|Let's dance!"),
    ("cpu", "CPU is maxed out", "It's so hot...|Phew!|I'm melting!"),
    ("battery", "Battery is low", "So sleepy...|Plug me in?"),
    ("plugged", "You plug in the charger", "Hi! Ahh, power!|Yay, snacks for the laptop!"),
    ("stay_drop", "Put down (Stay mode)", "Here is good!|Nice spot!|Cozy."),
]
DEFAULT_SAYS = {k: v for k, _, v in EVENTS}
EV_COOL = {"petted": 2, "fed": 1, "hungry": 0, "treat": 15, "grabbed": 3, "thrown": 1, "landed": 3, "fell": 6,
           "docked": 5, "perch": 30, "peek": 30, "flee": 8, "sleep": 30, "wake": 30, "trick": 2, "pounce": 5,
           "typing": 25, "music": 90, "cpu": 60, "battery": 180, "plugged": 5,
           "play": 10, "nap": 20, "toy": 12, "stay_drop": 2}
PERSONALITIES = {
    "Cheerful (default)": (dict(speed=40, off_x=40, off_y=40), {}),
    "Clingy": (dict(speed=75, off_x=12, off_y=12, react_hover=True, wander_on=False),
               {"petted": "Don't stop!|More cuddles!|<3", "hungry": "Don't forget me!",
                "grabbed": "Don't leave me!", "wake": "You're back!", "treat": "For me?",
                "sleep": "Stay close...", "fed": "Thank you, {name} loves you!"}),
    "Shy": (dict(speed=20, off_x=95, off_y=95, peek_on=True, peek_after=10),
            {"petted": "...oh.|Eep!|H-hi.", "grabbed": "Put me down!", "peek": "(peeks...)",
             "treat": "Is that... for me?", "fed": "Thanks...", "wake": "Oh! Hi."}),
    "Lazy": (dict(speed=12, sleep_on=True, sleep_after=15, idle_after=2, off_x=60, off_y=60),
             {"petted": "mmm...", "hungry": "Snack. Now.", "sleep": "Finally... zzz",
              "wake": "Five more minutes...", "grabbed": "Why...", "landed": "...ow."}),
    "Hyper": (dict(speed=95, bounce=True, wobble=True, fidget_on=True, react_effect="spin"),
              {"petted": "Again! Again!", "fed": "MORE!", "thrown": "WHEEEE!", "landed": "AGAIN!!",
               "treat": "FOOD FOOD FOOD!", "wake": "I'M UP!", "trick": "Watch this!"}),
    "Grumpy": (dict(speed=30, off_x=70, off_y=70),
               {"petted": "Hmph.|Stop it.|...fine.", "grabbed": "Hey! Rude!", "fed": "Finally.",
                "hungry": "Food. Now.", "wake": "Ugh. Morning.", "thrown": "I'll remember this.",
                "landed": "Unbelievable."}),
}

STAT_NAMES = ["treats", "petted", "throws", "docks", "tricks", "focus_sessions", "distance", "seconds",
              "docked_s", "pounces", "catches", "keys"]
# (id, title, stat, goal, description)
ACHIEVEMENTS = [
    ("first_treat", "First treat", "treats", 1, "Feed a pet a treat"),
    ("snack_master", "Snack master", "treats", 50, "Feed 50 treats"),
    ("cuddle_bug", "Cuddle bug", "petted", 100, "Pet your pets 100 times"),
    ("pitcher", "Pro thrower", "throws", 10, "Throw a pet 10 times"),
    ("window_rider", "Window rider", "docks", 5, "Dock pets onto windows 5 times"),
    ("performer", "Performer", "tricks", 20, "Do 20 tricks"),
    ("focused", "Deep focus", "focus_sessions", 5, "Finish 5 focus sessions"),
    ("walker", "Long walker", "distance", 200000, "Pets walk 200,000 pixels"),
    ("loyal", "Loyal friend", "seconds", 36000, "Keep your pets out for 10 hours"),
    ("catcher", "Quick hands", "catches", 25, "Catch 25 pets in the catch game"),
]
GAME_SECS = 30
Pt = collections.namedtuple("Pt", "x y")
DEFAULT_FOCUS_MSGS = {"start": "Focus time! I'll be quiet.", "break": "Break time! Stretch!",
                      "back": "Back to work!"}
N_REMINDERS = 3
DEFAULT_REMINDERS = [{"min": 0, "text": "Time for a break!"}, {"min": 0, "text": "Drink some water!"},
                     {"min": 0, "text": "Stretch your legs!"}]
HOTKEY_CHOICES = [""] + [ch for ch in "ABCDEIJKLMNOQRUVWXYZ056789"]

PRESETS = {
    'Sleepy panda': dict(speed=12, tilt=3, react_effect='nod', pet_fx='bubbles', sleep_on=True, sleep_after=8),
    'Caffeinated squirrel': dict(speed=95, tilt=28, react_effect='zoomies', pet_fx='stars', wander_on=True, wander_after=3),
    'Royal pet': dict(speed=20, tilt=3, react_effect='bow', pet_fx='sparkles', shadow=True),
    'Space cadet': dict(speed=30, tilt=15, react_effect='figure eight', pet_fx='stars', trail=7, opacity=80),
    'Dancer': dict(speed=55, tilt=20, react_effect='moonwalk', pet_fx='confetti', wobble=True, bounce=True),
    'Tiny gremlin': dict(speed=80, tilt=25, react_effect='wiggle', pet_fx='angry', fidget_on=True),
    'Snowflake': dict(speed=18, tilt=8, react_effect='swing', pet_fx='sparkles', opacity=75, trail=3),
    'Frog': dict(speed=50, tilt=0, react_effect='triple hop', pet_fx='bubbles', bounce=True),
    'Penguin': dict(speed=22, tilt=18, react_effect='pendulum', pet_fx='hearts', wobble=True),
    'Hamster': dict(speed=65, tilt=10, react_effect='shiver', pet_fx='hearts', needs_on=True, fidget_on=True),
    'Cloud': dict(speed=8, tilt=0, react_effect='pop', pet_fx='bubbles', opacity=65, shadow=False),
    'Rocket': dict(speed=100, tilt=35, react_effect='flip twice', pet_fx='stars', trail=10),
    'Gentle giant': dict(speed=10, tilt=2, react_effect='nod', pet_fx='flowers', shadow=True),
    'Detective': dict(speed=32, tilt=5, react_effect='shake', pet_fx='confused', perch_on=True, perch_after=4),
    'Drama queen': dict(speed=48, tilt=22, react_effect='dizzy', pet_fx='surprised', react_hover=True),
    'Cuddle bug': dict(speed=60, tilt=8, react_effect='pop', pet_fx='hearts', off_x=30, off_y=30),
    'Night owl': dict(speed=25, tilt=6, react_effect='spin', pet_fx='stars', sleep_on=False, wander_on=True, wander_after=10),
    'Explorer': dict(speed=40, tilt=12, react_effect='hop', pet_fx='random', wander_on=True, wander_after=2, prints_on=True),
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
    "Window walker": dict(speed=35, ledge_on=True, ledge_after=4, ledge_win=True, prints_on=True, print_life=8,
                          sleep_on=True, sleep_after=60, fidget_on=True),
    "Window sitter": dict(speed=30, perch_on=True, perch_after=5, sleep_on=True, sleep_after=40,
                          shadow=True, fidget_on=True),
    "Shy shadow": dict(speed=30, off_x=0, off_y=70, opacity=70, shadow=True, react_hover=False),
    "Party animal": dict(speed=75, bounce=True, wobble=True, tilt=18, react_effect="random", pet_fx="confetti",
                         fidget_on=True),
    "Jelly blob": dict(speed=30, bounce=True, react_effect="jelly", pet_fx="bubbles", shadow=True),
    "Ninja": dict(speed=98, tilt=30, trail=5, opacity=85, react_effect="flip", pet_fx="stars",
                  off_x=90, off_y=90),
    "Fairy": dict(speed=50, opacity=88, trail=4, wobble=True, tilt=12, react_effect="swing", pet_fx="sparkles"),
    "Flower child": dict(speed=22, wobble=True, tilt=8, react_effect="nod", pet_fx="flowers", shadow=True,
                         wander_on=True, wander_after=6),
    "Grumpy old man": dict(speed=9, off_x=110, off_y=80, react_effect="shake", pet_fx="angry",
                           sleep_on=True, sleep_after=20, react_hover=False, shadow=True),
    "Scaredy cat": dict(speed=88, off_x=130, off_y=130, react_fast=True, react_effect="wiggle",
                        pet_fx="surprised", peek_on=True, peek_after=8),
    "Zoomie dog": dict(speed=92, bounce=True, tilt=28, react_effect="zoomies", pet_fx="hearts",
                       wander_on=True, wander_after=3, pounce_on=True, pounce_after=5),
    "Derpy": dict(speed=26, wobble=True, tilt=35, react_effect="dizzy", pet_fx="confused",
                  wander_on=True, wander_after=5),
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


WALKS = ["normal", "skip", "bunny", "float", "gallop", "sneak", "slither", "march", "roll", "tipsy"]


def walk_offsets(style, t, h):
    """(dy, angle) for a walking style; t grows while the pet moves."""
    s, u = math.sin(t), min(14.0, 0.15 * h)
    if style == "skip":                              # small hop, then a big one
        return -abs(s) * u * (1.8 if s > 0 else 0.7), s * 6
    if style == "bunny":                             # long hops with a pause between
        return -max(0.0, math.sin(t * 0.7)) * u * 2.2, -math.cos(t * 0.7) * 10 if math.sin(t * 0.7) > 0 else 0.0
    if style == "float":
        return math.sin(t * 0.35) * u - u, math.sin(t * 0.2) * 5
    if style == "gallop":
        return -abs(s) * u, math.cos(t) * 14
    if style == "sneak":                             # ducked, slow creeping
        return u * 0.6 + math.sin(t * 0.3) * u * 0.3, math.sin(t * 0.3) * 4
    if style == "slither":
        return 0.0, math.sin(t * 0.6) * 18
    if style == "march":                             # stiff steps
        return (-u * 0.7, 9) if s > 0 else (0.0, -9)
    if style == "roll":
        return 0.0, -(t * 30) % 360
    if style == "tipsy":
        return math.sin(t * 0.9) * u * 0.5, math.sin(t * 0.37) * 20 + math.sin(t * 0.83) * 8
    return 0.0, 0.0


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
        elif k == "says":
            if isinstance(v, dict):
                cfg[k] = {e: t[:120] for e, t in v.items() if e in DEFAULT_SAYS and isinstance(t, str)}
        elif k == "voice":
            if isinstance(v, dict):
                cfg[k] = {kd: pth[:260] for kd, pth in v.items() if kd in VOICE_KINDS and isinstance(pth, str)}
        elif k == "say_sound":
            if isinstance(v, dict):
                cfg[k] = {kd: pth[:260] for kd, pth in v.items() if kd in DEFAULT_SAYS and isinstance(pth, str)}
        elif k == "rx_off":
            if isinstance(v, list):
                cfg[k] = list(dict.fromkeys(t for t in v if t in EFFECTS))
        elif k == "stay_lines":
            if isinstance(v, list):
                cfg[k] = [t.strip()[:120] for t in v[:40] if isinstance(t, str) and t.strip()]
        elif k == "pack_src":
            if isinstance(v, str):
                cfg[k] = v[:60]
        elif k == "app":
            if isinstance(v, dict) and len(json.dumps(v)) < 64 * 1024:
                cfg[k] = copy.deepcopy(v)
        elif k == "acc":
            if isinstance(v, dict):
                cfg[k] = {sl: n[:30] for sl, n in v.items() if sl in ACC_SLOTS and isinstance(n, str)}
        elif k == "hat_adj":
            if isinstance(v, dict):
                for hn, a in list(v.items())[:60]:
                    try:
                        x, y, sc, rot = (float(t) for t in a)
                    except (TypeError, ValueError):
                        continue
                    if isinstance(hn, str):
                        cfg[k][hn[:40]] = [max(-150.0, min(150.0, x)), max(-150.0, min(150.0, y)),
                                           max(10.0, min(300.0, sc)), max(-180.0, min(180.0, rot))]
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
    if cfg["stay_chat_max"] < cfg["stay_chat_min"]:
        cfg["stay_chat_max"] = cfg["stay_chat_min"]
    if cfg["react_effect"] not in EFFECT_CHOICES:
        cfg["react_effect"] = "hop"
    if cfg["pet_fx"] not in PET_FX:
        cfg["pet_fx"] = "hearts"
    if cfg["hotkey"] not in HOTKEY_CHOICES:
        cfg["hotkey"] = ""
    if not HEX_RE.match(cfg["tint_color"]):
        cfg["tint_color"] = ""
    if not cfg["sprites"].get("main"):
        cfg["sprites"]["main"] = DEMO
    return cfg


# =========================================================== daily goals + wardrobe helpers
def lock_text(kind):
    return "%d coins in the shop" % KIND_PRICE[kind] if kind in KIND_PRICE else "%d-day streak" % KIND_DAYS[kind]


def default_daily():
    return {"date": "", "goals": [], "done": False, "streak": 0, "best": 0, "last_done": "",
            "total": 0, "rewards": [], "swaps": 0, "new": []}


def goal_count(today, streak):
    """4 on a milestone day (the 10th, 20th... of a streak), else 3, or 2 on about one day in four."""
    if (streak + 1) % 10 == 0:
        return 4
    return 2 if random.Random(today + "easy").random() < 0.25 else 3


def make_goals(today, stats, n=3):
    """Today's goals: always a treat goal plus n - 1 others, the same for the whole day."""
    rng = random.Random(today)
    others = [g for g in GOAL_POOL if g[0] != "treats"]
    picks = [GOAL_BY_ID["treats"]] + rng.sample(others, n - 1)
    return [{"id": gid, "target": rng.choice(targets), "base": float(stats.get(stat, 0.0))}
            for gid, stat, _text, targets in picks]


def clean_daily(raw):
    """Read the saved daily-goal state, tolerating anything."""
    d = default_daily()
    if not isinstance(raw, dict):
        return d
    for k in ("date", "last_done"):
        v = raw.get(k)
        if isinstance(v, str) and re.match(r"^\d{4}-\d{2}-\d{2}$", v):
            d[k] = v
    for k in ("streak", "best", "total", "swaps"):
        try:
            d[k] = max(0, min(100000, int(raw.get(k, 0))))
        except (TypeError, ValueError):
            pass
    d["done"] = bool(raw.get("done", False))
    goals = raw.get("goals")
    for g in (goals[:N_GOALS] if isinstance(goals, list) else []):
        if isinstance(g, dict) and g.get("id") in GOAL_BY_ID:
            try:
                d["goals"].append({"id": g["id"], "target": max(1, min(1000, int(g.get("target", 1)))),
                                   "base": max(0.0, float(g.get("base", 0)))})
            except (TypeError, ValueError):
                pass
    rw = raw.get("rewards")
    if isinstance(rw, list):
        d["rewards"] = [k for k in rw if isinstance(k, str) and KIND_DAYS.get(k)]
    nw = raw.get("new")
    if isinstance(nw, list):
        d["new"] = [n[:40] for n in nw[:6] if isinstance(n, str)]
    return d


def clean_wardrobe(hl, version):
    """Read the saved item library. Libraries saved by older versions get the new built-in items added once."""
    lib, seen = [], {"auto", "none"}
    for h in (hl[:80] if isinstance(hl, list) else []):
        if not isinstance(h, dict) or not isinstance(h.get("name"), str):
            continue
        kind, nm, pth = h.get("kind"), h["name"].strip()[:30], h.get("path", "")
        if not nm or nm.lower() in seen or (kind not in KIND_SLOT and kind != "file"):
            continue
        if kind == "file" and not (isinstance(pth, str) and os.path.exists(pth)):
            continue
        seen.add(nm.lower())
        slot = KIND_SLOT.get(kind) or (h.get("slot") if h.get("slot") in ALL_SLOTS else "hat")
        lib.append({"name": nm, "kind": kind, "slot": slot, "path": pth if kind == "file" else ""})
    if version < WARDROBE_VERSION:
        have = {h["kind"] for h in lib}
        for nm, kind, slot, _d in BUILTIN_ITEMS:
            if kind not in have and nm.lower() not in seen:
                seen.add(nm.lower())
                lib.append({"name": nm, "kind": kind, "slot": slot, "path": ""})
    return lib


# =========================================================== Win32 layered layer
class LayeredError(Exception):
    pass


class POINT(ctypes.Structure):
    _fields_ = [("x", ctypes.c_int32), ("y", ctypes.c_int32)]


class RECT(ctypes.Structure):
    _fields_ = [("left", ctypes.c_long), ("top", ctypes.c_long),
                ("right", ctypes.c_long), ("bottom", ctypes.c_long)]


class MONITORINFO(ctypes.Structure):
    _fields_ = [("cbSize", ctypes.c_uint32), ("rcMonitor", RECT), ("rcWork", RECT),
                ("dwFlags", ctypes.c_uint32)]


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
    u32.WindowFromPoint.argtypes = [POINT]
    u32.WindowFromPoint.restype = _VP
    u32.GetAncestor.argtypes = [_VP, _U]
    u32.GetAncestor.restype = _VP
    u32.IsWindow.argtypes = [_VP]
    u32.IsWindow.restype = _I
    u32.IsWindowVisible.argtypes = [_VP]
    u32.IsWindowVisible.restype = _I
    u32.GetWindowLongW.argtypes = [_VP, _I]
    u32.GetWindowLongW.restype = ctypes.c_long
    u32.SetWindowLongW.argtypes = [_VP, _I, ctypes.c_long]
    u32.SetWindowLongW.restype = ctypes.c_long
    u32.GetClassNameW.argtypes = [_VP, ctypes.c_wchar_p, _I]
    u32.GetClassNameW.restype = _I
    u32.MonitorFromPoint.argtypes = [POINT, _D]
    u32.MonitorFromPoint.restype = _VP
    u32.GetMonitorInfoW.argtypes = [_VP, ctypes.POINTER(MONITORINFO)]
    u32.GetMonitorInfoW.restype = _I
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


GWL_STYLE, GWL_EXSTYLE, SS_NOTIFY, SWP_FRAMECHANGED = -16, -20, 0x100, 0x20


def set_solid(hwnd, on):
    """Windows: a pet window normally lets every click fall through to the window underneath. With `on`, the
    pet's visible pixels catch the click instead (fully transparent pixels still let it through), so dragging or
    petting a pet in Stay mode doesn't also click whatever is behind it. Returns False if it didn't work."""
    if not IS_WIN:
        return False
    try:
        # the window class is "Static": it only reports a hit (instead of "transparent") with SS_NOTIFY set
        for gwl, flag, want in ((GWL_EXSTYLE, WS_EX_TRANSPARENT, not on), (GWL_STYLE, SS_NOTIFY, on)):
            cur = u32.GetWindowLongW(hwnd, gwl) & 0xFFFFFFFF
            new = (cur | flag) if want else (cur & ~flag & 0xFFFFFFFF)
            u32.SetWindowLongW(hwnd, gwl, ctypes.c_long(new).value if new < 0x80000000 else new - 0x100000000)
        u32.SetWindowPos(hwnd, None, 0, 0, 0, 0,
                         SWP_NOMOVE | SWP_NOSIZE | SWP_NOZORDER | SWP_NOACTIVATE | SWP_FRAMECHANGED)
        return True
    except Exception as e:
        log("stay: could not change click-through: %s" % e)
        return False


class Entry:
    """One ready-to-show image (RGBA canvas). Converts lazily to what the window needs."""
    __slots__ = ("img", "size", "_bgra", "photo")

    def __init__(self, img):
        self.img, self.size, self._bgra, self.photo = img, img.size, None, None

    def bgra(self):
        if self._bgra is None:
            try:                                               # premultiplied alpha, straight to BGRA order
                self._bgra = self.img.convert("RGBa").tobytes("raw", "BGRa")
            except Exception:
                r, g, b, a = self.img.convert("RGBa").split()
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


    def clear(self):
        self.d.clear()
        self.bytes = 0


FRAMES = LRU(120 * 1024 * 1024)
ENTRIES = LRU(160 * 1024 * 1024)
SPRITES = {}


def set_sprite_quality(key):
    """Switch how big pictures / GIFs are loaded; everything loaded so far is dropped so it reloads that way."""
    if key in SPRITE_QUALITY and key != SPRITE_Q[0]:
        SPRITE_Q[0] = key
        SPRITES.clear()
        FRAMES.clear()
        ENTRIES.clear()


def plan_sprite(n, w, h, key=None):
    """For a picture of n frames of w x h: (largest edge to keep, keep every step-th frame)."""
    _, budget, cap = SPRITE_QUALITY[key or SPRITE_Q[0]]
    n = max(1, min(n, MAX_FRAMES))
    scale = min(1.0, MAX_SRC / float(max(w, h)))
    keep = max(1, min(n, cap, int(budget // max(1, int(w * scale) * int(h * scale) * 4))))
    if keep < min(n, 48):                    # huge frames: shrink them rather than dropping most of the animation
        keep = min(n, 48)
        fit = math.sqrt(budget / (keep * 4.0 * w * h))
        scale = min(scale, max(fit, 96.0 / max(w, h)))
    return max(1, int(max(w, h) * scale)), max(1, int(math.ceil(n / float(keep))))


def make_app_icon(size=256):
    """A cat face with a little cursor arrow, on a rounded purple tile (drawn at 4x, then shrunk)."""
    S = 1024
    im = Image.new("RGBA", (S, S), (0, 0, 0, 0))
    # tile with vertical gradient
    grad = Image.new("RGBA", (S, S))
    gd = ImageDraw.Draw(grad)
    for y in range(S):
        t = y / S
        gd.line([(0, y), (S, y)], fill=(int(120 - 40 * t), int(90 - 40 * t), int(235 - 20 * t), 255))
    mask = Image.new("L", (S, S), 0)
    ImageDraw.Draw(mask).rounded_rectangle((24, 24, S - 24, S - 24), radius=230, fill=255)
    im.paste(grad, (0, 0), mask)
    d = ImageDraw.Draw(im)
    fur, dark, pink = (255, 190, 110, 255), (60, 40, 50, 255), (255, 140, 160, 255)
    # ears
    for pts, inner in (([(250, 470), (270, 180), (500, 330)], [(310, 400), (320, 260), (430, 340)]),
                       ([(774, 470), (754, 180), (524, 330)], [(714, 400), (704, 260), (594, 340)])):
        d.polygon(pts, fill=fur, outline=dark)
        d.polygon(inner, fill=pink)
    # head
    d.ellipse((190, 290, 834, 810), fill=fur, outline=dark, width=14)
    # cheeks / stripes
    for x0 in (470, 512, 554):
        d.line([(x0, 310), (x0, 380)], fill=(230, 140, 60, 255), width=22)
    # eyes
    for cx in (390, 634):
        d.ellipse((cx - 52, 520 - 62, cx + 52, 520 + 62), fill=dark)
        d.ellipse((cx - 22, 520 - 40, cx + 6, 520 - 12), fill="white")
    # nose + mouth
    d.polygon([(480, 610), (544, 610), (512, 652)], fill=pink, outline=dark)
    d.line([(512, 652), (512, 690)], fill=dark, width=12)
    d.arc((440, 670, 512, 730), 0, 180, fill=dark, width=12)
    d.arc((512, 670, 584, 730), 0, 180, fill=dark, width=12)
    # whiskers
    for dy, dx in ((-14, 0), (24, 18)):
        d.line([(210, 640 + dy), (330, 650 + dy + dx)], fill=dark, width=9)
        d.line([(814, 640 + dy), (694, 650 + dy + dx)], fill=dark, width=9)
    # cursor arrow, bottom right, with a soft shadow
    arrow = [(640, 640), (640, 960), (722, 884), (780, 1000), (840, 972), (784, 858), (892, 850)]
    sh = Image.new("RGBA", (S, S), (0, 0, 0, 0))
    ImageDraw.Draw(sh).polygon([(x + 12, y + 14) for x, y in arrow], fill=(0, 0, 0, 120))
    im.alpha_composite(sh.filter(ImageFilter.GaussianBlur(10)))
    d = ImageDraw.Draw(im)
    d.polygon(arrow, fill="white", outline=dark)
    d.line(arrow + [arrow[0]], fill=dark, width=14, joint="curve")
    return im.resize((size, size), Image.LANCZOS)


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
            n = getattr(im, "n_frames", 1) or 1
            edge, step = plan_sprite(n, im.size[0], im.size[1])
            for i, fr in enumerate(ImageSequence.Iterator(im)):
                if i >= MAX_FRAMES:
                    break
                d = max(20, int(fr.info.get("duration", 100) or 100))
                if i % step:                      # a skipped frame: its time goes to the one before it
                    durs[-1] += d
                    continue
                durs.append(d)
                f = fr.convert("RGBA")
                if max(f.size) > edge:
                    f.thumbnail((edge, edge), RESAMPLE if n == 1 else BICUBIC)
                frames.append(f.copy())
        if not frames:
            raise ValueError("no frames in image")
    SPRITES[path] = Sprite(path, frames, durs)
    return SPRITES[path]


START_PX = 64                           # a newly imported picture starts this many pixels tall / wide


def fit_scale(sp, px=START_PX):
    """The Size (%) that shows a picture at about `px` pixels on its longest edge (people enlarge it themselves)."""
    return max(5, min(500, int(round(100.0 * px / max(1, max(sp.w, sp.h))))))


def tint_of(c):
    """A pet's colour settings as a hashable tuple, or None when the sprite keeps its own colours."""
    col = c["tint_color"] if c["tint_amt"] else ""
    t = (c["tint_hue"], c["tint_sat"], c["tint_bright"], col, c["tint_amt"] if col else 0)
    return None if t == (0, 100, 100, "", 0) else t


def tint_frame(im, hue, sat, bright, color, amt):
    """Recolour an RGBA picture: hue rotation, saturation, brightness, then a multiply colour overlay."""
    alpha = im.getchannel("A")
    rgb = im.convert("RGB")
    if hue or sat != 100 or bright != 100:
        h, s, v = rgb.convert("HSV").split()
        if hue:
            sh = int(round(hue * 256 / 360.0))
            h = h.point([(i + sh) % 256 for i in range(256)])
        if sat != 100:
            s = s.point([min(255, int(i * sat / 100.0)) for i in range(256)])
        if bright != 100:
            v = v.point([min(255, int(i * bright / 100.0)) for i in range(256)])
        rgb = Image.merge("HSV", (h, s, v)).convert("RGB")
    if color and amt:
        n = int(color[1:], 16)
        solid = Image.new("RGB", rgb.size, (n >> 16, (n >> 8) & 255, n & 255))
        rgb = Image.blend(rgb, ImageChops.multiply(rgb, solid), amt / 100.0)
    r, g, b = rgb.split()
    return Image.merge("RGBA", (r, g, b, alpha))


def sprite_is_grey(sp):
    """True for (nearly) colourless sprites, where a hue shift would do nothing."""
    try:
        small = sp.frames[0].copy()
        small.thumbnail((64, 64))
        mask = small.getchannel("A").point(lambda a: 255 if a > 128 else 0)
        return ImageStat.Stat(small.convert("RGB").convert("HSV").getchannel("S"), mask=mask).mean[0] < 40
    except Exception:
        return False


def get_frame(sp, idx, pxs, mirror, pixel, tint=None):
    key = (sp.path, idx, pxs, mirror, pixel, tint)
    im = FRAMES.get(key)
    if im is None:
        fr = sp.frames[idx]
        w = max(1, min(MAX_SIZE, int(round(fr.width * pxs))))
        h = max(1, min(MAX_SIZE, int(round(fr.height * pxs))))
        im = fr.resize((w, h), NEAREST if pixel else RESAMPLE)
        if tint:
            im = tint_frame(im, *tint)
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


def _draw_heart(d, x, y, s):
    r = max(2, s // 4)
    # two lobes + a point (outline first, then fill)
    for col, grow in (((120, 20, 50, 255), 2), ((255, 105, 150, 255), 0)):
        d.ellipse([x - 2 * r - grow, y - r - grow, x + grow, y + r + grow], fill=col)
        d.ellipse([x - grow, y - r - grow, x + 2 * r + grow, y + r + grow], fill=col)
        d.polygon([(x - 2 * r - grow, y + grow // 2), (x + 2 * r + grow, y + grow // 2),
                   (x, y + 2 * r + 2 * grow)], fill=col)


def _draw_drop(d, x, y, s):
    r = max(2, s // 4)
    for col, grow in (((20, 60, 120, 255), 2), ((120, 200, 255, 255), 0)):
        d.ellipse([x - r - grow, y - grow, x + r + grow, y + 2 * r + grow], fill=col)
        d.polygon([(x - r - grow, y + r), (x + r + grow, y + r), (x, y - 2 * r - grow)], fill=col)


def _draw_hat(d, cx, top, m, kind="santa"):
    """A hat sitting on the top edge of the sprite: santa, night (cap) or witch."""
    base = top + int(0.12 * m)
    white, grey = (255, 255, 255, 255), (180, 180, 180, 255)
    if kind == "witch":
        hw, hh = int(0.5 * m), int(0.5 * m)
        dark, out, band = (45, 30, 70, 255), (15, 8, 30, 255), (240, 140, 30, 255)
        d.ellipse([cx - int(hw * 0.75) - 2, base - 6, cx + int(hw * 0.75) + 2, base + 9], fill=out)
        d.ellipse([cx - int(hw * 0.75), base - 4, cx + int(hw * 0.75), base + 7], fill=dark)
        for col, grow in ((out, 2), (dark, 0)):
            d.polygon([(cx - hw // 3 - grow, base), (cx + hw // 3 + grow, base),
                       (cx + hw // 6, base - hh // 2), (cx + hw // 4 + grow, base - hh - grow)], fill=col)
        d.rectangle([cx - hw // 3, base - int(0.09 * m), cx + hw // 3, base - 2], fill=band)
        return
    hw, hh = int(0.5 * m), int(0.4 * m)
    red, out = ((214, 40, 48, 255), (110, 15, 20, 255)) if kind == "santa" else \
               ((70, 90, 185, 255), (25, 35, 90, 255))
    for col, grow in ((out, 2), (red, 0)):
        d.polygon([(cx - hw // 2 - grow, base), (cx + hw // 2 + grow, base),
                   (cx + hw // 3, base - hh // 2), (cx + hw // 2, base - hh + grow)], fill=col)
    pr = max(3, int(0.06 * m))
    d.ellipse([cx + hw // 2 - pr, base - hh - pr, cx + hw // 2 + pr, base - hh + pr], fill=white, outline=grey)
    d.rounded_rectangle([cx - hw // 2 - 3, base - 3, cx + hw // 2 + 3, base + max(4, int(0.07 * m))],
                        radius=4, fill=white, outline=grey)


HAT_DEFAULT_ADJ = (0.0, 0.0, 100.0, 0.0)           # x %, y %, scale %, rotation deg (counter-clockwise)
HAT_BAD = set()
# where each slot sits on a sprite: (picture width as a fraction of the sprite width,
# centre height as a fraction of the sprite height from its middle - None = a hat on top of the head)
SLOT_GEOM = {"hat": (0.60, None), "glasses": (0.58, -0.10), "scarf": (0.78, 0.31),
             "collar": (0.62, 0.37), "cape": (1.08, 0.14)}


def item_slot(h):
    return h.get("slot", "hat")


def default_hats():
    return [{"name": n, "kind": k, "slot": s, "path": ""} for n, k, s, _d in BUILTIN_ITEMS]


def _star_pts(cx, cy, r_out, r_in, n=5):
    pts = []
    for i in range(n * 2):
        a = math.pi * i / n - math.pi / 2
        r = r_out if i % 2 == 0 else r_in
        pts.append((cx + r * math.cos(a), cy + r * math.sin(a)))
    return pts


def _outline(d, pts, col, w):
    d.line(list(pts) + [pts[0]], fill=col, width=w, joint="curve")


def _striped(im, mask, vertical, c1, c2, step):
    """Fill the white part of `mask` with two-colour stripes."""
    pat = Image.new("RGBA", im.size, c1)
    pd = ImageDraw.Draw(pat)
    for i in range(0, im.size[0], step * 2):
        if vertical:
            pd.rectangle([i + step, 0, i + 2 * step, im.size[1]], fill=c2)
        else:
            pd.rectangle([0, i + step, im.size[0], i + 2 * step], fill=c2)
    im.paste(pat, (0, 0), mask)


def _draw_item(kind):
    """Draw one built-in accessory (non-seasonal hat, glasses, scarf, cape, collar) as a tight RGBA picture."""
    S = 600
    im = Image.new("RGBA", (S, S), (0, 0, 0, 0))
    d = ImageDraw.Draw(im)
    dark, white = (40, 35, 45, 255), (255, 255, 255, 255)
    if kind in ("round", "sun", "star"):
        if kind == "round":
            for cx in (170, 430):
                d.ellipse([cx - 105, 195, cx + 105, 405], fill=(190, 225, 255, 90), outline=dark, width=16)
                d.line([(cx - 55, 250), (cx - 25, 228)], fill=(255, 255, 255, 190), width=10)
        elif kind == "sun":
            for x0 in (60, 330):
                d.rounded_rectangle([x0, 225, x0 + 210, 370], radius=50, fill=(25, 25, 30, 255),
                                    outline=(8, 8, 10, 255), width=8)
                d.line([(x0 + 40, 262), (x0 + 85, 245)], fill=(255, 255, 255, 120), width=10)
            d.rectangle([60, 215, 540, 245], fill=(8, 8, 10, 255))
        else:
            for cx in (170, 430):
                pts = _star_pts(cx, 300, 125, 55)
                d.polygon(pts, fill=(255, 200, 40, 255))
                _outline(d, pts, (150, 100, 10, 255), 12)
            d.line([(150, 285), (170, 265)], fill=(255, 255, 255, 170), width=8)
        d.line([(272, 285), (328, 285)], fill=dark, width=14)
        d.line([(62, 280), (18, 255)], fill=dark, width=14)
        d.line([(538, 280), (582, 255)], fill=dark, width=14)
    elif kind in ("scarf_red", "scarf_stripe"):
        out, red = (110, 15, 25, 255), (205, 40, 55, 255)
        tail = [(370, 290), (500, 290), (522, 540), (415, 560)]
        if kind == "scarf_red":
            d.polygon(tail, fill=(188, 32, 46, 255))
            d.rounded_rectangle([20, 190, 580, 330], radius=62, fill=red)
        else:
            blue, wh = (60, 105, 200, 255), (245, 245, 250, 255)
            tm = Image.new("L", im.size, 0)
            ImageDraw.Draw(tm).polygon(tail, fill=255)
            _striped(im, tm, False, blue, wh, 36)
            bm = Image.new("L", im.size, 0)
            ImageDraw.Draw(bm).rounded_rectangle([20, 190, 580, 330], radius=62, fill=255)
            _striped(im, bm, True, blue, wh, 36)
            out = (25, 45, 110, 255)
        _outline(d, tail, out, 9)
        for i in range(5):
            x0 = 418 + i * 21
            d.line([(x0, 556 - i), (x0 - 3, 590 - i)], fill=out, width=8)
        d.rounded_rectangle([20, 190, 580, 330], radius=62, outline=out, width=10)
        d.ellipse([350, 240, 470, 350], fill=(185, 30, 45, 255) if kind == "scarf_red" else (245, 245, 250, 255),
                  outline=out, width=9)
    elif kind in ("cape_hero", "cape_royal"):
        royal = kind == "cape_royal"
        body, edge = ((115, 55, 165, 255), (50, 20, 80, 255)) if royal else ((200, 35, 45, 255), (110, 15, 25, 255))
        if royal:
            pts = [(170, 20), (430, 20), (590, 520), (10, 520)]
        else:
            bottom = [(590 - i * 58, 548 + (24 if i % 2 else -4)) for i in range(11)]
            pts = [(170, 20), (430, 20), (590, 520)] + bottom + [(10, 520)]
        d.polygon(pts, fill=body)
        _outline(d, pts, edge, 10)
        if royal:
            for poly in ([(10, 520), (590, 520), (600, 580), (0, 580)], [(170, 20), (430, 20), (448, 80), (152, 80)]):
                d.polygon(poly, fill=(246, 246, 250, 255))
                _outline(d, poly, (170, 170, 180, 255), 6)
            for x in range(40, 580, 75):
                d.ellipse([x - 9, 535, x + 9, 553], fill=(25, 25, 30, 255))
                d.line([(x, 553), (x, 572)], fill=(25, 25, 30, 255), width=6)
        else:
            for a, b in (((260, 60), (200, 545)), ((300, 60), (300, 548)), ((340, 60), (400, 545))):
                d.line([a, b], fill=(150, 20, 32, 255), width=10)
        for cx in (170, 430):
            d.ellipse([cx - 24, 4, cx + 24, 52], fill=(250, 205, 60, 255), outline=(150, 100, 10, 255), width=6)
    elif kind in ("collar_red", "collar_bell", "collar_gold"):
        if kind == "collar_gold":
            band, edge = (238, 192, 52, 255), (150, 105, 15, 255)
        elif kind == "collar_bell":
            band, edge = (70, 120, 210, 255), (25, 45, 110, 255)
        else:
            band, edge = (205, 40, 55, 255), (110, 15, 25, 255)
        d.rounded_rectangle([20, 40, 580, 125], radius=40, fill=band, outline=edge, width=8)
        if kind != "collar_gold":
            for x in range(50, 560, 40):
                d.line([(x, 82), (x + 20, 82)], fill=(255, 255, 255, 170), width=5)
        if kind == "collar_red":                                            # round name tag
            d.ellipse([255, 125, 345, 215], fill=(250, 205, 60, 255), outline=(150, 100, 10, 255), width=8)
            d.ellipse([290, 140, 310, 160], fill=(150, 100, 10, 255))
        elif kind == "collar_bell":                                         # jingle bell
            d.ellipse([245, 115, 355, 225], fill=(250, 205, 60, 255), outline=(150, 100, 10, 255), width=8)
            d.line([(262, 175), (338, 175)], fill=(120, 80, 10, 255), width=7)
            d.ellipse([288, 178, 312, 202], fill=(120, 80, 10, 255))
            d.line([(272, 142), (290, 132)], fill=(255, 255, 255, 190), width=8)
        else:                                                               # gold with gems
            gem = [(300, 95), (352, 150), (300, 225), (248, 150)]
            d.polygon(gem, fill=(210, 30, 60, 255))
            _outline(d, gem, (100, 10, 30, 255), 8)
            for cx in (130, 470):
                d.ellipse([cx - 18, 64, cx + 18, 100], fill=(60, 130, 230, 255), outline=(20, 50, 120, 255), width=5)
    elif kind == "party":
        pts = [(100, 560), (500, 560), (300, 60)]
        d.polygon(pts, fill=(230, 70, 160, 255))
        _outline(d, pts, (120, 20, 80, 255), 10)
        for x, y in ((300, 300), (240, 420), (360, 420), (300, 500), (200, 520), (400, 520)):
            d.ellipse([x - 18, y - 18, x + 18, y + 18], fill=(255, 220, 60, 255))
        d.ellipse([260, 24, 340, 104], fill=(255, 220, 60, 255), outline=(170, 120, 10, 255), width=6)
    elif kind == "crown":
        pts = [(60, 560), (60, 230), (170, 360), (300, 150), (430, 360), (540, 230), (540, 560)]
        d.polygon(pts, fill=(246, 196, 46, 255))
        _outline(d, pts, (150, 100, 15, 255), 10)
        d.rectangle([60, 480, 540, 560], fill=(218, 160, 30, 255), outline=(150, 100, 15, 255), width=8)
        for x, y in ((60, 230), (300, 150), (540, 230)):
            d.ellipse([x - 24, y - 24, x + 24, y + 24], fill=(246, 196, 46, 255), outline=(150, 100, 15, 255), width=7)
        d.ellipse([274, 250, 326, 302], fill=(215, 30, 60, 255), outline=(100, 10, 30, 255), width=6)
        for x, col in ((150, (60, 130, 230, 255)), (300, (215, 30, 60, 255)), (450, (60, 130, 230, 255))):
            d.ellipse([x - 18, 502, x + 18, 538], fill=col, outline=(40, 40, 60, 255), width=4)
    elif kind == "tophat":
        d.ellipse([60, 450, 540, 570], fill=(30, 30, 35, 255), outline=(8, 8, 10, 255), width=6)
        d.rectangle([150, 70, 450, 500], fill=(30, 30, 35, 255))
        d.rectangle([150, 390, 450, 465], fill=(190, 35, 45, 255))
        d.rectangle([272, 395, 328, 460], outline=(250, 205, 60, 255), width=9)
        d.ellipse([150, 35, 450, 105], fill=(52, 52, 60, 255), outline=(8, 8, 10, 255), width=6)
        d.line([(190, 130), (190, 370)], fill=(255, 255, 255, 60), width=10)
    box = im.getchannel("A").getbbox()
    return im.crop(box) if box else im


def preset_hat_img(kind):
    if kind in RECOLOR:
        base, shift = RECOLOR[kind]
        im = preset_hat_img(base).convert("RGBA")
        h, sat, v = im.convert("RGB").convert("HSV").split()
        out = Image.merge("HSV", (h.point(lambda x: (x + shift) % 256), sat, v)).convert("RGBA")
        out.putalpha(im.getchannel("A"))
        return out
    """Draw a built-in item once, as a tight RGBA picture (bottom centre of a hat = where it sits on the head)."""
    if kind not in ("santa", "night", "witch"):
        return _draw_item(kind)
    canvas = Image.new("RGBA", (560, 560), (0, 0, 0, 0))
    _draw_hat(ImageDraw.Draw(canvas), 280, 323, 640, kind)
    box = canvas.getchannel("A").getbbox()
    return canvas.crop(box) if box else canvas


def hat_sprite(h):
    """Sprite (one or many frames) for a library hat, or None if its file can't be read."""
    if h["kind"] != "file":
        key = "hat:" + h["kind"]
        sp = SPRITES.get(key)
        if sp is None:
            sp = SPRITES[key] = Sprite(key, [preset_hat_img(h["kind"])], [100])
        return sp
    pth = h.get("path", "")
    if pth in HAT_BAD:
        return None
    try:
        return load_sprite(pth)
    except Exception:
        HAT_BAD.add(pth)
        log("hat load failed: " + pth)
        return None


def hat_frame(sp, now):
    if sp.n <= 1:
        return 0
    t = int(now * 1000) % max(1, sum(sp.durs))
    for i, dur in enumerate(sp.durs):
        if t < dur:
            return i
        t -= dur
    return 0


def hat_placed(sp, idx, adj, w, h, mirror, slot="hat"):
    """The item picture (scaled, mirrored, rotated) and where its centre lands relative to the sprite centre."""
    x, y, scale, rot = adj
    wf, cy_frac = SLOT_GEOM.get(slot, SLOT_GEOM["hat"])
    fr = sp.frames[idx % sp.n]
    tw = max(4, int(wf * w * scale / 100.0))
    th = max(4, int(round(fr.height * tw / float(fr.width))))
    im = fr.resize((tw, th), RESAMPLE)
    if mirror:
        im, x, rot = im.transpose(FLIP_LR), -x, -rot
    if rot:
        im = im.rotate(rot, resample=BICUBIC, expand=True)
    ax = x / 100.0 * w
    if cy_frac is None:                                      # a hat: bottom centre sits on the head
        ay = -h / 2.0 + 0.12 * max(w, h) + y / 100.0 * h     # ...just inside the top edge by default
        r, t = th / 2.0, math.radians(rot)
        return im, ax - r * math.sin(t), ay - r * math.cos(t)    # rotate around the bottom centre
    return im, ax, cy_frac * h + y / 100.0 * h               # everything else rotates around its centre


def _paste_layer(canvas, im, cx, cy, hx, hy):
    canvas.alpha_composite(im, (max(0, int(cx + hx - im.width / 2.0)), max(0, int(cy + hy - im.height / 2.0))))


def build_entry(frame, angle, shadow, zzz, fx=None, hat=None, mirror=False, acc=None):
    """Compose sprite (+ tilt, shadow, Zzz, hat and accessories) onto a transparent canvas centred on the sprite.
    hat = (sprite, frame, adj); acc = [(slot, (sprite, frame, adj)), ...]; the cape is drawn behind the pet."""
    w, h = frame.size
    m = max(w, h)
    pad = 3
    if shadow:
        pad = max(pad, int(0.16 * m) + 3)
    if zzz >= 0 or fx:
        pad = max(pad, int(0.6 * m))
    side = int(math.ceil(math.hypot(w, h))) + 2 * pad + 4
    layers = []                                    # (slot, picture, x, y) with x, y from the sprite centre
    if hat:                                        # hat = (sprite, frame index, (x, y, scale, rot))
        layers.append(("hat",) + hat_placed(hat[0], hat[1], hat[2], w, h, mirror, "hat"))
    for slot, a in (acc or ()):
        layers.append((slot,) + hat_placed(a[0], a[1], a[2], w, h, mirror, slot))
    for _sl, him, hx, hy in layers:
        need = max(abs(hx) + him.width / 2.0, abs(hy) + him.height / 2.0)
        side = max(side, 2 * int(need) + 8)
    cx = cy = side // 2
    canvas = Image.new("RGBA", (side, side), (0, 0, 0, 0))
    if shadow:                                     # blur only a small tile around the ellipse, not the whole canvas
        ry, rx = 0.07 * h + 2, 0.38 * w
        ys = cy + h / 2.0 - ry * 0.3
        blur = max(2, ry * 0.6)
        mg = int(blur * 3) + 3
        x0, y0 = int(cx - rx) - mg, int(ys - ry) - mg
        tile = Image.new("RGBA", (int(2 * rx) + 2 * mg + 2, int(2 * ry) + 2 * mg + 2), (0, 0, 0, 0))
        ImageDraw.Draw(tile).ellipse([cx - rx - x0, ys - ry - y0, cx + rx - x0, ys + ry - y0], fill=(0, 0, 0, 105))
        canvas.paste(tile.filter(ImageFilter.GaussianBlur(blur)), (x0, y0))
    spr = (frame.rotate(angle, resample=BILINEAR if FAST_ROTATE[0] else BICUBIC, expand=True)
           if angle else frame)
    x, y = (side - spr.width) // 2, (side - spr.height) // 2
    if x < 0 or y < 0:
        spr = spr.crop((max(0, -x), max(0, -y), spr.width - max(0, -x), spr.height - max(0, -y)))
        x, y = max(0, x), max(0, y)
    for slot, him, hx, hy in layers:               # the cape hangs behind the pet
        if slot == "cape":
            _paste_layer(canvas, him, cx, cy, hx, hy)
    canvas.alpha_composite(spr, (x, y))
    if zzz >= 0:
        d = ImageDraw.Draw(canvas)
        base = max(8, int(0.16 * m))
        for i in range(3):
            s = int(base * (0.6 + 0.3 * i))
            _draw_z(d, cx + int(0.28 * w) + i * int(base * 0.9),
                    cy - int(0.5 * h) - i * int(base * 0.9) - zzz * int(base * 0.25), s)
    if fx:
        d = ImageDraw.Draw(canvas)
        kind, ph = fx
        s = max(10, int(0.2 * m))
        if kind == "heart":                          # two hearts floating up and to the side
            for i in range(2):
                t = (ph + i * 1.5) % 3
                _draw_heart(d, cx + int(0.3 * w) + i * int(s * 1.1), cy - int(0.3 * h) - int(t * s * 0.5), s)
        elif kind == "sweat":                        # CPU maxed: drops running down both sides
            for i, side_ in enumerate((1, -1, 1)):
                t = (ph + i) % 3
                _draw_drop(d, cx + side_ * int((0.34 + 0.07 * (i // 2)) * w),
                           cy - int(0.4 * h) + int(t * s * 0.5), s)
        elif kind == "note":                         # music: notes floating up
            for i in range(2):
                t = (ph + i * 1.5) % 3
                nx = cx + (1 if i else -1) * int(0.42 * w)
                ny = cy - int(0.3 * h) - int(t * s * 0.5)
                r = max(3, s // 4)
                for col, g in (((45, 20, 90, 255), 2), ((185, 140, 255, 255), 0)):
                    d.ellipse([nx - r - g, ny - g, nx + r + g, ny + 2 * r + g], fill=col)
                    d.rectangle([nx + r - 2 - g, ny - s - g, nx + r + g, ny + r], fill=col)
                    d.rectangle([nx + r - g, ny - s - g, nx + 3 * r + g, ny - s + r + g], fill=col)
        elif kind != "drop":
            draw_particles(d, kind, ph, cx, cy, w, h, s)
        else:                                        # sweat drop wobbling at the temple
            _draw_drop(d, cx + int(0.3 * w) + ph * 3, cy - int(0.4 * h) + ph * int(s * 0.3), s)
    for want in ("collar", "scarf", "glasses", "hat"):          # bottom to top
        for slot, him, hx, hy in layers:
            if slot == want:
                _paste_layer(canvas, him, cx, cy, hx, hy)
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
    s, fade = math.sin, 1 - p
    if effect == "flip":                             # jump up and do a backflip
        e = p * p * (3 - 2 * p)
        return 0.0, -s(p * math.pi) * 0.9 * h, 360.0 * e
    if effect == "jelly":
        return 0.0, 0.0, 0.0                         # all squash and stretch, see effect_squash
    if effect == "wiggle":
        return s(p * math.pi * 6) * 0.06 * w, 0.0, s(p * math.pi * 10) * 22 * fade
    if effect == "zoomies":                          # runs two little laps
        a, r = p * math.pi * 4, s(p * math.pi)
        return s(a) * 0.8 * w * r, (math.cos(a) - 1) * 0.35 * h * r, -s(a) * 15 * r
    if effect == "nod":
        return 0.0, abs(s(p * math.pi * 3)) * 0.18 * h, s(p * math.pi * 6) * 8
    if effect == "triple hop":
        return 0.0, -abs(s(p * math.pi * 3)) * (0.35 + 0.45 * p) * h, 0.0
    if effect == "swing":
        a = s(p * math.pi * 4) * fade
        return a * 0.35 * w, -abs(a) * 0.2 * h, -a * 35
    if effect == "dizzy":
        a = p * math.pi * 6
        return s(a) * 0.25 * w * fade, (math.cos(a) - 1) * 0.1 * h * fade, s(a) * 28 * fade
    if effect == "bow":
        return 0.0, s(p * math.pi) * 0.15 * h, -s(p * math.pi) * 35
    if effect == "moonwalk":
        return -s(p * math.pi * 2) * 0.7 * w, -abs(s(p * math.pi * 8)) * 0.05 * h, s(p * math.pi) * 10
    if effect == "shiver":
        return s(p * math.pi * 30) * 0.05 * w, 0.0, 0.0
    if effect == "figure eight":
        return s(p * math.pi * 2) * 0.6 * w, s(p * math.pi * 4) * 0.25 * h, 0.0
    if effect == "pendulum":
        return 0.0, 0.0, s(p * math.pi * 4) * 40 * fade
    if effect == "pop":
        return 0.0, 0.0, 0.0
    if effect == "flip twice":
        return 0.0, -s(p * math.pi) * 1.2 * h, 720.0 * p * p * (3 - 2 * p)
    return 0.0, -abs(s(p * math.pi * 2)) * 0.5 * h * (1 - 0.5 * p), 0.0   # hop


def effect_squash(effect, p):
    """(width, height) multipliers for reactions that squash and stretch the pet."""
    if effect == "pop":
        k = 1 + round(math.sin(p * math.pi) * 10) / 25.0
        return k, k
    if effect != "jelly":
        return 1.0, 1.0
    k = math.sin(p * math.pi * 6) * 0.38 * (1 - p)
    q = lambda v: round(v * 25) / 25.0               # coarse steps keep the frame cache small
    return q(1 + k), q(1 - k)


REACT_DUR = {"hop": 0.8, "spin": 0.7, "shake": 0.7, "flip": 1.0, "jelly": 1.3, "wiggle": 1.0, "zoomies": 1.6,
             "nod": 1.0, "triple hop": 1.4, "swing": 1.5, "dizzy": 2.0,
             "bow": 1.2, "moonwalk": 1.8, "shiver": 1.2, "figure eight": 1.8, "pendulum": 1.8, "pop": 0.8, "flip twice": 1.4}


def draw_particles(d, kind, ph, cx, cy, w, h, s):
    """One frame (ph = 0..7) of a particle effect around a w x h pet centred on (cx, cy)."""
    r = max(3, s // 3)
    t = ph / 8.0
    top = cy - h / 2.0
    if kind == "sparkle":
        for i, (ax, ay) in enumerate(((-.55, -.35), (.55, -.45), (.48, .25), (-.5, .2), (0, -.68))):
            k = r * (0.45 + 0.75 * abs(math.sin((t + i * 0.23) * math.pi)))
            x, y = cx + ax * w, cy + ay * h
            pts = []
            for j in range(8):
                rr = k if j % 2 == 0 else k * 0.3
                pts.append((x + math.cos(j * math.pi / 4) * rr, y + math.sin(j * math.pi / 4) * rr))
            d.polygon(pts, fill=(255, 230, 90, 255), outline=(190, 130, 0, 255))
    elif kind == "stars":                            # circling the head
        for i in range(4):
            a = (t + i / 4.0) * 2 * math.pi
            x, y = cx + math.cos(a) * 0.48 * w, top + math.sin(a) * 0.13 * h
            pts = []
            for j in range(10):
                rr = r if j % 2 == 0 else r * 0.45
                an = -math.pi / 2 + j * math.pi / 5
                pts.append((x + math.cos(an) * rr, y + math.sin(an) * rr))
            d.polygon(pts, fill=(255, 205, 40, 255), outline=(150, 90, 0, 255))
    elif kind == "confetti":
        cols = ((240, 70, 90), (60, 160, 240), (250, 200, 40), (90, 200, 110), (180, 110, 240))
        for i in range(14):
            u = (t + i * 0.071) % 1.0
            x = cx + ((i * 0.618) % 1.0 - 0.5) * 1.6 * w + math.sin(u * 6 + i) * r * 0.5
            y = top - 0.5 * h + u * 1.2 * h
            a = u * 9 + i
            dx, dy = math.cos(a) * r * 0.6, math.sin(a) * r * 0.6
            d.line([(x - dx, y - dy), (x + dx, y + dy)], fill=cols[i % 5] + (255,), width=max(2, r // 2))
    elif kind == "bubbles":
        for i in range(5):
            u = (t + i * 0.2) % 1.0
            x = cx + (i - 2) * 0.27 * w + math.sin(u * 5 + i) * r * 0.5
            y = cy - 0.1 * h - u * 0.75 * h
            k = r * (0.5 + 0.55 * u)
            d.ellipse([x - k, y - k, x + k, y + k], fill=(190, 230, 255, 130), outline=(60, 130, 200, 255), width=2)
            d.ellipse([x - k * .5, y - k * .5, x - k * .1, y - k * .1], fill=(255, 255, 255, 230))
    elif kind == "flowers":
        for i, (ax, ay) in enumerate(((-.55, -.4), (.55, -.5), (0, -.75))):
            x, y = cx + ax * w, cy + ay * h + math.sin((t + i / 3.0) * 2 * math.pi) * r * 0.5
            for j in range(5):
                a = j * 2 * math.pi / 5 + t * 2 * math.pi / 5
                px_, py_, k = x + math.cos(a) * r * 0.8, y + math.sin(a) * r * 0.8, r * 0.6
                d.ellipse([px_ - k, py_ - k, px_ + k, py_ + k], fill=(255, 140, 190, 255), outline=(160, 40, 100, 255))
            d.ellipse([x - r * .55, y - r * .55, x + r * .55, y + r * .55], fill=(255, 220, 60, 255))
    elif kind in ("bang", "what"):
        x = cx + 0.55 * w
        y = top - 0.15 * h - abs(math.sin(t * math.pi)) * r
        col = (235, 50, 50, 255) if kind == "bang" else (70, 110, 230, 255)
        d.ellipse([x - s, y - s, x + s, y + s], fill=(255, 255, 255, 245), outline=col, width=max(2, r // 2))
        lw = max(2, int(s * 0.28))
        if kind == "bang":
            d.line([(x, y - s * .6), (x, y + s * .15)], fill=col, width=lw)
        else:
            d.arc([x - s * .45, y - s * .7, x + s * .45, y + s * .05], 180, 90, fill=col, width=lw)
            d.line([(x, y), (x, y + s * .25)], fill=col, width=lw)
        d.ellipse([x - lw * .7, y + s * .5 - lw * .7, x + lw * .7, y + s * .5 + lw * .7], fill=col)
    elif kind == "angry":
        x, y = cx + 0.48 * w, top - 0.05 * h
        k = s * (0.75 + 0.2 * abs(math.sin(t * 2 * math.pi)))
        lw = max(3, int(s * 0.22))
        for sx_, sy_ in ((-1, -1), (1, -1), (-1, 1), (1, 1)):
            d.line([(x + sx_ * k * .25, y + sy_ * k), (x + sx_ * k * .25, y + sy_ * k * .25),
                    (x + sx_ * k, y + sy_ * k * .25)], fill=(230, 30, 30, 255), width=lw, joint="curve")


# ==================================================================== behaviour
# ======================================================================= sound
SOUND_ON = [True]
SOUNDS = {}
VOICE_EVENTS = [('petted', 'Petted', 700, 1100, 0.18), ('grabbed', 'Picked up', 900, 1400, 0.1), ('thrown', 'Thrown', 500, 1500, 0.4), ('landed', 'Landing', 200, 80, 0.15), ('hungry', 'Hungry', 400, 250, 0.35), ('sleep', 'Falling asleep', 300, 150, 0.6), ('wake', 'Waking up', 350, 800, 0.3), ('trick', 'Trick', 800, 1600, 0.2), ('dizzy', 'Dizzy', 700, 300, 0.5), ('flee', 'Running away', 1200, 1500, 0.12), ('caught', 'Caught', 600, 200, 0.2), ('pounce', 'Pounce', 300, 900, 0.12)]   # (event, label, from Hz, to Hz, seconds)
VOICE_KINDS = ("squeak", "whee", "boing", "munch") + tuple(v[0] for v in VOICE_EVENTS)
VOICE_LABELS = {"squeak": "Squeak (petted, tricks)", "whee": "Whee (happy, friends)",
                "boing": "Boing (hops, bounces)", "munch": "Munch (eating)"}
VOICE_LABELS.update({v[0]: v[1] for v in VOICE_EVENTS})
SOUND_EXT = (".wav", ".mp3", ".ogg")
LONG_SOUND_SECS = 3.0               # longer sounds are not interrupted by other sounds
_BUSY_UNTIL = [0.0]
VOICE = [None]                      # the pet whose update() is running - play() uses its voice
try:
    import miniaudio                  # decodes MP3 / OGG (winsound only plays WAV)
except Exception:
    miniaudio = None
try:
    import winsound
except Exception:
    winsound = None


def _synth(kind, pitch=1.0):
    sr, out = 22050, []

    def tone(f0, f1, dur, vol=0.4, noise=0.0):
        n, ph = int(sr * dur), 0.0
        for i in range(n):
            t = i / float(n)
            ph += 2 * math.pi * (f0 + (f1 - f0) * t) * pitch / sr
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
    elif kind != "whee":
        tone(*next(v[2:] for v in VOICE_EVENTS if v[0] == kind))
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


def plain_wav(path):
    """True for a PCM .wav that winsound can play as it is."""
    try:
        with wave.open(path, "rb") as w:
            return w.getnchannels() in (1, 2) and w.getsampwidth() in (1, 2) and w.getnframes() > 0
    except Exception:
        return False


def playable_wav(path):
    """A .wav file winsound can play for this custom sound, or None. MP3 / OGG (and unusual WAVs)
    are converted once, in small chunks, and kept in the sound cache."""
    try:
        st = os.stat(path)
        if path.lower().endswith(".wav") and plain_wav(path):
            return path
        key = "%s|%d|%d" % (path, st.st_mtime_ns, st.st_size)
        cache = os.path.join(APP_DIR, "soundcache")
        out = os.path.join(cache, hashlib.sha1(key.encode("utf-8", "replace")).hexdigest()[:16] + ".wav")
        if os.path.exists(out):
            return out
        if miniaudio is None:
            return None
        os.makedirs(cache, exist_ok=True)
        with open(path, "rb") as f:
            data = f.read()          # decode from memory so non-English file names work
        tmp, frames = out + ".tmp", 0
        try:
            with wave.open(tmp, "wb") as w:
                w.setnchannels(2)
                w.setsampwidth(2)
                w.setframerate(44100)
                for chunk in miniaudio.stream_memory(data, output_format=miniaudio.SampleFormat.SIGNED16,
                                                     nchannels=2, sample_rate=44100):
                    w.writeframes(chunk.tobytes())
                    frames += len(chunk) // 2
            if not frames:
                return None
            os.replace(tmp, out)
        finally:
            if os.path.exists(tmp):
                os.remove(tmp)
        return out
    except Exception as e:
        log("can't load sound %s: %s" % (path, e))
        return None


def wav_seconds(path):
    try:
        with wave.open(path, "rb") as w:
            return w.getnframes() / float(w.getframerate())
    except Exception:
        return 0.0


def sound_for(kind, pet):
    """This pet's own sound for `kind` as a .wav path: its custom file if it has one, else the synth at its pitch."""
    pitch = 100
    if pet is not None:
        path = pet.cfg["voice"].get(kind)
        if path:
            wav = playable_wav(path)
            if wav:
                return wav
        pitch = pet.cfg["voice_pitch"]
    key = (kind, pitch)
    out = SOUNDS.get(key)
    if out is None or not os.path.exists(out):
        # winsound can't play from memory in the background, so the synth goes through a file too
        cache = os.path.join(APP_DIR, "soundcache")
        os.makedirs(cache, exist_ok=True)
        out = os.path.join(cache, "synth_%s_%d.wav" % key)
        with open(out, "wb") as f:
            f.write(_synth(kind, pitch / 100.0))
        SOUNDS[key] = out
    return out


def play(kind, pet=None, force=False):
    if not (IS_WIN and winsound and SOUND_ON[0]):
        return
    if not force and time.perf_counter() < _BUSY_UNTIL[0]:
        return                              # let a long custom sound finish
    try:
        wav = sound_for(kind, pet or VOICE[0])
        winsound.PlaySound(wav, winsound.SND_FILENAME | winsound.SND_ASYNC | winsound.SND_NODEFAULT)
        secs = wav_seconds(wav)
        _BUSY_UNTIL[0] = time.perf_counter() + secs if secs > LONG_SOUND_SECS else 0.0
    except Exception as e:
        log("sound failed: %s" % e)


def stop_sound():
    _BUSY_UNTIL[0] = 0.0
    if winsound:
        try:
            winsound.PlaySound(None, 0)
        except Exception:
            pass


def say_sound_wav(pet, key):
    """The .wav for this pet's own sound for the speech line `key`, or None if it has none."""
    path = pet.cfg.get("say_sound", {}).get(key) if pet is not None else None
    return playable_wav(path) if path else None


def play_say_sound(wav, bubble_secs):
    """Play a speech sound. Other sounds keep out of its way until it ends or the bubble goes
    (whichever is first). Returns how many seconds the sound will play (0 if it didn't start)."""
    if not (wav and IS_WIN and winsound and SOUND_ON[0]):
        return 0.0
    try:
        winsound.PlaySound(wav, winsound.SND_FILENAME | winsound.SND_ASYNC | winsound.SND_NODEFAULT)
    except Exception as e:
        log("speech sound failed: %s" % e)
        return 0.0
    secs = wav_seconds(wav) or bubble_secs
    _BUSY_UNTIL[0] = time.perf_counter() + min(secs, bubble_secs)
    return secs


# ============================================================== speech bubbles
_FONT = {}
BUBBLES = {}
_LATIN = ("segoeui.ttf", "arial.ttf", "DejaVuSans.ttf", "LiberationSans-Regular.ttf")
_CJK = ("msyh.ttc", "YuGothM.ttc", "malgun.ttf", "NotoSansCJK-Regular.ttc", "wqy-zenhei.ttc")


def _font(text=""):
    cjk = any(ord(ch) >= 0x2E80 for ch in text)
    if cjk not in _FONT:
        font = None
        for name in (_CJK + _LATIN) if cjk else _LATIN:
            try:
                font = ImageFont.truetype(name, 15)
                break
            except Exception:
                pass
        if font is None:
            try:
                font = ImageFont.load_default(15)
            except Exception:
                font = ImageFont.load_default()
        _FONT[cjk] = font
    return _FONT[cjk]


def bubble_entry(text):
    e = BUBBLES.get(text)
    if e is not None:
        return e
    f = _font(text)
    shown = textwrap.fill(text, 26) if len(text) > 26 else text
    bb = ImageDraw.Draw(Image.new("RGBA", (1, 1))).multiline_textbbox((0, 0), shown, font=f)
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
    d.multiline_text((pad + 2 - bb[0], pad + 2 - bb[1]), shown, font=f, fill=(25, 25, 25, 255))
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
    nums = [int(n) for n in re.findall(r"\d+", tag or "")[:4]] or [0]
    return tuple(nums + [0] * (4 - len(nums)))          # so 1.2 and 1.2.0 compare as equal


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


MAX_PACK_BYTES = 200 * 1024 * 1024
MAX_PACK_SOUND_BYTES = 500 * 1024 * 1024
RAW_PREFIX = "https://raw.githubusercontent.com/"


def open_folder(path):
    try:
        os.makedirs(path, exist_ok=True)
        if IS_WIN:
            os.startfile(path)
        else:
            subprocess.Popen(["open" if IS_MAC else "xdg-open", path])
    except Exception as e:
        log("open folder failed: %s" % e)


# ====================================================================== paw prints
PAWS = {}
MAX_PAWS = 60
NO_PRINT = ("held", "thrown", "sleep", "peek", "nap", "fun")


def paw_entry(col, size, ang):
    """A paw print (toes pointing along the travel direction) as a ready-to-show Entry."""
    key = (col, size, ang)
    ent = PAWS.get(key)
    if ent is None:
        if len(PAWS) > 400:
            PAWS.clear()
        S = 4
        n = size * S
        im = Image.new("RGBA", (n, n), (0, 0, 0, 0))
        d = ImageDraw.Draw(im)
        fill = tuple(col) + (255,)
        d.ellipse([0.22 * n, 0.50 * n, 0.78 * n, 0.92 * n], fill=fill)                       # the big pad
        for cx, cy, r in ((0.15, 0.42, 0.10), (0.38, 0.22, 0.11), (0.62, 0.22, 0.11), (0.85, 0.42, 0.10)):
            d.ellipse([(cx - r) * n, (cy - 1.2 * r) * n, (cx + r) * n, (cy + 1.2 * r) * n], fill=fill)   # toes
        im = im.resize((size, size), RESAMPLE)
        if ang:
            im = im.rotate(-ang, resample=BICUBIC, expand=True)
        ent = PAWS[key] = Entry(im)
    return ent


class Env:
    now = dt = px = py = pspeed = cursor_idle = 0.0
    click = hidden = down = alt = False
    sw, sh, ox, oy = 1920, 1080, 0, 0
    treats, by_name, pets = (), {}, ()
    toys, shared_play = (), None
    eat = None
    paused = False
    winrect = None
    grab_owner = None
    find_dock = rect_of = stat = None
    floor_at = paw = None                  # taskbar-aware floor, paw-print drop
    winhwnd = 0                            # handle of the window `winrect` belongs to
    quiet = False
    focus_perch = False
    hats = ()
    game_catch = False
    caught = None
    excited = music = cpu_hot = low_batt = False
    level = 0.0


class Treat:
    def __init__(self, app, x, y, now):
        self.app, self.x, self.y, self.born = app, x, y, now
        self.win = app.new_window()
        safe_draw(self, treat_entry(), int(x - 15), int(y - 15), 255)

    def destroy(self):
        self.win.destroy()


class FallingTreat(Treat):
    """A treat that drops down the screen (treat rain game)."""

    def __init__(self, app, x, y, vy):
        Treat.__init__(self, app, x, y, 0.0)
        self.vy = vy

    def step(self, dt):
        self.y += self.vy * dt
        self.win.move(int(self.x - 15), int(self.y - 15))


# ================================================================== alive: diary + holidays
DIARY_STATS = ("keys", "petted", "treats", "throws", "docks", "tricks", "pounces", "catches", "distance", "seconds")
DEFAULT_ALIVE = {"diary_on": True, "diary_hour": 22, "diary_say": True,
                 "snow_on": True, "fw_on": True, "cake_on": True, "bday_m": 0, "bday_d": 0,
                 "fw_seen": "", "fw_mid": "", "cake_seen": ""}


def clean_alive(raw):
    a = dict(DEFAULT_ALIVE)
    if isinstance(raw, dict):
        for k in ("diary_on", "diary_say", "snow_on", "fw_on", "cake_on"):
            if isinstance(raw.get(k), bool):
                a[k] = raw[k]
        for k, lo, hi in (("diary_hour", 17, 23), ("bday_m", 0, 12), ("bday_d", 0, 31)):
            try:
                a[k] = max(lo, min(hi, int(raw.get(k, a[k]))))
            except (TypeError, ValueError, OverflowError):
                pass
        for k in ("fw_seen", "fw_mid", "cake_seen"):
            v = raw.get(k)
            if isinstance(v, str) and len(v) <= 12:
                a[k] = v
    return a


def default_diary():
    return {"entries": [], "day": {"date": "", "base": {}, "written": False}}


def clean_diary(raw):
    d = default_diary()
    if not isinstance(raw, dict):
        return d
    rows = raw.get("entries") if isinstance(raw.get("entries"), list) else []
    for e in rows[:90]:
        if isinstance(e, dict) and isinstance(e.get("text"), str) and isinstance(e.get("date"), str):
            d["entries"].append({"date": e["date"][:10], "pet": str(e.get("pet", ""))[:30], "text": e["text"][:900]})
    day = raw.get("day")
    if isinstance(day, dict) and isinstance(day.get("date"), str):
        base = day.get("base") if isinstance(day.get("base"), dict) else {}
        d["day"] = {"date": day["date"][:10], "written": bool(day.get("written")),
                    "base": {k: float(v) for k, v in base.items()
                             if k in DIARY_STATS and isinstance(v, (int, float)) and not isinstance(v, bool)}}
    return d


def _times(n):
    return {0: "zero times", 1: "once", 2: "twice"}.get(n, "%d times" % n)


def _plural(n, word):
    return "%d %s%s" % (n, word, "" if n == 1 else "s")


def diary_text(name, d, rng):
    """What the pet writes about the day. Returns (full entry, short version to say out loud)."""
    num = lambda x: format(int(x), ",")
    keys, pet = int(d.get("keys", 0)), int(d.get("petted", 0))
    if keys <= 0:
        first = "dear diary. today my human typed nothing at all and petted me %s." % _times(pet)
    else:
        first = "dear diary. today my human typed %s keys and petted me %s." % (num(keys), _times(pet))
    if pet == 0:
        verdict = rng.choice(["unacceptable.", "i am writing to the manager.", "i have never felt so alone."])
    elif pet == 1:
        verdict = rng.choice(["once. barely counts.", "a single pat. i am not impressed."])
    elif pet == 2:
        verdict = rng.choice(["unacceptable.", "they can do better."])
    elif pet <= 5:
        verdict = rng.choice(["acceptable, i suppose.", "a decent effort."])
    else:
        verdict = rng.choice(["i forgive everything.", "this is the good timeline."])
    t = int(d.get("treats", 0))
    if t <= 0:
        treats = rng.choice(["zero treats. i checked the bowl twice.", "not one treat. i will remember this."])
    elif t == 1:
        treats = "one treat. ONE."
    elif t < 5:
        treats = "%s. adequate." % _plural(t, "treat")
    else:
        treats = "%s. now we are talking." % _plural(t, "treat")
    more = []
    for key, word, text in (("throws", "time", "got thrown %s. we will discuss this."),
                            ("docks", "window", "sat on %s. best seat in the house."),
                            ("tricks", "trick", "did %s for free. i expect payment."),
                            ("pounces", "time", "pounced %s. the cursor never stood a chance."),
                            ("catches", "time", "was caught %s. rude.")):
        n = int(d.get(key, 0))
        if n > 0:
            more.append(text % _plural(n, word))
    if int(d.get("distance", 0)) >= 5000:
        more.append("walked %s pixels. my paws ache." % num(d["distance"]))
    secs = int(d.get("seconds", 0))
    if secs >= 1800:
        more.append("was on duty for %dh %02dm. no overtime pay." % (secs // 3600, secs % 3600 // 60))
    rng.shuffle(more)
    closer = rng.choice(["goodnight.", "tomorrow i demand more snacks.", "wake me when the treats arrive."])
    full = " ".join([first, verdict, treats] + more[:2] + [closer, "- " + name])
    return full, first + " " + verdict


_ALIVE_ART = {}


def snow_entry(size):
    ent = _ALIVE_ART.get(("snow", size))
    if ent is None:
        k, pad = 4, 3
        c = (size + 2 * pad) * k
        img = Image.new("RGBA", (c, c), (0, 0, 0, 0))
        ImageDraw.Draw(img).ellipse([pad * k, pad * k, c - pad * k, c - pad * k], fill=(255, 255, 255, 245),
                                    outline=(160, 195, 240, 255), width=k)
        ent = _ALIVE_ART[("snow", size)] = Entry(img.resize((size + 2 * pad, size + 2 * pad), Image.LANCZOS))
    return ent


def cake_entries():
    if "cake" not in _ALIVE_ART:
        out = []
        for f in range(3):
            img = Image.new("RGBA", (340, 340), (0, 0, 0, 0))
            d = ImageDraw.Draw(img)
            d.ellipse([20, 270, 320, 325], fill=(235, 235, 240, 255), outline=(150, 150, 160, 255), width=3)
            d.rounded_rectangle([50, 170, 290, 290], radius=14, fill=(245, 165, 190, 255), outline=(180, 95, 125, 255), width=4)
            d.rounded_rectangle([50, 170, 290, 196], radius=12, fill=(255, 255, 255, 255), outline=(200, 200, 210, 255), width=3)
            for x in (75, 120, 165, 215, 260):
                d.ellipse([x - 12, 184, x + 12, 214], fill=(255, 255, 255, 255))
            d.rounded_rectangle([95, 112, 245, 176], radius=12, fill=(255, 205, 215, 255), outline=(180, 95, 125, 255), width=4)
            d.rounded_rectangle([95, 112, 245, 134], radius=10, fill=(255, 255, 255, 255), outline=(200, 200, 210, 255), width=3)
            for x, col in ((130, (90, 170, 255, 255)), (170, (255, 220, 90, 255)), (210, (120, 220, 140, 255))):
                d.rectangle([x - 7, 62, x + 7, 114], fill=col, outline=(90, 90, 110, 255), width=2)
                dx, h = ((-4, 0, 4)[f], (34, 40, 30)[f])
                d.ellipse([x - 10 + dx, 62 - h, x + 10 + dx, 66], fill=(255, 150, 40, 255))
                d.ellipse([x - 5 + dx, 62 - h // 2 - 4, x + 5 + dx, 62], fill=(255, 235, 120, 255))
            for x in (120, 220):
                d.ellipse([x - 9, 104, x + 9, 122], fill=(200, 30, 50, 255), outline=(120, 15, 30, 255), width=2)
            out.append(Entry(img.resize((170, 170), Image.LANCZOS)))
        _ALIVE_ART["cake"] = out
    return _ALIVE_ART["cake"]


class Flake:
    """One falling snowflake: a tiny click-through window."""

    def __init__(self, app, x, y, size, vy, sway):
        self.app, self.x0, self.y, self.vy, self.sway, self.ph = app, x, y, vy, sway, random.uniform(0, 6.28)
        self.ent = snow_entry(size)
        self.r = self.ent.size[0] // 2
        self.win = app.new_window()
        safe_draw(self, self.ent, int(x - self.r), int(y - self.r), 255)

    def step(self, dt):
        self.y += self.vy * dt
        self.ph += dt * 1.3
        self.win.move(int(self.x0 + math.sin(self.ph) * self.sway - self.r), int(self.y - self.r))

    def destroy(self):
        self.win.destroy()


FW_W, FW_H, FW_CX, FW_CY = 380, 600, 190, 200
FW_COLORS = [(255, 90, 90), (255, 200, 60), (120, 200, 255), (180, 120, 255), (120, 255, 160),
             (255, 255, 255), (255, 140, 200)]


class Firework:
    """A rocket that rises and bursts. Drawn each frame into one 380x600 click-through window."""
    LIFE = 2.9

    def __init__(self, app, x, y, now, big=False):
        self.app, self.x, self.y, self.born = app, x, y, now
        c1, c2 = random.choice(FW_COLORS), random.choice(FW_COLORS)
        self.parts = [(random.uniform(0, 6.283), random.uniform(120, 430), c1 if i % 3 else c2)
                      for i in range(95 if big else 70)]
        self.win = app.new_window()

    def step(self, now):
        t = now - self.born
        if t > self.LIFE:
            return False
        img = Image.new("RGBA", (FW_W, FW_H), (0, 0, 0, 0))
        d = ImageDraw.Draw(img)
        if t < 0.9:                                          # the rocket
            p = t / 0.9
            for i in range(7):
                q = max(0.0, p - i * 0.025)
                yy = 560 - 360 * (1 - (1 - q) ** 2)
                r = 4 - i // 3
                d.ellipse([FW_CX - r, yy - r, FW_CX + r, yy + r], fill=(255, 235, 170, int(255 * (1 - i / 7.0))))
        else:                                                # the burst
            tt = t - 0.9
            fade = max(0.0, 1.0 - tt / (self.LIFE - 0.9))
            for ang, spd, col in self.parts:
                for lag, size, shade in ((0.0, 4 if tt < 1.0 else 3 if tt < 1.7 else 2, 1.0), (0.07, 2, 0.5)):
                    q = max(0.0, tt - lag)
                    dist = spd * (1 - math.exp(-2.5 * q)) / 2.5
                    x = FW_CX + math.cos(ang) * dist
                    y = FW_CY + math.sin(ang) * dist + 55 * q * q
                    d.ellipse([x - size, y - size, x + size, y + size], fill=col + (int(255 * shade * fade ** 0.8),))
        safe_draw(self, Entry(img), int(self.x - FW_CX), int(self.y - FW_CY), 255)
        return True

    def destroy(self):
        self.win.destroy()


class Holder:
    """A tiny owner object so safe_draw can switch a window to the Tk fallback if it has to."""

    def __init__(self, app):
        self.app = app
        self.win = app.new_window()


# ================================================================== toys
TOY_KINDS = ("ball", "yarn", "laser")
TOY_SECS = {"ball": 45, "yarn": 45, "laser": 30}
TOY_PHYS = {"ball": (0.75, 0.6), "yarn": (0.35, 2.5)}        # (bounciness, rolling friction)
_TOYS = {}


def toy_entry(kind, step=0):
    """Picture of a toy, rotated in 16 steps (cached)."""
    key = (kind, step)
    if key not in _TOYS:
        S = 128
        im = Image.new("RGBA", (S, S), (0, 0, 0, 0))
        d = ImageDraw.Draw(im)
        if kind == "ball":
            d.ellipse([8, 8, 120, 120], fill=(225, 60, 60, 255), outline=(120, 20, 20, 255), width=6)
            d.arc([-40, 30, 90, 160], 270, 350, fill=(255, 255, 255, 255), width=10)
            d.ellipse([32, 26, 56, 46], fill=(255, 190, 190, 255))
            size = 36
        elif kind == "yarn":
            d.ellipse([10, 10, 118, 118], fill=(150, 90, 200, 255), outline=(80, 40, 120, 255), width=6)
            for o in (-20, 8, 36):
                d.arc([o, 6, o + 110, 122], 110, 250, fill=(215, 175, 245, 255), width=6)
                d.arc([6, o, 122, o + 110], 200, 340, fill=(105, 55, 160, 255), width=6)
            d.line([(100, 100), (116, 112), (126, 104)], fill=(150, 90, 200, 255), width=7)
            size = 40
        else:                                                # laser dot with a soft glow
            for r, a in ((60, 45), (44, 90), (28, 200)):
                d.ellipse([64 - r, 64 - r, 64 + r, 64 + r], fill=(255, 20, 20, a))
            d.ellipse([52, 52, 76, 76], fill=(255, 210, 210, 255))
            size = 24
        im = im.resize((size, size), RESAMPLE)
        if step:
            im = im.rotate(-22.5 * step, resample=BICUBIC)
        _TOYS[key] = Entry(im)
    return _TOYS[key]


class Toy:
    """A ball / yarn (gravity, bouncing, Alt-drag to throw) or a laser dot (follows the cursor)."""

    def __init__(self, app, kind, x, y, now):
        self.app, self.kind, self.x, self.y = app, kind, float(x), float(y)
        self.vx = 0.0 if kind == "laser" else random.uniform(-250, 250)
        self.vy, self.angle, self.grab = 0.0, 0.0, None
        self.end = now + TOY_SECS[kind]
        self.ready = 0.0                                     # earliest time a pet can bat it again
        self.trail = collections.deque(maxlen=8)
        self.shown = None
        self.win = app.new_window()
        self.r = toy_entry(kind).size[0] / 2.0
        self._show()

    def _show(self):
        entry = toy_entry(self.kind, int(self.angle / 22.5) % 16)
        left, top = int(self.x - self.r), int(self.y - self.r)
        if entry is not self.shown:
            safe_draw(self, entry, left, top, 255)
            self.shown = entry
        else:
            self.win.move(left, top)

    def bat(self, pet, now):
        """A pet swats the toy away from itself."""
        side = 1.0 if self.x >= pet.x else -1.0
        power = 1.0 if self.kind == "ball" else 0.65
        self.vx = side * random.uniform(350, 750) * power
        self.vy = -random.uniform(350, 800) * power
        self.ready = now + 0.7

    def step(self, env):
        dt, now = env.dt, env.now
        if self.kind == "laser":
            self.x, self.y = float(env.px), float(env.py)
            self._show()
            return
        if (self.grab is None and env.alt and env.click and env.grab_owner is None
                and math.hypot(env.px - self.x, env.py - self.y) <= self.r + 8):
            self.grab, env.grab_owner = (self.x - env.px, self.y - env.py), self
            self.trail.clear()
        if self.grab is not None:
            if env.down:
                self.x, self.y = env.px + self.grab[0], env.py + self.grab[1]
                self.trail.append((now, self.x, self.y))
                self.end = max(self.end, now + 20)
            else:                                            # let go: throw with the drag speed
                self.grab, env.grab_owner = None, None
                pts = [q for q in self.trail if q[0] >= now - 0.12]
                self.vx = self.vy = 0.0
                if len(pts) >= 2 and pts[-1][0] - pts[0][0] > 0.015:
                    span = pts[-1][0] - pts[0][0]
                    self.vx = max(-2500.0, min(2500.0, (pts[-1][1] - pts[0][1]) / span))
                    self.vy = max(-2500.0, min(2500.0, (pts[-1][2] - pts[0][2]) / span))
        else:
            bounce, friction = TOY_PHYS[self.kind]
            self.vy += 1800.0 * dt
            self.x += self.vx * dt
            self.y += self.vy * dt
            left, right = env.ox + self.r, env.ox + env.sw - self.r
            top, floor = env.oy + self.r, env.oy + env.sh - self.r - 40
            if self.x < left:
                self.x, self.vx = left, abs(self.vx) * 0.8
            elif self.x > right:
                self.x, self.vx = right, -abs(self.vx) * 0.8
            if self.y < top:
                self.y, self.vy = top, abs(self.vy) * bounce
            if self.y >= floor:
                self.y = floor
                self.vy = -self.vy * bounce if self.vy > 150 else 0.0
                self.vx *= math.exp(-friction * dt)
            self.angle = (self.angle + math.degrees(self.vx / self.r) * dt) % 360.0
        self._show()

    def destroy(self):
        self.win.destroy()


# ================================================================== friendships
FRIEND_LEVELS = ((0, "Strangers"), (20, "Acquaintances"), (60, "Friends"),
                 (150, "Good friends"), (350, "Best friends"))
FRIEND_STATES = ("follow", "idle", "wander", "sleep", "peek")


def friend_level(points):
    return max(i for i, (need, _n) in enumerate(FRIEND_LEVELS) if points >= need)


class Activity:
    def __init__(self, kind, a, b, now):
        self.kind, self.a, self.b = kind, a, b
        self.end = now + (random.uniform(10, 16) if kind == "play" else random.uniform(25, 50))
        self.chaser, self.runner = a, b
        self.spot, self.swap_at, self.earn_at = None, now + 0.8, now + 3.0
        self.centre = ((a.x + b.x) / 2.0, (a.y + b.y) / 2.0)

    def target(self, pet, env):
        """Where this pet wants to be: (x, y, pixels per second)."""
        if self.kind == "nap":                       # side by side around the meeting point
            gap = (self.a.w + self.b.w) * 0.28
            side = -gap if pet is self.a else gap
            return self.centre[0] + side, self.centre[1], 110.0
        if pet is self.chaser:
            return self.runner.x, self.runner.y, 270.0
        if self.spot is None or math.hypot(self.spot[0] - pet.x, self.spot[1] - pet.y) < 30:
            self.spot = (random.uniform(env.ox + 80, env.ox + max(81, env.sw - 80)),
                         random.uniform(env.oy + 80, env.oy + max(81, env.sh - 120)))
        return self.spot[0], self.spot[1], 220.0


class Social:
    """Pairs up pets to play or nap, and remembers how close they are."""

    def __init__(self, app):
        self.app, self.points, self.cool, self.next = app, {}, {}, 0.0

    @staticmethod
    def key(a, b):
        return tuple(sorted((a, b)))

    def rename(self, old, new):
        for k in [k for k in self.points if old in k]:
            pts = self.points.pop(k)
            nk = self.key(*[new if n == old else n for n in k])
            self.points[nk] = max(pts, self.points.get(nk, 0.0))

    def load(self, rows):
        for row in rows if isinstance(rows, list) else []:
            try:
                a, b, pts = row
                self.points[self.key(str(a), str(b))] = max(0.0, min(1000.0, float(pts)))
            except (TypeError, ValueError):
                pass

    def dump(self):
        return [[a, b, round(p, 1)] for (a, b), p in self.points.items()]

    def add(self, a, b, n):
        k = self.key(a.cfg["name"], b.cfg["name"])
        old = self.points.get(k, 0.0)
        new = self.points[k] = min(1000.0, old + n)
        if friend_level(new) > friend_level(old):
            a.say("%s with %s!" % (FRIEND_LEVELS[friend_level(new)][1], b.cfg["name"]), 5, force=True)
            a.love_until = b.love_until = a.now + 4.0
            play("whee", a)
            self.app.save_soon()

    def stop(self, act, now):
        for p in (act.a, act.b):
            if p.act is act:
                p.act = None
        level = friend_level(self.points.get(self.key(act.a.cfg["name"], act.b.cfg["name"]), 0.0))
        self.cool[self.key(act.a.cfg["name"], act.b.cfg["name"])] = now + 40 - 6 * level
        self.app.save_soon()

    def free(self, p, env):
        return (p in env.pets and p.on_screen and p.cfg["visible"] and p.cfg["friends_on"]
                and p.cfg["follow"] == CURSOR and p.state in FRIEND_STATES + ("play", "nap")
                and p.grab is None and p.thrown is None and not p.dock and p.now >= p.sit_until)

    def tick(self, env, blocked):
        now = env.now
        if env.paused:
            return
        blocked = blocked or env.hidden or bool(env.toys) or bool(env.treats)
        for act in {p.act for p in env.pets if p.act}:
            a, b = act.a, act.b
            if (blocked or env.cursor_idle < 1.0 or now >= act.end
                    or not (self.free(a, env) and self.free(b, env))):
                self.stop(act, now)
                continue
            if act.kind == "play":
                if now >= act.swap_at and math.hypot(a.x - b.x, a.y - b.y) < 0.35 * (a.w + b.w):
                    act.chaser, act.runner = act.runner, act.chaser          # tag!
                    act.swap_at, act.spot = now + 1.5, None
                    act.chaser.start_react(now, "hop")
                    a.love_until = b.love_until = now + 1.0
                    play("boing", act.chaser)
                    self.add(a, b, 3)
            elif a.asleep and b.asleep and now >= act.earn_at:
                act.earn_at = now + 3.0
                self.add(a, b, 1)
        if blocked or env.cursor_idle < 6.0 or now < self.next:
            return
        self.next = now + 2.0
        ready = [p for p in env.pets if p.act is None and self.free(p, env)]
        pairs = [(a, b) for i, a in enumerate(ready) for b in ready[i + 1:]
                 if now >= self.cool.get(self.key(a.cfg["name"], b.cfg["name"]), 0.0)]
        if not pairs:
            return
        a, b = random.choice(pairs)
        tired = a.state == "sleep" or b.state == "sleep"
        kind = "nap" if tired or random.random() < 0.25 else "play"
        a.act = b.act = Activity(kind, a, b, now)
        a.friend, b.friend = b.cfg["name"], a.cfg["name"]
        a.ev_cool.pop(kind, None)
        a.say_ev(kind)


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
        self.pet_cool, self.hover_on, self.hover_ok = 0.0, False, False   # petting cooldown / cursor-entered tracking
        self.ang, self.bt, self.walk_ang = 0.0, 0.0, 0.0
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
        self.dock, self.nap, self.asleep = None, False, False
        self.ledge, self.stand_hwnd = None, None             # walking a ledge / window it is standing on
        self.grab_win = None                                 # the window in use when the pet was picked up
        self.stride, self.pawside, self._pawcol = 0.0, 1, None
        self.sit_until = self.dance_until = self.love_until = 0.0
        self.eat_until = self.happy_until = 0.0            # short poses after a treat / being petted
        self.mood_was, self.mood_t0, self.clean_view = None, 0.0, None
        self.burst, self.clicks = None, collections.deque(maxlen=6)
        self.pz, self.pounce_cool = None, 0.0
        self.act, self.friend = None, ""
        self.fun = None                                      # gift run / hide and seek / fishing
        self.dance_i, self.env = 0, None
        self.bubble, self.bwin, self.ev_cool = None, None, {}
        self.say_snd, self.say_snd_end = False, 0.0      # a speech sound is tied to the bubble
        self.hist = collections.deque(maxlen=64)
        self.shown_entry, self.shown_alpha, self.on_screen = None, -1, False
        self.last_entry, self.last_raise = None, 0.0
        # Stay mode: being dragged / mouse pressed on it, "that was a click", next chat time, window catches clicks
        self.sdrag = self.spress = None
        self.stay_click, self.stay_next, self.stay_keep = False, 0.0, False
        self.stay_was, self.solid = cfg["stay_on"], False
        if cfg["stay_on"] and cfg["stay_set"]:                 # start where it was left last time
            self.x, self.y = float(cfg["stay_x"]), float(cfg["stay_y"])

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

    def reappear(self, px, py):
        """The pet was just switched back on: start next to the cursor with a clean slate,
        instead of wherever it was frozen (and without stale window / dock / throw state)."""
        c = self.cfg
        self.x, self.y = float(px + c["off_x"]), float(py + c["off_y"])
        self.vx = self.vy = 0.0
        self.moving, self.still_t = False, 0.0
        self.state = "follow"
        self.grab = self.thrown = self.dock = self.ledge = self.stand_hwnd = None
        self.react = self.pz = self.ftarget = self.wtarget = self.bubble = self.burst = None
        self.hist.clear()
        self.sdrag = self.spress = None
        if c["stay_on"] and c["stay_set"]:
            self.x, self.y = float(c["stay_x"]), float(c["stay_y"])
        self.shown_entry = None

    # ---- helpers
    def hit(self, px, py, margin=10):
        return abs(px - self.x) <= self.w / 2 + margin and abs(py - self.y) <= self.h / 2 + margin

    # ---- Stay mode: the pet stands still, you drag it around and pet it
    def stay_place(self, x, y):
        """Remember this spot as the place the pet stands."""
        c = self.cfg
        c["stay_x"], c["stay_y"], c["stay_set"] = int(round(x)), int(round(y)), True
        self.stay_keep = True
        self.app.save_soon()

    def stay_home(self, env):
        """Where the pet stands (kept on screen). The first time: wherever it is right now."""
        c = self.cfg
        if not c["stay_set"]:
            self.stay_place(self.x, self.y)
        m = 16
        return (max(env.ox + m, min(env.ox + env.sw - m, float(c["stay_x"]))),
                max(env.oy + m, min(env.oy + env.sh - m, float(c["stay_y"]))))

    def stay_solid(self, on):
        """Make the pet window catch clicks (Windows) so they don't reach the window underneath."""
        if on != self.solid and IS_WIN and isinstance(self.win, LayeredWindow):
            self.solid = on
            set_solid(self.win.hwnd, on)

    def stay_gap(self):
        c = self.cfg
        lo, hi = sorted((c["stay_chat_min"], c["stay_chat_max"]))
        return random.uniform(lo, hi)

    def stay_talk(self, force=False):
        """Say one of the pet's chatter lines in a speech bubble."""
        c = self.cfg
        if not c["stay_lines"]:
            return
        text = random.choice(c["stay_lines"])
        self.say(text, max(2.2, min(8.0, 1.4 + 0.07 * len(text))), force=force)
        if c["stay_chat_snd"] and (c["speech"] or force):
            play("squeak", self)

    def start_react(self, now, effect=None, why="event"):
        """Start a reaction move. `why` (pet / fast / trick / event) is checked against the Reactions tab."""
        c = self.cfg
        if self.react is not None or not c["rx_anim"] or not c.get("rx_%s_move" % why, True):
            return
        e = effect or c["react_effect"]
        off = c["rx_off"]
        if e == "random" or (e in off and e == c["react_effect"] and effect is None):
            e = random.choice([x for x in EFFECTS if x not in off] or [None])
        elif e in off:                                   # a move that was asked for by name but is switched off
            e = None
        if e:
            self.react = (e, now, REACT_DUR[e])

    def show_fx(self, kind, secs=2.0):
        """Show a particle effect for a moment."""
        if kind:
            self.burst = (kind, self.now + secs)

    def perch_drop(self, env):
        """Let go on a window's top edge: stay at that spot. Let go elsewhere: forget the spot."""
        if not (self.cfg["perch_on"] or env.focus_perch):
            return False
        feet = self.y + self.h / 2.0 - 6
        reach = max(40.0, 0.35 * self.h)
        for win in (self.grab_win, env.winrect):
            if not win or win[1] - env.oy <= self.h + 4:
                continue
            left, top, right = win[0], win[1], win[2]
            if left <= self.x <= right and abs(feet - top) <= reach:
                self.pfx = (self.x - left) / float(right - left)
                self.cfg["perch_pos"] = int(round(self.pfx * 1000))
                self.app.save_soon()
                return True
        if self.cfg["perch_pos"] >= 0:
            self.cfg["perch_pos"], self.pfx = -1, None
            self.app.save_soon()
        return False

    def bump(self, key, n=1):
        if self.env is not None and self.env.stat:
            self.env.stat(key, n)

    def trick(self, name):
        now = self.now
        if name == "roll":
            self.react = None
            self.start_react(now, "spin", "trick")
            if self.cfg["rx_trick_fx"]:
                self.show_fx("stars", 1.5)
        elif name == "dance":
            self.dance_until, self.dance_i = now + 3.5, 0
            if self.cfg["rx_trick_fx"]:
                self.show_fx("confetti", 3.5)
        elif name == "sit":
            self.sit_until = now + 8.0
        elif name == "speak":
            pass
        self.ev_cool.pop("trick", None)
        self.say_ev("trick")
        self.bump("tricks")
        play("squeak")

    def end_say_sound(self):
        """The bubble is gone (or replaced): cut the speech sound if it is still playing."""
        if self.say_snd:
            self.say_snd = False
            if time.perf_counter() < self.say_snd_end:
                stop_sound()

    def say(self, text, secs=2.5, force=False, snd=None):
        if self.cfg["speech"] or force:
            opts = [t.strip() for t in text.split("|") if t.strip()]
            if opts:
                self.end_say_sound()                  # a new bubble replaces the old one (and its sound)
                self.bubble = (random.choice(opts).replace("{name}", self.cfg["name"]), self.now + secs)
                if snd:
                    n = play_say_sound(snd, secs)
                    if n:
                        self.say_snd, self.say_snd_end = True, time.perf_counter() + n

    def say_ev(self, key):
        """Say the (user-editable) line for an event, e.g. 'petted'."""
        if not self.cfg["speech"] or self.now < self.ev_cool.get(key, 0.0):
            return
        if self.env is not None and self.env.quiet:        # focus session: no chatter
            return
        text = self.cfg["says"].get(key, DEFAULT_SAYS.get(key, ""))
        if not text.strip():
            return
        self.ev_cool[key] = self.now + EV_COOL.get(key, 6)
        snd = say_sound_wav(self, key)              # the user's own sound for this line, if any
        if key in VOICE_KINDS and not snd:
            play(key, self)
            # hold off the generic squeak that often follows, so this sound is heard
            _BUSY_UNTIL[0] = max(_BUSY_UNTIL[0], time.perf_counter() + 0.3)
        text = text.replace("{friend}", self.friend or "friend")
        self.say(text, max(1.8, min(8.0, 1.2 + 0.06 * len(text))), snd=snd)

    def say_score(self, key, n):
        """Say an editable line with a score on the end, e.g. 'Got me! (3)'."""
        text = self.cfg["says"].get(key, DEFAULT_SAYS.get(key, ""))
        opts = [t.strip() for t in text.split("|") if t.strip()]
        self.say(((random.choice(opts) if opts else "") + " (%d)" % n).strip(), 1.3, force=True)

    def on_petted(self):
        self.happy_until = self.now + 1.5
        if self.cfg["needs_on"]:
            self.joy = min(100.0, self.joy + 18)
        self.say_ev("petted")
        fx = self.cfg["pet_fx"]
        if not self.cfg["rx_pet_fx"]:
            pass
        elif fx == "random":
            self.show_fx(random.choice([v for v in PET_FX.values() if v]))
        else:
            self.show_fx(PET_FX.get(fx))
        self.bump("petted")
        play("squeak")

    def on_fed(self):
        self.eat_until = self.now + 1.6
        self.food = min(100.0, self.food + 35)
        self.joy = min(100.0, self.joy + 10)
        self.say_ev("fed")
        self.show_fx("sparkle")
        self.bump("treats")
        play("munch")

    def pick_hat(self, lib):
        """The library hat this pet wears right now (or None)."""
        c = self.cfg
        sel = c["hat"]
        if sel == "none":
            return None
        lib = [h for h in lib if item_slot(h) == "hat"]
        if sel != "auto":
            return next((h for h in lib if h["name"] == sel), None)
        tm, kind = time.localtime(), None
        if c["night_hat"] and c["night_on"] and self.is_night(c):
            kind = "night"
        elif c["season_hat"] and tm.tm_mon == 12:
            kind = "santa"
        elif c["season_hat"] and tm.tm_mon == 10 and tm.tm_mday >= 24:
            kind = "witch"
        return next((h for h in lib if h["kind"] == kind), None) if kind else None

    def pick_acc(self, lib, slot):
        """The library item this pet wears in an accessory slot (glasses, scarf, cape, collar), or None."""
        name = self.cfg["acc"].get(slot)
        if not name:
            return None
        return next((h for h in lib if h["name"] == name and item_slot(h) == slot), None)

    def outfit(self, lib, now):
        """Everything this pet wears: (hat, accessories, cache key) - ready for build_entry."""
        c = self.cfg
        hat, acc, keys = None, [], []
        ho = self.pick_hat(lib)
        hs = hat_sprite(ho) if ho else None
        if hs is not None:
            hi = hat_frame(hs, now)
            adj = tuple(c["hat_adj"].get(ho["name"], HAT_DEFAULT_ADJ))
            hat = (hs, hi, adj)
            keys.append(("hat", hs.path, hi, adj))
        for slot in ACC_SLOTS:
            io = self.pick_acc(lib, slot)
            sp = hat_sprite(io) if io else None
            if sp is not None:
                ii = hat_frame(sp, now)
                adj = tuple(c["hat_adj"].get(io["name"], HAT_DEFAULT_ADJ))
                acc.append((slot, (sp, ii, adj)))
                keys.append((slot, sp.path, ii, adj))
        return hat, acc, tuple(keys)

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
        if env.floor_at:                           # land on top of the taskbar
            floor = env.floor_at(self.x, self.y)[0] - hh + 6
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
            self.start_react(self.now, "dizzy")
            self.show_fx("stars", 2.0)
            self.say_ev("landed")
        else:
            self.thrown = [vx, vy]

    def _drop(self):
        """The ground vanished: tumble down to the taskbar."""
        self.stand_hwnd, self.dock, self.ledge = None, None, None
        self.react = None
        self.thrown = [random.uniform(-80.0, 80.0), 0.0]
        self.say_ev("fell")

    def paw_color(self):
        """Paw prints are a darkened version of the sprite's average colour."""
        c = self.cfg
        sp = self.sprites.get("main")
        tint = tint_of(c)
        key = (sp.path if sp else "", tint)
        if self._pawcol and self._pawcol[0] == key:
            return self._pawcol[1]
        col = (64, 48, 40)
        try:
            im = sp.frames[0].copy()
            im.thumbnail((32, 32))
            if tint:
                im = tint_frame(im, *tint)
            mask = im.getchannel("A").point(lambda a: 255 if a > 128 else 0)
            mean = ImageStat.Stat(im.convert("RGB"), mask=mask).mean
            col = tuple(int(min(240, v * 0.5)) // 16 * 16 for v in mean)
        except Exception:
            pass
        self._pawcol = (key, col)
        return col

    def _pick_ledge(self, env, avoid=None):
        """Choose somewhere to walk: the top of the taskbar, or the top edge of the active window."""
        c = self.cfg
        opts = []
        if avoid != "task":
            opts.append(("task", None))
        if c["ledge_win"] and avoid != "win" and env.winrect and env.winhwnd and env.winrect[1] - env.oy > self.h + 4:
            opts += [("win", env.winhwnd)] * 2               # windows are more fun than the taskbar
        if not opts:
            return None
        kind, hwnd = random.choice(opts)
        return {"kind": kind, "hwnd": hwnd, "dx": None, "tx": None, "hop": None,
                "wait": env.now + random.uniform(1.0, 3.0), "switch": env.now + random.uniform(25.0, 50.0)}

    def _ledge_surface(self, env, ln):
        """(left, right, top) of the ledge being walked, or None when it has gone."""
        if ln["kind"] == "task":
            fl, l, r = env.floor_at(self.x, self.y) if env.floor_at else (env.oy + env.sh - 40, env.ox, env.ox + env.sw)
            return l, r, fl
        rc = env.rect_of(ln["hwnd"]) if env.rect_of else None
        if rc is None or rc == "min":
            return None
        return rc[0], rc[2], rc[1]

    def _ledge_move(self, env, dt):
        """Stroll along the taskbar / a window's top edge, pause now and then, hop to another ledge."""
        now, c = env.now, self.cfg
        ln = self.ledge
        if ln is None:
            ln = self.ledge = self._pick_ledge(env)
            if ln is None:                                   # nothing to stand on: just hang around the cursor
                self._smooth(env.px + c["off_x"], env.py + c["off_y"], dt)
                return
        surf = self._ledge_surface(env, ln)
        if surf is None:                                     # its window is gone
            self._drop()
            return
        l, r, top = surf
        m = max(30.0, 0.4 * self.w)
        lo, hi = m, max(m + 1.0, (r - l) - m)
        y_on = top - self.h / 2.0 + 6
        self.stand_hwnd = ln["hwnd"] if ln["kind"] == "win" else None
        if ln["dx"] is None:                                 # arriving: hop up (or down) onto it
            tx = max(l + lo, min(l + hi, self.x))
            dist = math.hypot(tx - self.x, y_on - self.y)
            ln["hop"] = {"x0": self.x, "y0": self.y, "t0": now, "tx": tx - l,
                         "dur": max(0.3, min(1.1, dist / 650.0)), "arc": min(120.0, 0.3 * dist)}
            ln["dx"] = tx - l
        hp = ln["hop"]
        if hp is not None:
            t = min(1.0, (now - hp["t0"]) / hp["dur"])
            tx = l + max(lo, min(hi, hp["tx"]))
            self.x = hp["x0"] + (tx - hp["x0"]) * t
            self.y = hp["y0"] + (y_on - hp["y0"]) * t - 4.0 * hp["arc"] * t * (1.0 - t)
            if t >= 1.0:
                ln["hop"], ln["dx"] = None, tx - l
            return
        dx = max(lo, min(hi, ln["dx"]))
        if ln["tx"] is None:
            if now >= ln["wait"]:
                if now >= ln["switch"]:
                    other = self._pick_ledge(env, avoid=ln["kind"])
                    if other is not None:
                        self.ledge = other
                        return
                    ln["switch"] = now + 30.0
                ln["tx"] = random.uniform(lo, hi)
        else:
            step = (36.0 + c["speed"] * 1.0) * dt
            d = ln["tx"] - dx
            if abs(d) <= step:
                dx, ln["tx"] = ln["tx"], None
                ln["wait"] = now + random.uniform(1.5, 5.0)
            else:
                dx += math.copysign(step, d)
        ln["dx"] = dx
        self.x, self.y = l + dx, y_on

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
        if self.cfg["flock_on"]:                    # flock: the first flock pet leads, the rest stay near it
            lead = next((o for o in env.pets if o.cfg["flock_on"] and o.cfg["visible"]), None)
            if lead is not None and lead is not self:
                k = sum(map(ord, self.cfg["name"]))
                ang, rad = math.radians(k % 360), 60 + (k % 5) * 14
                self._smooth(lead.x + math.cos(ang) * rad, lead.y + math.sin(ang) * rad, dt)
                return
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
        env, now = self.env, self.now
        if st == "held" and "held" in s:
            return "held", mir
        if st == "thrown" and "thrown" in s:
            return "thrown", mir
        if self.react and self.react[0] == "dizzy" and "dizzy" in s:
            return "dizzy", mir
        if now < self.eat_until and "eat" in s:
            return "eat", mir
        if now < self.happy_until and "happy" in s:
            return "happy", mir
        if (self.react or st in ("held", "thrown")) and "react" in s:
            return "react", mir
        if self.asleep and "sleep" in s:
            return "sleep", mir
        for pose, on in (("flee", st == "flee"), ("pounce", st == "pounce"), ("alarm", st == "alarm"),
                         ("dance", now < self.dance_until), ("sit", st == "sit" or now < self.sit_until),
                         ("round", getattr(self, "fat", 0) >= 7),
                         ("hot", bool(env and env.cpu_hot)), ("music", bool(env and env.music)),
                         ("excited", bool(env and env.excited)), ("play", st in ("play", "toy")),
                         ("sleepy", bool(env and env.low_batt) or self.mood() == "sleepy")):
            if on and pose in s:
                return pose, mir
        if not self.moving and self.mood() in ("hungry", "sad") and self.mood() in s:
            return self.mood(), mir
        if (self.now < self.fidget_until and "fidget" in s and not self.moving
                and st in ("idle", "perch", "dock", "ledge", "stay")):
            return "fidget", mir
        if "idle" in s and not self.moving and st in ("idle", "wander", "perch", "peek", "dock", "sit", "play", "nap", "toy", "ledge", "fun", "stay"):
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
        self.end_say_sound()
        self.win.show(False)
        for g in self.ghosts:
            g.show(False)
        if self.bwin:
            self.bwin.show(False)
        self.on_screen, self.shown_entry = False, None

    def _sync_ghosts(self):
        n = self.cfg["trail"] if isinstance(self.win, LayeredWindow) and self.fun is None else 0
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
        VOICE[0] = self                      # sounds made during this update use this pet's own voice
        try:
            self._update(env)
        finally:
            VOICE[0] = None

    def _update(self, env):
        c, dt, now = self.cfg, env.dt, env.now
        self.now, self.env = now, env
        if not c["visible"] or env.hidden:
            if self.on_screen:
                self._hide()
            self.grab = self.sdrag = self.spress = None
            return
        if env.paused and self.on_screen:      # frozen in place, still visible
            if self.clean_view:                # ...but without an effect stuck on it
                frame, q, shadow, hat, mirror, acc, cx, cy = self.clean_view
                self.clean_view = None
                entry = build_entry(frame, q, shadow, -1, None, hat, mirror, acc)
                safe_draw(self, entry, int(round(cx - entry.size[0] / 2.0)),
                          int(round(cy - entry.size[1] / 2.0)), int(255 * c["opacity"] / 100.0))
                self.last_entry, self.shown_entry = entry, None
            self.bubble = self.burst = None
            self.end_say_sound()
            if self.bwin and self.bwin.shown:
                self.bwin.show(False)
            return

        leader = None
        if c["follow"] != CURSOR:
            leader = env.by_name.get(c["follow"])
            if leader is self or (leader is not None and not leader.cfg["visible"]):
                leader = None                      # a disabled leader is frozen: follow the cursor instead
        ci = env.cursor_idle if leader is None else leader.still_t


        # ---- Stay mode: press and drag the pet to move it, a plain click pets it
        stay = c["stay_on"]
        if stay != self.stay_was:                            # just switched on or off
            self.stay_was, self.stay_next = stay, 0.0
            if stay and not self.stay_keep:
                c["stay_set"] = False                        # it stays right where it is now
            if not stay:
                self.sdrag = self.spress = None
                if env.grab_owner is self:
                    env.grab_owner = None
            self.stay_keep = False
        self.stay_click = False
        if (stay and c["stay_drag"] and self.grab is None and self.thrown is None and not env.game_catch
                and not (self.fun and self.fun.secret)):
            if self.sdrag is None:
                if self.spress is None:
                    if env.click and not env.alt and env.grab_owner is None and self.hit(env.px, env.py, 0):
                        self.spress = (env.px, env.py)
                elif not env.down:                           # let go without moving: that was a click
                    self.spress = None
                    self.stay_click = True
                elif (math.hypot(env.px - self.spress[0], env.py - self.spress[1]) > 6
                      and env.grab_owner is None):           # moved a little: now it is a drag
                    self.sdrag = (self.x - self.spress[0], self.y - self.spress[1])
                    self.spress = None
                    env.grab_owner = self
                    self.react = None
                    self.gh.clear()
                    self.say_ev("grabbed")
            elif env.down:
                self.x = max(env.ox, min(env.ox + env.sw, env.px + self.sdrag[0]))
                self.y = max(env.oy, min(env.oy + env.sh, env.py + self.sdrag[1]))
                self.gh.append((now, self.x, self.y))
            else:                                            # let go: it stays right here
                self.sdrag = None
                if env.grab_owner is self:
                    env.grab_owner = None
                vx = vy = 0.0
                if c["stay_fling"]:
                    pts = [q for q in self.gh if q[0] >= now - 0.12]
                    if len(pts) >= 2 and pts[-1][0] - pts[0][0] > 0.015:
                        span = pts[-1][0] - pts[0][0]
                        vx, vy = (pts[-1][1] - pts[0][1]) / span, (pts[-1][2] - pts[0][2]) / span
                    sp = math.hypot(vx, vy)
                    if sp > 3500:
                        vx, vy = vx * 3500 / sp, vy * 3500 / sp
                if c["stay_fling"] and math.hypot(vx, vy) > 600:
                    self.thrown = [vx, vy]                   # it flies, then stays where it lands
                    self.bump("throws")
                    self.say_ev("thrown")
                    play("whee")
                else:
                    self.stay_place(self.x, self.y)
                    self.start_react(now, "hop")
                    self.say_ev("stay_drop")
                    play("squeak")
        elif self.sdrag is not None or self.spress is not None:
            self.sdrag = self.spress = None
            if env.grab_owner is self:
                env.grab_owner = None
        clk = self.stay_click if (stay and c["stay_drag"]) else env.click     # what counts as "clicked it"

        # ---- grab & throw: hold Alt and drag the pet, let go to throw it
        if c["throw"] and not stay:
            if (self.grab is None and self.thrown is None and env.alt and env.click
                    and not (self.fun and self.fun.secret)
                    and env.grab_owner is None and self.hit(env.px, env.py, 0)):
                self.grab = (self.x - env.px, self.y - env.py)
                self.dock = None                     # picking it up undocks it
                self.say_ev("grabbed")
                self.grab_win = env.winrect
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
                    perched = self.perch_drop(env)
                    dk = env.find_dock(self.x, self.y, self.h) if env.find_dock and not perched else None
                    if dk:                           # dropped onto a window's title bar: dock there
                        self.dock = {"hwnd": dk[0], "fx": dk[1], "next": now + random.uniform(8, 16)}
                        self.react = None
                        self.start_react(now, "hop")
                        self.say_ev("docked")
                        self.bump("docks")
                        play("squeak")
                    vx = vy = 0.0
                    pts = [q for q in self.gh if q[0] >= now - 0.12]
                    if len(pts) >= 2 and pts[-1][0] - pts[0][0] > 0.015:
                        span = pts[-1][0] - pts[0][0]
                        vx, vy = (pts[-1][1] - pts[0][1]) / span, (pts[-1][2] - pts[0][2]) / span
                    sp = math.hypot(vx, vy)
                    if sp > 3500:
                        vx, vy = vx * 3500 / sp, vy * 3500 / sp
                    if self.dock or perched:
                        sp = 0.0
                    else:
                        self.thrown = [vx, vy]
                        self.bump("throws")
                    if sp > 600:
                        self.say_ev("thrown")
                        play("whee")
        elif self.grab is not None or (self.thrown is not None and not stay):
            self.grab = self.thrown = None
            if env.grab_owner is self:
                env.grab_owner = None

        # ---- the window it stands on is closed / minimised: fall!
        if self.stand_hwnd and self.grab is None and self.thrown is None and env.rect_of:
            r = env.rect_of(self.stand_hwnd)
            if r is None or (r == "min" and not self.dock):
                self._drop()

        # ---- needs & mood
        self.slow = 1.0
        if c["needs_on"]:
            self.energy = max(0.0, min(100.0, self.energy + (2.0 if self.asleep else -0.03) * dt))
            self.food = max(0.0, self.food - 0.07 * dt)
            self.joy = max(0.0, self.joy - 0.04 * dt)
            if self.food < 20 and now > self.hungry_say:
                self.hungry_say = now + 45
                self.say_ev("hungry")
            if now - self.nsync > 2:
                self.nsync = now
                c["n_food"], c["n_joy"], c["n_energy"] = int(self.food), int(self.joy), int(self.energy)
            if self.joy < 20:
                self.slow = 0.5                      # sulking
        if env.low_batt:
            self.slow = 0.5                          # laptop is running out of juice

        # ---- state
        treat = None
        if c["treats"] and env.treats:
            treat = min(env.treats, key=lambda t: (t.x - self.x) ** 2 + (t.y - self.y) ** 2)
        flee_from = None
        if stay:                                    # a Stay pet doesn't walk off (it may still run errands)
            self.dock = self.ftarget = self.pz = None
        if c["flee"] and not stay and self.ftarget is None and self.grab is None and self.thrown is None:
            for o in env.pets:                      # game of tag: run from pets chasing me
                if o is self or not o.cfg["visible"] or o.cfg["follow"] != c["name"]:
                    continue
                if math.hypot(o.x - self.x, o.y - self.y) < 90 + 0.5 * max(self.w, self.h, o.w, o.h):
                    flee_from = o
                    break
        if (flee_from is None and env.game_catch and not stay and self.ftarget is None and self.grab is None
                and self.thrown is None and math.hypot(env.px - self.x, env.py - self.y) < 190 + 0.5 * max(self.w, self.h)):
            flee_from = Pt(env.px, env.py)               # catch game: run from the cursor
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
            self.say_ev("flee")
        toy = None
        if c["toys"] and env.toys and not env.game_catch:
            toy = min(env.toys, key=lambda t: (t.x - self.x) ** 2 + (t.y - self.y) ** 2)
        perch = None
        if (c["perch_on"] or env.focus_perch) and env.winrect and env.winrect[1] - env.oy > self.h + 4:
            perch = env.winrect
        drect = None
        if self.dock:                               # docked to a specific window
            drect = env.rect_of(self.dock["hwnd"]) if env.rect_of else None
            if drect is None:                       # that window was closed
                self.dock = None
        night = c["night_on"] and self.is_night(c)
        tired = c["needs_on"] and self.energy < 8 and ci >= 3
        sleep_limit = min(c["sleep_after"], 6) if night else c["sleep_after"]
        sleepy = tired or ((c["sleep_on"] or night) and ci >= sleep_limit)
        if env.music or env.excited:                 # too much fun to doze off...
            sleepy = tired
        if env.low_batt and ci >= 5 and not env.excited:      # ...unless the battery is low
            sleepy = True
        busy = env.music or env.excited
        always = perch is not None and (c["perch_always"] or env.focus_perch or c["perch_pos"] >= 0)
        if self.pz is not None and self.pz["phase"] != "dash" and ci < 1.0:
            self.pz, self.pounce_cool = None, now + 8        # cursor moved: forget the stalk
        if (self.pz is None and self.fun is None and c["pounce_on"] and not stay and leader is None and not env.focus_perch and not busy
                and ci >= c["pounce_after"] and now >= self.pounce_cool and not sleepy
                and self.grab is None and self.thrown is None and not self.dock
                and treat is None and self.ftarget is None and now >= self.sit_until):
            a = random.uniform(0.0, 2 * math.pi)
            bx = max(env.ox + 40, min(env.ox + env.sw - 40, env.px + math.cos(a) * 260))
            by = max(env.oy + 40, min(env.oy + env.sh - 40, env.py + math.sin(a) * 260))
            self.pz = {"phase": "back", "to": (bx, by), "t": now}
        if self.grab is not None or self.sdrag is not None:
            st = "held"
        elif self.thrown is not None:
            st = "thrown"
        elif getattr(self, "alarm", False):
            st = "alarm"
        elif self.fun is not None:
            st = "fun"
        elif stay and not (treat and c["stay_eat"]):
            st = "sleep" if sleepy else "stay"
        elif self.dock:
            st = "dock"
        elif now < self.sit_until:
            st = "sit"
        elif treat:
            st = "treat"
        elif toy:
            st = "toy"
        elif self.ftarget is not None:
            st = "flee"
        elif self.pz is not None:
            st = "pounce"
        elif self.act is not None:
            st = self.act.kind
        elif always:
            st = "perch"
        elif sleepy:
            st = "sleep"
        elif perch and ci >= c["perch_after"]:
            st = "perch"
        elif c["ledge_on"] and ci >= c["ledge_after"] and not busy:
            st = "ledge"
        elif c["peek_on"] and ci >= c["peek_after"] and not busy:
            st = "peek"
        elif (c["wander_on"] or c["flock_on"]) and ci >= c["wander_after"] and not busy:
            st = "wander"
        elif c["idle_on"] and ci >= c["idle_after"]:
            st = "idle"
        else:
            st = "follow"
        self.nap = sleepy and st in ("dock", "perch")
        if st == "nap":                              # asleep once it has reached its spot
            tx, ty, _v = self.act.target(self, env)
            self.nap = math.hypot(tx - self.x, ty - self.y) < 6
        self.asleep = st == "sleep" or self.nap
        if st != self.state:
            old = self.state
            self.state, self.wtarget, self.pfx, self.pk = st, None, None, None
            if old == "ledge":
                self.ledge = None
            if stay and old in ("held", "thrown") and st in ("stay", "sleep"):
                self.stay_place(self.x, self.y)          # picked up and put down (or thrown): it lives here now
            if old == "pounce" and self.pz is not None:      # interrupted (grabbed, treat, ...)
                self.pz, self.pounce_cool = None, now + 15
            if st == "sleep":
                self.say_ev("sleep")
            elif old == "sleep" and st != "nap":
                self.say_ev("wake")
                self.show_fx("bang", 1.3)
            elif st == "treat":
                self.say_ev("treat")
            elif st == "toy":
                self.say_ev("toy")
            elif st == "perch":
                self.say_ev("perch")
            elif st == "peek":
                self.say_ev("peek")

        # ---- little idle fidgets (own sprite if set, otherwise a tiny hop/shake)
        if st in ("idle", "perch", "dock", "ledge", "stay") and c["fidget_on"] and not self.moving and not self.asleep and not busy:
            if not self.next_fidget:
                self.next_fidget = now + random.uniform(6, 16)
            elif now >= self.next_fidget:
                self.next_fidget = now + random.uniform(10, 24)
                fs = self.sprites.get("fidget")
                if fs:
                    self.fidget_until = now + max(1.5, min(8.0, sum(fs.durs) / 1000.0 * 100.0 / c["anim"]))
                elif self.react is None:
                    self.start_react(now, random.choice(("hop", "shake")))
        elif st not in ("idle", "perch", "dock", "ledge", "stay"):
            self.next_fidget = 0.0

        # ---- Stay mode extras: catch clicks, and chat every so often
        self.stay_solid(bool(stay and c["stay_solid"]))
        if st == "stay" and c["stay_chat"] and c["speech"] and c["stay_lines"] and not env.quiet:
            if self.stay_next == 0.0:
                self.stay_next = now + self.stay_gap()
            elif now >= self.stay_next:
                if self.bubble and now < self.bubble[1]:
                    self.stay_next = now + 4.0           # still talking: try again in a moment
                else:
                    self.stay_next = now + self.stay_gap()
                    self.stay_talk()
        else:
            self.stay_next = 0.0

        # ---- movement
        ox, oy = self.x, self.y
        if st in ("held", "sit"):
            pass                                   # held: position follows the cursor; sit: stay put
        elif st == "thrown":
            self._fly(env, dt)
        elif st == "alarm":                      # run to the cursor and jump around
            tx, ty = getattr(self, "goal", None) or (env.px, env.py)
            if math.hypot(tx - self.x, ty - self.y) > 60:
                self._linear(tx, ty, 700, dt)
            elif not self.react:
                self.start_react(now, "triple hop")
        elif st == "fun":
            self.fun.move(self, env, dt)
        elif st == "treat":
            self._linear(treat.x, treat.y, 260 + c["speed"] * 4, dt)
            if math.hypot(treat.x - self.x, treat.y - self.y) < max(14, 0.3 * max(self.w, self.h)):
                if env.eat and treat in env.treats:
                    env.eat(treat)
                    self.on_fed()
                self.react = None
                self.start_react(now, "hop")
        elif st == "toy":
            self._linear(toy.x, toy.y, (240 + c["speed"] * 3) * self.slow, dt)
            if (now >= toy.ready and toy.grab is None
                    and math.hypot(toy.x - self.x, toy.y - self.y) < 0.35 * max(self.w, self.h) + toy.r):
                if toy.kind == "laser":              # it can never really be caught
                    toy.ready = now + 1.2
                else:
                    toy.bat(self, now)
                    play("boing")
                self.react = None
                self.start_react(now, "hop")
                if c["needs_on"]:
                    self.joy = min(100.0, self.joy + 3)
                if env.shared_play:
                    env.shared_play(self, toy)
        elif st in ("play", "nap"):
            tx, ty, speed = self.act.target(self, env)
            self._linear(tx, ty, speed * self.slow, dt)
        elif st == "stay":                        # stands at its spot; walks back to it after an errand
            hx, hy = self.stay_home(env)
            if math.hypot(hx - self.x, hy - self.y) > 2:
                self._linear(hx, hy, (200 + c["speed"] * 4) * self.slow, dt)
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
        elif st == "pounce":
            z = self.pz
            if z["phase"] == "back":                 # sneak away from the cursor first
                left = self._linear(z["to"][0], z["to"][1], 150 + c["speed"] * 2, dt)
                if left <= 4 or now - z["t"] > 3.0:
                    z["phase"], z["t"] = "crouch", now
            elif z["phase"] == "crouch":             # wiggle, then go
                if now - z["t"] > 0.8:
                    z["phase"], z["t"] = "dash", now
                elif self.react is None:
                    self.start_react(now, "shake")
            else:                                    # dash at wherever the cursor is now
                left = self._linear(env.px, env.py, 900, dt)
                if left < max(14, 0.3 * max(self.w, self.h)) or now - z["t"] > 1.5:
                    self.pz, self.pounce_cool = None, now + random.uniform(25, 50)
                    self.react = None
                    self.start_react(now, "hop")
                    self.say_ev("pounce")
                    self.bump("pounces")
                    play("squeak")
        elif st == "dock":
            self.bump("docked_s", dt)
            if drect != "min":                      # minimised window: stay put until it returns
                dl, dtp, dr, _db = drect
                if now >= self.dock["next"] and ci >= c["idle_after"] and not self.asleep:
                    self.dock["next"] = now + random.uniform(8, 18)
                    self.dock["fx"] = random.uniform(0.08, 0.92)       # stroll along the title bar
                tx = dl + self.dock["fx"] * (dr - dl)
                ty = max(dtp - self.h / 2.0 + 6, env.oy + self.h / 2.0)   # maximised: stay on screen
                d = math.hypot(tx - self.x, ty - self.y)
                self._linear(tx, ty, 260 + d * 14, dt)          # keeps up when you drag the window
                self.stand_hwnd = self.dock["hwnd"]
        elif st == "perch":
            pl, pt, pr, _pb = perch
            if c["perch_pos"] >= 0:                          # the spot you dragged it to
                self.pfx = c["perch_pos"] / 1000.0
            elif self.pfx is None:
                self.pfx = random.uniform(0.15, 0.85)
            tx, ty = pl + self.pfx * (pr - pl), pt - self.h / 2.0 + 6
            self._linear(tx, ty, 220 + c["speed"] * 2 + math.hypot(tx - self.x, ty - self.y) * 8, dt)
            self.stand_hwnd = env.winhwnd or None
        elif st == "ledge":
            self._ledge_move(env, dt)
        elif st == "wander":
            self._wander(env, dt)
        elif st != "sleep":
            if leader is not None:
                self._smooth(leader.x + c["off_x"], leader.y + c["off_y"], dt)
            else:
                self._smooth(env.px + c["off_x"], env.py + c["off_y"], dt)
        if st not in ("dock", "perch", "ledge", "sleep", "thrown", "held"):
            self.stand_hwnd = None
        trav = math.hypot(self.x - ox, self.y - oy)
        if st not in ("held", "thrown") and trav < 300:
            self.bump("distance", trav)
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
        if c["prints_on"] and env.paw and st not in NO_PRINT and 0.01 < trav < 300 and spd > 20:
            self.stride += trav
            if self.stride >= max(16.0, 0.42 * max(self.w, self.h)):
                self.stride = 0.0
                self.pawside = -self.pawside
                env.paw(self, self.x, self.y, self.vx, self.vy, self.pawside)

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
        want = self.pk[2] if (st == "peek" and self.pk) else self.fun.angle if st == "fun" else 0.0
        self.pang += (want - self.pang) * min(1.0, dt * 6)
        hop = 0.0
        self.walk_ang = 0.0
        if c["walk"] in WALKS[1:] and self.moving:
            self.bt += dt * 11
            hop, self.walk_ang = walk_offsets(c["walk"], self.bt, self.h)
        elif c["bounce"] and self.moving:
            self.bt += dt * 11
            hop = -abs(math.sin(self.bt)) * min(14.0, 0.15 * self.h)
        elif not self.moving:
            self.bt = 0.0

        # ---- reactions
        busy_fun = self.fun is not None              # no petting reactions in the middle of an activity
        if now < self.dance_until and self.react is None and self.grab is None and self.thrown is None:
            self.start_react(now, EFFECTS[self.dance_i % len(EFFECTS)], "trick")
            self.dance_i += 1
        if (env.game_catch and env.caught and env.click and not env.alt and self.grab is None
                and self.thrown is None and self.hit(env.px, env.py)):
            n = env.caught(self)                         # catch game: a click on a pet scores
            self.say_score("caught", n)
            self.react = None
            self.start_react(now, "spin")
            for _ in range(8):                           # pop up somewhere else
                nx = random.randint(env.ox + 60, max(env.ox + 61, env.ox + env.sw - 60))
                ny = random.randint(env.oy + 60, max(env.oy + 61, env.oy + env.sh - 60))
                if math.hypot(nx - env.px, ny - env.py) > 350:
                    break
            self.x, self.y, self.ftarget = nx, ny, None
            play("squeak")
        if (c["react_click"] and clk and not env.alt and not env.game_catch and not busy_fun and self.grab is None
                and self.sdrag is None and self.thrown is None and self.hit(env.px, env.py)):
            self.clicks.append(now)                  # 6 clicks in 3 seconds = dizzy
            if len(self.clicks) == 6 and now - self.clicks[0] < 3.0:
                self.clicks.clear()
                self.react = None
                self.start_react(now, "dizzy", "pet")
                if c["rx_pet_fx"]:
                    self.show_fx("stars", 2.5)
                self.say_ev("dizzy")
        if (not busy_fun and (not env.game_catch or not env.click) and self.react is None and self.grab is None
                and self.sdrag is None and self.thrown is None):
            if (c["react_click"] and clk and not env.alt and self.hit(env.px, env.py, 0)
                    and now > self.pet_cool):
                self.start_react(now, None, "pet")
                self.pet_cool, self.hover_ok = now + 1.2, False
                self.on_petted()
            if c["react_fast"] and env.pspeed > 3000 and now > self.react_cool:
                self.react_cool = now + 4
                self.start_react(now, None, "fast")
                if c["rx_fast_fx"]:
                    self.show_fx("bang", 1.3)
            on_it = self.hit(env.px, env.py, 0)
            if on_it and not self.hover_on:             # the cursor has just touched the pet...
                self.hover_ok = env.pspeed > 90         # ...count it only if the cursor moved there itself
            elif not on_it:
                self.hover_ok = False
            self.hover_on = on_it
            if c["react_hover"] and (stay or math.hypot(c["off_x"], c["off_y"]) > 0.3 * max(self.w, self.h)):
                if on_it and self.hover_ok and env.pspeed < 60:
                    self.hover_t += dt
                else:
                    self.hover_t = 0.0
                if self.hover_t > 0.6 and now > self.hover_cool and now > self.pet_cool:
                    self.hover_cool, self.hover_t = now + 3, 0.0
                    self.pet_cool, self.hover_ok = now + 1.2, False   # once per visit: move off and back to pet again
                    self.start_react(now, None, "pet")
                    self.on_petted()
        rdx = rdy = rang = 0.0
        sqx = sqy = 1.0
        if self.react:
            e, t0, dur = self.react
            p = (now - t0) / dur
            if p >= 1:
                self.react = None
            else:
                rdx, rdy, rang = effect_offsets(e, p, self.w, self.h)
                sqx, sqy = effect_squash(e, p)
        if (not self.react and not self.asleep
                and st in ("follow", "idle", "perch", "dock", "sit", "wander", "stay")):
            if env.excited and c["rx_anim"] and c["rx_excited_move"]:      # fast little happy hops
                rdy = -abs(math.sin(now * 11)) * 0.28 * self.h
                rang = math.sin(now * 22) * 7
            elif env.music and c["rx_anim"] and c["rx_music_move"]:      # sway + bob, bigger when the music is louder
                amp = 0.45 + 0.55 * env.level
                rdx = math.sin(now * 3.6) * 0.14 * self.w * amp
                rdy = -abs(math.sin(now * 7.2)) * 0.22 * self.h * amp
                rang = math.sin(now * 3.6) * 15 * amp

        # ---- sprite + animation
        slot, mirror = self.pick()
        sp = self.sprites[slot]
        if slot != self.cur_slot:
            self.cur_slot, self.fidx, self.anim_t = slot, 0, 0.0
        frozen = self.asleep and slot == "main"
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
        tint = tint_of(c)
        base = frame = get_frame(sp, self.fidx, pxs, mirror, c["pixel"], tint)
        self.w, self.h = base.size
        big = max(self.w, self.h)
        lite = bool(c["perf_lite"]) and big > 360    # big pet: fewer, cheaper variations of the picture
        if lite and (sqx != 1.0 or sqy != 1.0):
            sqx, sqy = round(sqx * 25) / 25.0, round(sqy * 25) / 25.0
        sq = sqx != 1.0 or sqy != 1.0
        if sq:
            nw, nh = max(1, int(self.w * sqx)), max(1, int(self.h * sqy))
            rdy += (self.h - nh) / 2.0               # keep its feet on the ground
        qs = 3 if not lite else 6 if big <= 640 else 9
        q = int(round((self.ang + self.walk_ang + rang + self.tumble + self.pang) / float(qs)) * qs) % 360
        shadow = bool(c["shadow"]) and isinstance(self.win, LayeredWindow)
        zz = int(now * 1.3) % 3 if frozen or (env.low_batt and c["rx_batt_fx"]) else -1
        fx = None
        if c["mood_fx"] and not frozen and isinstance(self.win, LayeredWindow):
            mood = self.mood()
            if mood != self.mood_was:
                self.mood_was, self.mood_t0 = mood, now
            age = now - self.mood_t0                 # mood icons pop up for a moment, then go away
            if now < self.love_until or (mood == "happy" and age % 25 < 3):
                fx = ("heart", int(now * 2) % 3)
            elif mood in ("hungry", "sad") and age % 15 < 4:
                fx = ("drop", int(now * 2) % 2)
        if not self.asleep and isinstance(self.win, LayeredWindow):
            if env.cpu_hot and c["rx_hot_fx"]:
                fx = ("sweat", int(now * 3) % 3)
            elif env.music and not env.excited and c["rx_music_fx"]:
                fx = ("note", int(now * 2) % 3)
        if self.burst:
            if now >= self.burst[1]:
                self.burst = None
            elif c["mood_fx"] and not frozen and isinstance(self.win, LayeredWindow):
                kind = self.burst[0]
                fx = (kind, int(now * 2) % 3 if kind == "heart" else int(now * 8) % 8)
        if self.fun is not None and self.fun.secret:   # hiding: nothing that gives it away
            fx, zz = None, -1
        hat, acc, hkey = None, [], ()
        if isinstance(self.win, LayeredWindow):
            hat, acc, hkey = self.outfit(env.hats, now)
        key = (sp.path, self.fidx, pxs, mirror, c["pixel"], q, shadow, zz, fx, hkey, tint, sqx, sqy)
        key = (key, x_look(self))
        entry = ENTRIES.get(key)
        if sq and (entry is None or fx or zz >= 0):  # (a squashed picture is only needed when something is built)
            frame = base.resize((nw, nh), BILINEAR if lite else BICUBIC)
        if entry is None:
            FAST_ROTATE[0] = bool(c["perf_lite"]) and big > 300
            entry = build_entry(frame, q, shadow, zz, fx, hat, mirror, acc)
            ENTRIES.put(key, entry, entry.size[0] * entry.size[1] * 8)
        self.last_entry = entry

        # ---- show
        cx, cy = self.x + rdx, self.y + rdy + hop
        self.clean_view = ((frame, q, shadow, hat, mirror, acc, cx, cy)
                           if fx or zz >= 0 else None)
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
        if self.say_snd and not (self.bubble and now < self.bubble[1] and isinstance(self.win, LayeredWindow)
                                 and not (self.fun and self.fun.secret)):
            self.end_say_sound()                      # bubble disappeared -> its sound ends too
        if (self.bubble and now < self.bubble[1] and isinstance(self.win, LayeredWindow)
                and not (self.fun and self.fun.secret)):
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
                    self.bwin.destroy()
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
PACK_FORMAT = 2
PACK_KEEP = ("name", "visible", "hotkey", "follow", "pack_src", "app", "stay_on", "stay_set", "stay_x", "stay_y")     # what a pack update never overwrites
PACK_IMG_EXT = (".png", ".jpg", ".jpeg", ".gif", ".webp")
MAX_PREVIEW_BYTES = 400 * 1024
MAX_INFO_BYTES = 20 * 1024
PREFETCH_PACK_BYTES = 2 * 1024 * 1024          # packs up to this size are opened to read their preview
PREFETCH_BUDGET = 24 * 1024 * 1024             # ...but never more than this per Community window
INSTALLED_FILE = os.path.join(GALLERY_DIR, "installed.json")


def demo_apng_bytes():
    frames, durs = demo_frames()
    buf = io.BytesIO()
    frames[0].save(buf, "PNG", save_all=True, append_images=frames[1:], duration=durs, loop=0)
    return buf.getvalue()


def pack_preview_png(cfg):
    """A small still of the pet (first frame, with its colours) as PNG bytes - the pack's thumbnail."""
    im = load_sprite(cfg["sprites"].get("main", DEMO)).frames[0].copy()
    tint = tint_of(cfg)
    if tint:
        im = tint_frame(im, *tint)
    im.thumbnail((160, 160), RESAMPLE)
    buf = io.BytesIO()
    im.save(buf, "PNG")
    return buf.getvalue()


def export_pack(cfg, out_path, info=None, with_sounds=True, with_sidecars=False, app=None):
    """Write a share-ready .pet file: sprites + settings + description + preview image + custom voice.
    With with_sidecars, also write <name>.png and <name>.json next to it so a repo can show the pack
    before anyone downloads it."""
    info = info or {}
    meta, files, voice = copy.deepcopy(cfg), {}, {}
    meta.pop("app", None)                        # a pet's profile only travels via the "app" argument below
    for k in ("stay_on", "stay_set", "stay_x", "stay_y"):
        meta.pop(k, None)                        # where it stands on YOUR screen isn't part of a shared pet
    say_voice = {}
    meta["pack_src"] = ""
    pack = {"format": PACK_FORMAT, "name": str(info.get("name") or cfg["name"]).strip()[:40],
            "author": str(info.get("author", "")).strip()[:40],
            "description": str(info.get("description", "")).strip()[:400],
            "version": max(1, min(9999, int(info.get("version", 1) or 1))),
            "app": APP_VERSION, "created": time.strftime("%Y-%m-%d")}
    try:
        preview = pack_preview_png(cfg)
    except Exception:
        preview = None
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
        if with_sounds:
            for kind, pth in cfg["voice"].items():
                ext = os.path.splitext(pth)[1].lower()
                if ext in SOUND_EXT and os.path.isfile(pth):
                    voice[kind] = "assets/sounds/%s%s" % (kind, ext)
                    z.write(pth, voice[kind])
            for kind, pth in cfg.get("say_sound", {}).items():
                ext = os.path.splitext(pth)[1].lower()
                if kind in DEFAULT_SAYS and ext in SOUND_EXT and os.path.isfile(pth):
                    say_voice[kind] = "assets/sounds/say_%s%s" % (kind, ext)
                    z.write(pth, say_voice[kind])
        meta["voice"], meta["pack"] = voice, pack
        meta["say_sound"] = say_voice
        if app:                                  # app-wide settings (PC reactions, focus texts, reminders...)
            meta["app_settings"] = app
        if preview:
            z.writestr("preview.png", preview)
        z.writestr("pet.json", json.dumps(meta, indent=2))
    if with_sidecars:
        stem = os.path.splitext(out_path)[0]
        if preview:
            with open(stem + ".png", "wb") as f:
                f.write(preview)
        with open(stem + ".json", "w", encoding="utf-8") as f:
            json.dump({k: pack[k] for k in ("name", "author", "description", "version")}, f, indent=2)
    return pack


def _small_text(v, n):
    return v.strip()[:n] if isinstance(v, str) else ""


def read_pack_info(raw):
    """What a pack says about itself (name, author, description, preview picture, sounds) without importing it."""
    info = {"name": "", "author": "", "description": "", "version": 1, "preview": None, "voices": 0, "app": False}
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        if z.getinfo("pet.json").file_size > 256 * 1024:
            raise ValueError("pet.json is too big")
        meta = json.loads(z.read("pet.json").decode("utf-8"))
        if not isinstance(meta, dict):
            raise ValueError("not a pet pack")
        pk = meta.get("pack") if isinstance(meta.get("pack"), dict) else {}
        info["name"] = _small_text(pk.get("name"), 40) or _small_text(meta.get("name"), 40)
        info["author"] = _small_text(pk.get("author"), 40)
        info["description"] = _small_text(pk.get("description"), 400)
        try:
            info["version"] = max(1, min(9999, int(pk.get("version", 1))))
        except (TypeError, ValueError):
            pass
        vo = meta.get("voice")
        info["voices"] = len([k for k in vo if k in VOICE_KINDS]) if isinstance(vo, dict) else 0
        ss = meta.get("say_sound")
        info["voices"] += len([k for k in ss if k in DEFAULT_SAYS]) if isinstance(ss, dict) else 0
        info["app"] = isinstance(meta.get("app_settings"), dict) and bool(meta["app_settings"])
        names = z.namelist()
        if "preview.png" in names and z.getinfo("preview.png").file_size <= MAX_PREVIEW_BYTES:
            info["preview"] = z.read("preview.png")
        else:                                                    # older pack: use its main sprite
            sp = meta.get("sprites")
            main = sp.get("main") if isinstance(sp, dict) else None
            if isinstance(main, str) and main in names and z.getinfo(main).file_size <= 4 * 1024 * 1024:
                info["preview"] = z.read(main)
    return info


def thumb_image(data, size):
    """First frame of a small picture, scaled to fit size x size (None if it can't be read)."""
    try:
        im = Image.open(io.BytesIO(data))
        if im.width * im.height > 4096 * 4096:
            return None
        im.seek(0)
        im = im.convert("RGBA")
        im.thumbnail((size, size), RESAMPLE)
        return im
    except Exception:
        return None


def import_pack(zpath, src=""):
    with open(zpath, "rb") as f:
        raw = f.read()
    h = hashlib.sha1(raw).hexdigest()[:10]
    dest = os.path.join(APP_DIR, "packs", h)
    os.makedirs(dest, exist_ok=True)
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        meta = json.loads(z.read("pet.json").decode("utf-8"))
        cfg = clean_cfg(meta)
        cfg["app"] = {}                              # never trust a profile hiding inside pet.json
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
        voice = {}
        vfiles = meta.get("voice", {}) if isinstance(meta, dict) else {}
        for kind, name in (vfiles.items() if isinstance(vfiles, dict) else ()):
            if kind not in VOICE_KINDS or not isinstance(name, str):
                continue
            ext = os.path.splitext(name)[1].lower()
            if ext not in SOUND_EXT or name != "assets/sounds/%s%s" % (kind, ext) or name not in z.namelist():
                continue
            if z.getinfo(name).file_size > MAX_PACK_SOUND_BYTES:    # guards against "zip bombs"
                continue
            out = os.path.join(dest, "voice_%s%s" % (kind, ext))
            with z.open(name) as src_f, open(out, "wb") as f:
                shutil.copyfileobj(src_f, f)
            voice[kind] = out
        say_voice = {}
        sfiles = meta.get("say_sound", {}) if isinstance(meta, dict) else {}
        for kind, name in (sfiles.items() if isinstance(sfiles, dict) else ()):
            if kind not in DEFAULT_SAYS or not isinstance(name, str):
                continue
            ext = os.path.splitext(name)[1].lower()
            if ext not in SOUND_EXT or name != "assets/sounds/say_%s%s" % (kind, ext) or name not in z.namelist():
                continue
            if z.getinfo(name).file_size > MAX_PACK_SOUND_BYTES:
                continue
            out = os.path.join(dest, "saysnd_%s%s" % (kind, ext))
            with z.open(name) as src_f, open(out, "wb") as f:
                shutil.copyfileobj(src_f, f)
            say_voice[kind] = out
    cfg["sprites"] = sprites if sprites.get("main") else dict(sprites, main=DEMO)
    cfg["voice"] = voice
    cfg["say_sound"] = say_voice
    cfg["pack_src"] = src[:60]
    ap = meta.get("app_settings") if isinstance(meta, dict) else None
    if isinstance(ap, dict) and ap:
        cfg["_app"] = ap                          # App.import_path asks about it, then removes it
    return cfg


# ---- the community repo: listing, previews, update tracking
def http_get(url, limit):
    """Download a small file from raw.githubusercontent.com (and nowhere else)."""
    if not url.startswith(RAW_PREFIX):
        raise ValueError("Refusing to download from an unexpected address")
    req = urllib.request.Request(url, headers={"User-Agent": "PetCursorStudio"})
    with urllib.request.urlopen(req, timeout=20) as r:
        raw = r.read(limit + 1)
    if len(raw) > limit:
        raise ValueError("That file is too big")
    return raw


def fetch_pack_index(repo):
    """List the packs in a GitHub repo (its 'pets' folder, else the top level). Each entry is a dict:
    name, size, url, sha, and the URLs of an optional sibling preview picture / description file
    (foo.pet + foo.png + foo.json)."""
    if not re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", repo or ""):
        raise ValueError("The repo must look like  owner/name  (for example  alex/pet-cursor)")
    hdr = {"User-Agent": "PetCursorStudio", "Accept": "application/vnd.github+json"}
    data = None
    for sub in ("pets", ""):
        url = "https://api.github.com/repos/%s/contents/%s" % (repo, sub)
        try:
            with urllib.request.urlopen(urllib.request.Request(url, headers=hdr), timeout=8) as r:
                data = json.loads(r.read().decode("utf-8"))
            break
        except urllib.error.HTTPError as e:
            if e.code == 404 and sub:
                continue                                 # no 'pets' folder: try the top level
            if e.code == 404:
                raise ValueError("Repo %s was not found" % repo)
            raise
    files = {}
    for it in data if isinstance(data, list) else []:
        if isinstance(it, dict) and it.get("type") == "file":
            name, size, dl = it.get("name"), it.get("size"), it.get("download_url")
            if isinstance(name, str) and isinstance(dl, str) and isinstance(size, int) and dl.startswith(RAW_PREFIX):
                files[name] = (size, dl, str(it.get("sha", "")))
    out = []
    for name, (size, dl, sha) in files.items():
        if os.path.splitext(name)[1].lower() not in (".pet", ".zip") or size > MAX_PACK_BYTES:
            continue
        stem = os.path.splitext(name)[0].lower()
        side = lambda exts, cap: next((v[1] for n, v in sorted(files.items())          # noqa: E731
                                       if os.path.splitext(n)[0].lower() == stem
                                       and os.path.splitext(n)[1].lower() in exts and v[0] <= cap), None)
        out.append({"name": name, "size": size, "url": dl, "sha": sha,
                    "preview_url": side(PACK_IMG_EXT, MAX_PREVIEW_BYTES),
                    "info_url": side((".json", ".txt", ".md"), MAX_INFO_BYTES)})
    return sorted(out, key=lambda t: t["name"].lower())


def parse_sidecar(url, raw):
    """Description file next to a pack: .json {description, author, version, name} or plain text."""
    text = raw.decode("utf-8", "replace")
    if url.lower().endswith(".json"):
        d = json.loads(text)
        if not isinstance(d, dict):
            raise ValueError("bad info file")
        out = {"name": _small_text(d.get("name"), 40), "author": _small_text(d.get("author"), 40),
               "description": _small_text(d.get("description"), 400), "version": 1}
        try:
            out["version"] = max(1, min(9999, int(d.get("version", 1))))
        except (TypeError, ValueError):
            pass
        return out
    return {"name": "", "author": "", "description": text.strip()[:400], "version": 1}


def load_installed():
    try:
        with open(INSTALLED_FILE, "r", encoding="utf-8") as f:
            d = json.load(f)
        return d if isinstance(d, dict) else {}
    except (OSError, ValueError):
        return {}


def save_installed(d):
    try:
        os.makedirs(GALLERY_DIR, exist_ok=True)
        with open(INSTALLED_FILE, "w", encoding="utf-8") as f:
            json.dump(d, f, indent=1)
    except OSError as e:
        log("could not save installed packs: %s" % e)


def pack_state(item, installed, repo):
    """'' = not installed, 'installed', or 'update' when the repo's copy changed since you downloaded it."""
    rec = installed.get(item["name"])
    if not isinstance(rec, dict) or rec.get("repo") != repo:
        return ""
    return "installed" if rec.get("sha") == item["sha"] else "update"


def download_pack(url, name, raw=None):
    """Download one pack into the gallery folder (or save `raw` bytes already fetched) and return its path."""
    safe = re.sub(r"[^A-Za-z0-9_. -]", "_", name)[:60]
    if os.path.splitext(safe)[1].lower() not in (".pet", ".zip"):
        raise ValueError("Not a pet pack")
    if raw is None:
        raw = http_get(url, MAX_PACK_BYTES)
    read_pack_info(raw)                                   # refuse anything that isn't a readable pack
    os.makedirs(GALLERY_DIR, exist_ok=True)
    dest = os.path.join(GALLERY_DIR, safe)
    with open(dest, "wb") as f:
        f.write(raw)
    return dest


# ====================================================== reactions to the computer
N_APP_GREETS = 4
DEFAULT_PC = {"typing": True, "type_speed": 6, "music": True, "cpu": True, "cpu_at": 90,
              "battery": True, "batt_at": 20, "plug": True, "apps_on": True,
              "apps": [{"exe": "discord.exe", "text": "Hi! Chatting with friends?"},
                       {"exe": "spotify.exe", "text": "Ooh, music time!"},
                       {"exe": "", "text": ""}, {"exe": "", "text": ""}]}
PC_RANGES = {"type_speed": (2, 15), "cpu_at": (50, 100), "batt_at": (5, 60)}


def clean_pc(d):
    out = copy.deepcopy(DEFAULT_PC)
    if not isinstance(d, dict):
        return out
    for k, dv in DEFAULT_PC.items():
        v = d.get(k, dv)
        if k == "apps":
            if isinstance(v, list):
                out[k] = [{"exe": "", "text": ""} for _ in range(N_APP_GREETS)]
                for i, a in enumerate(v[:N_APP_GREETS]):
                    if isinstance(a, dict):
                        out[k][i] = {"exe": str(a.get("exe", ""))[:120], "text": str(a.get("text", ""))[:120]}
        elif isinstance(dv, bool):
            out[k] = bool(v)
        else:
            try:
                lo, hi = PC_RANGES[k]
                out[k] = max(lo, min(hi, int(v)))
            except (TypeError, ValueError, OverflowError):
                pass
    return out


def exe_key(name):
    n = os.path.basename(str(name).strip().strip('"').replace("\\", "/")).lower()
    return n if not n or n.endswith(".exe") else n + ".exe"


class _GUID(ctypes.Structure):
    _fields_ = [("a", ctypes.c_uint32), ("b", ctypes.c_uint16), ("c", ctypes.c_uint16),
                ("d", ctypes.c_ubyte * 8)]

    @classmethod
    def of(cls, text):
        import uuid
        return cls.from_buffer_copy(uuid.UUID(text).bytes_le)


class AudioMeter:
    """How loud the default speakers are right now (0..1), via the Windows peak meter. Records nothing."""

    def __init__(self):
        self.ole = ctypes.WinDLL("ole32")
        self.ole.CoInitialize.argtypes = [ctypes.c_void_p]
        self.ole.CoCreateInstance.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint32,
                                              ctypes.c_void_p, ctypes.c_void_p]
        self.ole.CoInitialize(None)
        self.meter, self.next_open = None, 0.0
        self.mgr, self.smeters, self.next_sessions = None, [], 0.0

    @staticmethod
    def _call(obj, index, argtypes, *args):
        vtbl = ctypes.cast(obj, ctypes.POINTER(ctypes.POINTER(ctypes.c_void_p)))[0]
        fn = ctypes.WINFUNCTYPE(ctypes.c_int32, ctypes.c_void_p, *argtypes)(vtbl[index])
        return fn(obj, *args)

    def _release(self, obj):
        if obj:
            self._call(obj, 2, [])

    def close(self):
        self._release(self.meter)
        self.meter = None
        for m in self.smeters:
            self._release(m)
        self.smeters = []
        self._release(self.mgr)
        self.mgr = None

    def _open(self):
        VP = ctypes.c_void_p
        enum, dev, meter, mgr = VP(), VP(), VP(), VP()
        clsid = _GUID.of("BCDE0395-E52F-467C-8E3D-C4579291692E")
        iid_enum = _GUID.of("A95664D2-9614-4F35-A746-DE8DB63617E6")
        iid_meter = _GUID.of("C02216F6-8C67-4B5B-9D00-D008E73E0064")
        iid_mgr = _GUID.of("77AA99A0-1BD6-484F-8BC7-2C654C9A9B6F")       # IAudioSessionManager2
        if self.ole.CoCreateInstance(ctypes.byref(clsid), None, 23, ctypes.byref(iid_enum), ctypes.byref(enum)):
            return
        try:
            if self._call(enum, 4, [ctypes.c_int, ctypes.c_int, VP], 0, 1, ctypes.byref(dev)):
                return
            try:
                if not self._call(dev, 3, [VP, ctypes.c_uint32, VP, VP],
                                  ctypes.byref(iid_meter), 23, None, ctypes.byref(meter)):
                    self.meter = meter
                # one meter per app that is playing sound, so this program's own sounds can be left out
                if not self._call(dev, 3, [VP, ctypes.c_uint32, VP, VP],
                                  ctypes.byref(iid_mgr), 23, None, ctypes.byref(mgr)):
                    self.mgr = mgr
            finally:
                self._release(dev)
        finally:
            self._release(enum)

    def _sessions(self, now):
        """Every second: a peak meter for each app's audio session, except this program's own."""
        if now < self.next_sessions:
            return
        self.next_sessions = now + 1.0
        for m in self.smeters:
            self._release(m)
        self.smeters = []
        VP = ctypes.c_void_p
        enum, n = VP(), ctypes.c_int()
        if self._call(self.mgr, 5, [VP], ctypes.byref(enum)):
            return
        try:
            if self._call(enum, 3, [VP], ctypes.byref(n)):
                return
            me = os.getpid()
            iid_c2 = _GUID.of("BFB7FF88-7239-4FC9-8FA2-07C950BE9C6D")    # IAudioSessionControl2
            iid_meter = _GUID.of("C02216F6-8C67-4B5B-9D00-D008E73E0064")
            for i in range(n.value):
                ctl = VP()
                if self._call(enum, 4, [ctypes.c_int, VP], i, ctypes.byref(ctl)):
                    continue
                try:
                    c2, pid = VP(), ctypes.c_uint32()
                    if self._call(ctl, 0, [VP, VP], ctypes.byref(iid_c2), ctypes.byref(c2)):
                        continue
                    try:
                        if self._call(c2, 14, [VP], ctypes.byref(pid)):
                            continue
                    finally:
                        self._release(c2)
                    if pid.value == me:                  # the pet's own squeaks / speech sounds
                        continue
                    m = VP()
                    if not self._call(ctl, 0, [VP, VP], ctypes.byref(iid_meter), ctypes.byref(m)):
                        self.smeters.append(m)
                finally:
                    self._release(ctl)
        finally:
            self._release(enum)

    def peak(self, now):
        if now >= self.next_open:                 # re-open now and then (headphones plugged in, etc.)
            self.next_open = now + 5
            self.close()
            self._open()
            self.next_sessions = 0.0
        v = ctypes.c_float()
        if self.mgr:                              # loudest OTHER app (not this program)
            self._sessions(now)
            best = 0.0
            for m in self.smeters:
                if not self._call(m, 3, [ctypes.c_void_p], ctypes.byref(v)):
                    best = max(best, float(v.value))
            return best
        if not self.meter:                        # fallback: whole-speaker meter (includes our own sounds)
            return 0.0
        if self._call(self.meter, 3, [ctypes.c_void_p], ctypes.byref(v)):
            self.close()
            return 0.0
        return float(v.value)


class _POWER(ctypes.Structure):
    _fields_ = [("ac", ctypes.c_ubyte), ("flag", ctypes.c_ubyte), ("pct", ctypes.c_ubyte),
                ("saver", ctypes.c_ubyte), ("life", ctypes.c_uint32), ("full", ctypes.c_uint32)]


class _PROC(ctypes.Structure):
    _fields_ = [("dwSize", ctypes.c_uint32), ("cntUsage", ctypes.c_uint32), ("pid", ctypes.c_uint32),
                ("heap", ctypes.c_size_t), ("module", ctypes.c_uint32), ("threads", ctypes.c_uint32),
                ("parent", ctypes.c_uint32), ("pri", ctypes.c_int32), ("flags", ctypes.c_uint32),
                ("exe", ctypes.c_wchar * 260)]


# keys that count as typing (letters, digits, space, enter, backspace, punctuation)
TYPING_KEYS = ([0x08, 0x0D, 0x20] + list(range(0x30, 0x3A)) + list(range(0x41, 0x5B))
               + list(range(0xBA, 0xC1)) + list(range(0xDB, 0xE0)) + [0xE2])


class PCMonitor:
    """Watches typing speed, audio, CPU, battery and newly opened apps, and boils it down to a few flags."""

    def __init__(self, get_settings):
        self.get = get_settings
        self.events = queue.Queue()                   # ("plugged",) or ("app", "name.exe")
        self.excited = self.music = self.cpu_hot = self.low_batt = False
        self.level = 0.0
        self.cpu, self.batt, self.ac, self.peak = None, None, None, 0.0
        self.keys = collections.deque()
        self.total_keys = 0                           # only a count; never which keys
        self.excited_until = 0.0
        self.loud_since, self.last_loud = None, -1e9
        self.hot_since = None
        self.procs = None
        self.forced = {}                              # Test buttons: flag -> until

    # ---- the logic (no Windows calls, just readings in)
    def feed_keys(self, now, presses):
        self.keys.extend([now] * presses)
        while self.keys and now - self.keys[0] > 2.0:
            self.keys.popleft()
        if len(self.keys) >= 2 * self.get()["type_speed"]:
            self.excited_until = now + 1.5

    def feed_audio(self, now, peak):
        self.peak = peak
        self.level = max(min(1.0, peak * 2.5), self.level * 0.88)
        if peak > 0.015:
            if self.loud_since is None or now - self.last_loud > 0.9:
                self.loud_since = now
            self.last_loud = now
        elif now - self.last_loud > 0.9:
            self.loud_since = None

    def feed_cpu(self, now, pct):
        self.cpu = pct
        at = self.get()["cpu_at"]
        if pct >= at:
            if self.hot_since is None:
                self.hot_since = now
        elif (self.hot_since is None or now - self.hot_since < 3.0) or pct < at - 15:
            self.hot_since = None

    def feed_power(self, ac, pct):
        if ac == 1 and self.ac == 0 and self.get()["plug"]:
            self.events.put(("plugged",))
        if ac in (0, 1):
            self.ac = ac
        self.batt = pct

    def feed_procs(self, names):
        if self.procs is not None:                    # first look is only the baseline
            for n in names - self.procs:
                self.events.put(("app", n))
        self.procs = names

    def refresh(self, now):
        s = self.get()
        on = lambda k, v: self.forced.get(k, 0) > now or bool(s[k] and v)
        self.excited = on("typing", now < self.excited_until)
        self.music = on("music", self.loud_since is not None and now - self.loud_since > 2.0
                        and now - self.last_loud < 1.5)
        self.cpu_hot = on("cpu", self.hot_since is not None and now - self.hot_since >= 3.0)
        self.low_batt = on("battery", self.ac == 0 and self.batt is not None and self.batt <= s["batt_at"])
        if self.forced.get("music", 0) > now:
            self.level = 0.7

    # ---- Windows readings, on a background thread
    def start(self):
        if IS_WIN:
            threading.Thread(target=self._run, daemon=True).start()

    def _run(self):
        k32 = ctypes.WinDLL("kernel32", use_last_error=True)
        VP = ctypes.c_void_p
        k32.GetSystemTimes.argtypes = [VP, VP, VP]
        k32.GetSystemPowerStatus.argtypes = [VP]
        k32.CreateToolhelp32Snapshot.argtypes = [ctypes.c_uint32, ctypes.c_uint32]
        k32.CreateToolhelp32Snapshot.restype = VP
        k32.Process32FirstW.argtypes = [VP, VP]
        k32.Process32NextW.argtypes = [VP, VP]
        k32.CloseHandle.argtypes = [VP]
        meter = None
        try:
            meter = AudioMeter()
        except Exception as e:
            log("audio meter unavailable: %s" % e)
        down = dict.fromkeys(TYPING_KEYS, False)
        t_audio = t_cpu = t_power = t_proc = 0.0
        last_times = None
        while True:
            try:
                now, s = time.perf_counter(), self.get()
                presses = 0
                if s["typing"]:                        # only counts presses; which key is never kept
                    shortcut = key_down(0x11) and not key_down(0x12)
                    for vk in TYPING_KEYS:
                        d = key_down(vk)
                        if d and not down[vk] and not shortcut:
                            presses += 1
                        down[vk] = d
                self.feed_keys(now, presses)
                self.total_keys += presses
                if meter and s["music"] and now - t_audio >= 0.05:
                    t_audio = now
                    try:
                        self.feed_audio(now, meter.peak(now))
                    except Exception as e:
                        log("audio meter failed: %s" % e)
                        meter = None
                if now - t_cpu >= 1.0:
                    t_cpu = now
                    idle, kern, user = ctypes.c_uint64(), ctypes.c_uint64(), ctypes.c_uint64()
                    if k32.GetSystemTimes(ctypes.byref(idle), ctypes.byref(kern), ctypes.byref(user)):
                        cur = (idle.value, kern.value + user.value)     # kernel time includes idle
                        if last_times and cur[1] > last_times[1]:
                            busy = 100.0 * (1 - (cur[0] - last_times[0]) / float(cur[1] - last_times[1]))
                            self.feed_cpu(now, max(0.0, min(100.0, busy)))
                        last_times = cur
                if now - t_power >= 1.0:
                    t_power = now
                    ps = _POWER()
                    if k32.GetSystemPowerStatus(ctypes.byref(ps)):
                        has = not ps.flag & 128 and ps.pct <= 100
                        self.feed_power(ps.ac, ps.pct if has else None)
                if not s["apps_on"]:
                    self.procs = None
                elif now - t_proc >= 2.0:
                    t_proc = now
                    snap = k32.CreateToolhelp32Snapshot(2, 0)
                    if snap and snap != VP(-1).value:
                        names, pe = set(), _PROC()
                        pe.dwSize = ctypes.sizeof(_PROC)
                        ok = k32.Process32FirstW(snap, ctypes.byref(pe))
                        while ok:
                            names.add(pe.exe.lower())
                            ok = k32.Process32NextW(snap, ctypes.byref(pe))
                        k32.CloseHandle(snap)
                        if names:
                            self.feed_procs(names)
            except Exception:
                log("pc monitor error: " + traceback.format_exc())
                time.sleep(1)
            time.sleep(0.015)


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
# ============================================ fun: gifts, hide and seek, fishing
# (id, name, weight)   lower weight = rarer
GIFTS = [("sock", "Lonely sock", 14), ("leaf", "Nice leaf", 14), ("bone", "Bone", 12), ("fishy", "Fish", 12),
         ("donut", "Donut", 10), ("flower", "Flower", 10), ("mushroom", "Mushroom", 8), ("coin", "Gold coin", 7),
         ("key", "Mystery key", 5), ("star", "Fallen star", 4), ("crown", "Crown", 2.5), ("diamond", "Diamond", 1.5)]
# (id, name, weight, points, seconds you get to click)
FISH = [("boot", "Old boot", 16, 1, 1.4), ("sardine", "Sardine", 30, 5, 1.3), ("bass", "Bass", 22, 15, 1.2),
        ("puffer", "Pufferfish", 14, 30, 1.05), ("octopus", "Octopus", 9, 60, 0.95),
        ("goldfish", "Golden fish", 5, 150, 0.85), ("shark", "SHARK", 2, 400, 0.75)]
_ICONS = {}
CUSTOM_DIR = os.path.join(APP_DIR, "custom_items")
CUSTOM_ART = {}                 # custom item id -> picture file
RARITIES = ["Common", "Uncommon", "Rare", "Legendary"]
GIFT_WEIGHTS = {"Common": 12, "Uncommon": 7, "Rare": 3, "Legendary": 1.5}
# rarity -> (weight, default points, seconds you get to click)
FISH_RARITY = {"Common": (20, 10, 1.3), "Uncommon": (12, 40, 1.1), "Rare": (6, 120, 0.9), "Legendary": (2, 350, 0.75)}


def custom_icon(kind, size, t):
    """A user-supplied image or GIF, fitted into a size x size square, at time t."""
    path = CUSTOM_ART[kind]
    try:
        sp = load_sprite(path)
    except Exception as e:
        log("custom item %s failed to load: %s" % (path, e))
        sp = None
    idx = hat_frame(sp, t) if sp else 0
    key = (kind, size, idx)
    if key in _ICONS:
        return _ICONS[key]
    out = Image.new("RGBA", (size, size), (0, 0, 0, 0))
    if sp is None:
        ImageDraw.Draw(out).text((size // 2, size // 2), "?", font=_font(), fill=(90, 90, 100, 255), anchor="mm")
    else:
        fr = sp.frames[idx]
        k = size / float(max(fr.size))
        fr = fr.resize((max(1, int(fr.width * k)), max(1, int(fr.height * k))), RESAMPLE)
        out.alpha_composite(fr, ((size - fr.width) // 2, (size - fr.height) // 2))
    if len(_ICONS) > 1500:
        _ICONS.clear()
    _ICONS[key] = out
    return out


def fun_icon(kind, size=64, t=0.0):
    """One collectable as an RGBA picture (drawn here, or loaded from the user's file)."""
    if kind in CUSTOM_ART:
        return custom_icon(kind, size, t)
    key = (kind, size)
    if key in _ICONS:
        return _ICONS[key]
    im = Image.new("RGBA", (128, 128), (0, 0, 0, 0))
    d = ImageDraw.Draw(im)
    O = (50, 35, 45, 255)

    def E(box, col, w=4):
        d.ellipse(box, fill=col, outline=O, width=w)

    def P(pts, col, w=4):
        d.polygon(pts, fill=col)
        d.line(list(pts) + [pts[0], pts[1]], fill=O, width=w, joint="curve")

    def fish(body, fin, big=0):
        P([(92, 64), (122, 30 - big), (112, 64), (122, 98 + big)], fin)
        P([(50, 40), (72, 14 - big), (82, 44)], fin)
        E([10, 32, 100, 96], body)
        E([28, 48, 44, 64], (255, 255, 255, 255), 3)
        d.ellipse([31, 51, 39, 59], fill=O)
        d.arc([14, 58, 46, 84], 30, 110, fill=O, width=4)

    if kind == "sock":
        P([(38, 10), (84, 10), (84, 66), (110, 84), (112, 108), (92, 118), (58, 116), (38, 92)], (240, 240, 245, 255))
        d.rectangle([42, 26, 80, 38], fill=(230, 70, 80, 255))
        d.rectangle([42, 48, 80, 60], fill=(230, 70, 80, 255))
    elif kind == "leaf":
        P([(64, 8), (102, 42), (100, 80), (64, 104), (28, 80), (26, 42)], (100, 190, 90, 255))
        d.line([(64, 26), (64, 122)], fill=O, width=5)
        for y in (50, 72):
            d.line([(64, y + 12), (40, y - 6)], fill=O, width=3)
            d.line([(64, y + 12), (88, y - 6)], fill=O, width=3)
    elif kind == "bone":
        c = (248, 240, 220, 255)
        for g, col in ((5, O), (0, c)):
            for x, y in ((28, 44), (28, 84), (100, 44), (100, 84)):
                d.ellipse([x - 22 - g, y - 22 - g, x + 22 + g, y + 22 + g], fill=col)
            d.rectangle([28, 48 - g, 100, 80 + g], fill=col)
    elif kind == "fishy":
        fish((90, 170, 235, 255), (50, 110, 200, 255))
    elif kind == "donut":
        E([10, 10, 118, 118], (225, 170, 100, 255))
        E([18, 16, 110, 102], (250, 135, 185, 255))
        for i, (x, y) in enumerate(((38, 40), (72, 28), (94, 58), (84, 84), (42, 82), (28, 60))):
            d.line([(x, y), (x + 10, y + 5)], fill=((255, 240, 80), (80, 190, 250), (130, 220, 110))[i % 3], width=6)
        d.ellipse([46, 46, 82, 82], fill=(0, 0, 0, 0), outline=O, width=4)
    elif kind == "flower":
        for j in range(6):
            a = j * math.pi / 3
            x, y = 64 + math.cos(a) * 36, 64 + math.sin(a) * 36
            E([x - 25, y - 25, x + 25, y + 25], (190, 140, 250, 255))
        E([34, 34, 94, 94], (255, 215, 60, 255))
    elif kind == "mushroom":
        P([(42, 62), (86, 62), (92, 118), (36, 118)], (250, 240, 225, 255))
        P([(6, 72), (14, 32), (42, 10), (86, 10), (114, 32), (122, 72)], (230, 55, 55, 255))
        for x, y, r in ((38, 42, 13), (80, 30, 11), (100, 56, 9)):
            d.ellipse([x - r, y - r, x + r, y + r], fill=(255, 255, 255, 255))
    elif kind == "coin":
        E([10, 10, 118, 118], (255, 200, 40, 255), 5)
        E([28, 28, 100, 100], (255, 230, 110, 255))
        d.rounded_rectangle([56, 42, 72, 86], radius=7, fill=(215, 150, 10, 255))
    elif kind == "key":
        c = (180, 190, 205, 255)
        P([(54, 54), (74, 54), (74, 120), (54, 120)], c)
        P([(74, 82), (102, 82), (102, 98), (74, 98)], c)
        P([(74, 104), (94, 104), (94, 120), (74, 120)], c)
        E([26, 4, 102, 72], c)
        d.ellipse([48, 22, 80, 52], fill=(0, 0, 0, 0), outline=O, width=4)
    elif kind == "star":
        pts = []
        for j in range(10):
            rr = 60 if j % 2 == 0 else 28
            a = -math.pi / 2 + j * math.pi / 5
            pts.append((64 + math.cos(a) * rr, 68 + math.sin(a) * rr))
        P(pts, (255, 230, 70, 255))
        d.ellipse([46, 58, 57, 72], fill=O)
        d.ellipse([71, 58, 82, 72], fill=O)
    elif kind == "crown":
        P([(12, 108), (8, 26), (42, 62), (64, 12), (86, 62), (120, 26), (116, 108)], (255, 200, 40, 255))
        for x, col in ((36, (230, 50, 70)), (64, (60, 140, 240)), (92, (70, 195, 100))):
            E([x - 12, 76, x + 12, 100], col + (255,), 3)
    elif kind == "diamond":
        P([(32, 14), (96, 14), (122, 48), (64, 118), (6, 48)], (130, 225, 250, 255))
        for a, b in (((6, 48), (122, 48)), ((32, 14), (44, 48)), ((96, 14), (84, 48)), ((44, 48), (64, 118)),
                     ((84, 48), (64, 118))):
            d.line([a, b], fill=O, width=3)
        d.polygon([(38, 22), (58, 22), (40, 40), (24, 40)], fill=(235, 252, 255, 255))
    elif kind == "boot":
        P([(34, 10), (80, 10), (80, 66), (116, 80), (118, 110), (34, 110)], (150, 100, 60, 255))
        d.rectangle([34, 100, 118, 116], fill=O)
        for y in (28, 48):
            d.line([(58, y), (80, y)], fill=(240, 225, 190, 255), width=6)
    elif kind == "sardine":
        fish((185, 200, 215, 255), (120, 140, 165, 255))
    elif kind == "bass":
        fish((125, 175, 85, 255), (70, 120, 50, 255))
    elif kind == "goldfish":
        fish((255, 190, 30, 255), (240, 120, 20, 255), 8)
        for x, y in ((22, 18), (100, 116), (112, 10)):
            d.line([(x - 10, y), (x + 10, y)], fill=(255, 235, 90, 255), width=5)
            d.line([(x, y - 10), (x, y + 10)], fill=(255, 235, 90, 255), width=5)
    elif kind == "puffer":
        for j in range(12):
            a = j * math.pi / 6
            P([(64 + math.cos(a - .18) * 46, 64 + math.sin(a - .18) * 46),
               (64 + math.cos(a) * 62, 64 + math.sin(a) * 62),
               (64 + math.cos(a + .18) * 46, 64 + math.sin(a + .18) * 46)], (200, 150, 70, 255), 3)
        E([16, 16, 112, 112], (245, 215, 120, 255))
        for x in (40, 72):
            E([x, 42, x + 18, 60], (255, 255, 255, 255), 3)
            d.ellipse([x + 5, 47, x + 14, 56], fill=O)
        E([54, 76, 74, 96], (230, 110, 110, 255))
    elif kind == "octopus":
        c = (240, 110, 160, 255)
        for x in (18, 44, 72, 98):
            d.rounded_rectangle([x - 12, 66, x + 14, 122], radius=12, fill=c, outline=O, width=4)
        E([14, 6, 114, 100], c)
        for x in (38, 72):
            E([x, 38, x + 20, 62], (255, 255, 255, 255), 3)
            d.ellipse([x + 5, 46, x + 15, 58], fill=O)
    elif kind == "shark":
        g = (130, 150, 175, 255)
        P([(94, 64), (124, 18), (114, 64), (124, 106)], g)
        P([(44, 42), (78, 2), (88, 42)], g)
        E([4, 32, 104, 102], g)
        d.ellipse([28, 48, 40, 60], fill=O)
        P([(10, 74), (62, 74), (36, 94)], (255, 255, 255, 255), 3)
        for x in (18, 30, 42, 54):
            d.polygon([(x - 6, 76), (x + 6, 76), (x, 88)], fill=(215, 60, 70, 255))
    out = _ICONS[key] = im.resize((size, size), RESAMPLE)
    return out


def collection_image(items, counts):
    cols, cw, ch = 4, 138, 132
    rows = (len(items) + cols - 1) // cols
    im = Image.new("RGBA", (cols * cw + 8, rows * ch + 8), (240, 242, 247, 255))
    d = ImageDraw.Draw(im)
    f = _font()
    for i, it in enumerate(items):
        x, y = 4 + (i % cols) * cw, 4 + (i // cols) * ch
        n = counts.get(it[0], 0)
        d.rounded_rectangle([x + 3, y + 3, x + cw - 3, y + ch - 3], radius=12,
                            fill=(255, 255, 255, 255) if n else (226, 229, 236, 255))
        ic = fun_icon(it[0], 72)
        if not n:                                    # not found yet: show a silhouette
            sil = Image.new("RGBA", ic.size, (165, 170, 182, 255))
            sil.putalpha(ic.getchannel("A"))
            ic = sil
        im.alpha_composite(ic, (x + (cw - 72) // 2, y + 10))
        d.text((x + cw // 2, y + 97), it[1] if n else "???", font=f, fill=(40, 40, 55, 255), anchor="mm")
        if n:
            d.text((x + cw // 2, y + 116), "x%d" % n, font=f, fill=(120, 125, 140, 255), anchor="mm")
    return im


FISH_W, FISH_H = 300, 250


def fishing_scene(phase, t, hand_y, catch=None, msg=""):
    """The rod, line, water and bobber. The pet sits just right of this picture, hand_y above its bottom."""
    W, H = FISH_W, FISH_H
    im = Image.new("RGBA", (W, H), (0, 0, 0, 0))
    d = ImageDraw.Draw(im)
    wy = H - 24
    d.ellipse([8, wy - 16, 196, H - 2], fill=(95, 175, 235, 215), outline=(35, 100, 170, 255), width=3)
    for i in range(2):
        u = (t * 0.45 + i * 0.5) % 1.0
        r = 16 + u * 62
        d.ellipse([100 - r, wy - r * 0.16, 100 + r, wy + r * 0.16], outline=(225, 245, 255, int(210 * (1 - u))), width=2)
    hand = (W - 6, H - hand_y)
    tip = (162, max(46, H - hand_y - 92) + (9 * abs(math.sin(t * 18)) if phase == "bite" else 0))
    d.line([hand, tip], fill=(125, 80, 35, 255), width=5)
    if phase == "catch":
        bx, by = 138, int(tip[1] + 50 + 5 * math.sin(t * 4))
        d.line([tip, (bx, by - 26)], fill=(70, 70, 80, 255), width=2)
        im.alpha_composite(fun_icon(catch[0], 76, t), (bx - 38, by - 32))
    else:
        bx = 100
        by = wy + (11 + 4 * math.sin(t * 22) if phase == "bite" else 3 * math.sin(t * 2.2))
        d.line([tip, (bx, by - 12)], fill=(70, 70, 80, 255), width=2)
        d.pieslice([bx - 12, by - 13, bx + 12, by + 11], 180, 360, fill=(230, 50, 55, 255), outline=(60, 20, 20, 255))
        if phase != "bite":
            d.pieslice([bx - 12, by - 13, bx + 12, by + 11], 0, 180, fill=(255, 255, 255, 255), outline=(60, 20, 20, 255))
        else:
            k = 30 + 4 * math.sin(t * 14)
            cx, cy = 100, wy - 68
            d.ellipse([cx - k, cy - k, cx + k, cy + k], fill=(255, 225, 50, 255), outline=(190, 60, 20, 255), width=4)
            d.rounded_rectangle([cx - 5, cy - 19, cx + 5, cy + 6], radius=4, fill=(190, 40, 20, 255))
            d.ellipse([cx - 6, cy + 11, cx + 6, cy + 23], fill=(190, 40, 20, 255))
    if msg:
        f = _font(msg)
        bb = d.textbbox((W // 2 - 20, 20), msg, font=f, anchor="mm")
        d.rounded_rectangle([bb[0] - 10, bb[1] - 7, bb[2] + 10, bb[3] + 7], radius=12,
                            fill=(255, 255, 255, 245), outline=(55, 55, 55, 255), width=2)
        d.text((W // 2 - 20, 20), msg, font=f, fill=(25, 25, 25, 255), anchor="mm")
    return Entry(im)


def weighted(items):
    return random.choices(items, weights=[it[2] for it in items])[0]


class ClickCatcher:
    """A nearly invisible window that takes the clicks, so they don't land on the app or taskbar underneath."""

    def __init__(self, app, left, top, w, h, on_click, on_cancel):
        self.win = tk.Toplevel(app.root)
        self.win.overrideredirect(True)
        self.win.geometry("%dx%d+%d+%d" % (w, h, left, top))
        self.win.configure(bg="black", cursor="hand2")
        self.win.attributes("-topmost", True)
        self.win.attributes("-alpha", 0.01)
        self.win.bind("<Button-1>", lambda e: on_click())
        self.win.bind("<Button-3>", lambda e: on_cancel())

    def destroy(self):
        try:
            self.win.destroy()
        except tk.TclError:
            pass


class FunAct:
    """Something one pet is busy with. While it runs, pet.fun points here and it decides where the pet goes."""
    secret = False          # True: no bubbles, effects or reactions that would give the pet away
    angle = 0.0

    def __init__(self, fun, pet, now):
        self.fun, self.app, self.pet, self.t0, self.done = fun, fun.app, pet, now, False
        self.phase, self.pt = "", now
        pet.fun = self
        pet.dock = pet.ledge = pet.pz = pet.ftarget = pet.act = pet.react = None
        pet.sit_until = pet.dance_until = 0.0

    def to(self, phase, now):
        self.phase, self.pt = phase, now

    def move(self, pet, env, dt):
        pass

    def step(self, env):
        pass

    def close(self):
        pass

    def status(self):
        return ""


class GiftRun(FunAct):
    def __init__(self, fun, pet, now):
        FunAct.__init__(self, fun, pet, now)
        self.item, self.win, self.ent = None, None, None
        a = self.app
        left = pet.x - a.ox < a.ox + a.sw - pet.x
        self.exit = (a.ox - pet.w - 60 if left else a.ox + a.sw + pet.w + 60, pet.y)
        self.to("out", now)
        pet.say("Be right back!", 2, force=True)

    def move(self, pet, env, dt):
        if self.phase == "out":
            pet._linear(self.exit[0], self.exit[1], 650, dt)
        elif self.phase == "back":
            pet._linear(env.px + 80, env.py + 70, 520, dt)

    def step(self, env):
        now, p = env.now, self.pet
        age = now - self.pt
        if self.phase == "out":
            if math.hypot(self.exit[0] - p.x, self.exit[1] - p.y) < 8 or age > 12:
                self.to("away", now)
        elif self.phase == "away":
            if age > 2.5:
                self.item = weighted(self.fun.items("gifts"))
                self.ent = Entry(fun_icon(self.item[0], 52))
                self.win = self.app.new_window()
                self.to("back", now)
        elif self.phase == "back":
            if math.hypot(env.px + 80 - p.x, env.py + 70 - p.y) < 40 or age > 9:
                new = self.fun.add("gifts", self.item[0])
                got = len(self.fun.data["gifts"])
                p.say("I brought you: %s!%s (%d/%d)" % (self.item[1], " NEW!" if new else "", got, len(self.fun.items("gifts"))),
                      5, force=True)
                p.show_fx("confetti" if new else "sparkle", 3)
                play("whee")
                self.to("show", now)
        elif age > 5:
            self.done = True
        if self.win is not None:
            pic = fun_icon(self.item[0], 52, now)
            if pic is not self.ent.img:              # next frame of an animated gift
                self.ent = Entry(pic)
            left, top = int(p.x - 26), int(p.y - p.h / 2.0 - 46)
            if self.phase == "show":
                top = int(p.y + p.h / 2.0 - 20 + 4 * math.sin(now * 4))
            if self.win.entry is not self.ent or not self.win.shown:
                safe_draw(self, self.ent, left, top, 255)
            else:
                self.win.move(left, top)
            self.win.raise_top()

    def close(self):
        if self.win is not None:
            self.win.destroy()
            self.win = None

    def status(self):
        return "%s is looking for a gift..." % self.pet.cfg["name"]


class HideSeek(FunAct):
    LIMIT = 90.0

    def __init__(self, fun, pet, now):
        FunAct.__init__(self, fun, pet, now)
        self.catcher, self.edge, self.found_t = None, None, 0.0
        self.to("count", now)
        pet.say("Close your eyes... 3... 2... 1...", 3, force=True)

    def spot(self, pet, depth):
        W, H = self.fun.pick_pet()
        side = max(pet.w, pet.h)
        e, f = self.edge, self.frac
        if e == "L":
            return depth - pet.h / 2.0, side + f * (H - 2 * side)
        if e == "R":
            return W + pet.h / 2.0 - depth, side + f * (H - 2 * side)
        return side + f * (W - 2 * side), depth - pet.h / 2.0

    def depth(self, pet, now):
        d = max(26.0, 0.26 * pet.h)
        age = now - self.pt
        if age > 30:
            d *= 1.5                                 # getting easier
        if age % 7 > 6.2:                            # a little wiggle now and then
            d += 14 * abs(math.sin(age * 12))
        return d

    def move(self, pet, env, dt):
        if self.phase == "hide":
            pet.x, pet.y = self.spot(pet, self.depth(pet, env.now))
        elif self.phase == "out":
            W, H = self.fun.pick_pet()
            tx = min(max(pet.x, pet.w), W - pet.w)
            ty = min(max(pet.y, pet.h), H - pet.h)
            pet._linear(tx, ty, 500, dt)

    def step(self, env):
        now, p = env.now, self.pet
        age = now - self.pt
        if self.phase == "count":
            if age > 3:
                self.edge = random.choice("LRT")
                self.frac = random.uniform(0.15, 0.8)
                self.secret = True
                p.bubble = p.burst = p.react = None
                self.angle = {"L": -90.0, "R": 90.0, "T": 180.0}[self.edge]
                p.pang = self.angle
                p.x, p.y = self.spot(p, max(26.0, 0.26 * p.h))
                self.to("hide", now)
                x, y = p.x, p.y
                W, H = self.fun.pick_pet()
                d, half = int(max(26.0, 0.26 * p.h) * 1.5) + 16, int(p.w * 0.6) + 10
                if self.edge == "L":
                    box = (0, int(y - half), d, 2 * half)
                elif self.edge == "R":
                    box = (W - d, int(y - half), d, 2 * half)
                else:
                    box = (int(x - half), 0, 2 * half, d)
                self.catcher = ClickCatcher(self.app, *box, on_click=self.found, on_cancel=self.fun.cancel)
        elif self.phase == "hide":
            if age > self.LIMIT:
                self.reveal(now)
                p.say("You never found me! I win!", 5, force=True)
        elif self.phase == "out" and age > 4:
            self.done = True

    def reveal(self, now):
        self.close()
        self.secret, self.angle = False, 0.0
        self.to("out", now)

    def found(self):
        if self.phase != "hide":
            return
        now = time.perf_counter()
        secs = now - self.pt
        best = self.fun.data["best_seek"]
        new = best <= 0 or secs < best
        if new:
            self.fun.data["best_seek"] = round(secs, 1)
        self.app.save_soon()
        self.reveal(now)
        p = self.pet
        p.now = now
        p.say("You found me! %.1f seconds%s" % (secs, " - new record!" if new else ""), 5, force=True)
        p.show_fx("confetti", 3)
        play("whee")

    def close(self):
        if self.catcher is not None:
            self.catcher.destroy()
            self.catcher = None

    def status(self):
        if self.phase == "hide":
            return "%s is hiding! Find its ears on the edge of your main screen.  (%d s)" % (
                self.pet.cfg["name"], max(0, self.LIMIT - (time.perf_counter() - self.pt)))
        return "Hide and seek"


class Fishing(FunAct):
    def __init__(self, fun, pet, now):
        FunAct.__init__(self, fun, pet, now)
        W, H = fun.pick_pet()
        fl, l, r = self.app.floor_at(W / 2, H - 1)
        self.floor = fl
        self.tx = max(l + FISH_W + pet.w, r - max(160 + pet.w, 0.12 * (r - l)))
        self.win, self.catcher, self.fish, self.msg = None, None, None, ""
        self.wait, self.next_draw, self.points, self.last_click = 0.0, 0.0, 0, now
        self.to("walk", now)
        pet.say("Let's go fishing!", 2, force=True)

    def move(self, pet, env, dt):
        ty = self.floor - pet.h / 2.0 + 6
        if self.phase == "walk":
            pet._linear(self.tx, ty, 520, dt)
        else:
            pet.x, pet.y = self.tx, ty
            pet.hdir = "left"

    def cast(self, now, msg=""):
        self.fish, self.msg = None, msg
        self.wait = random.uniform(2.5, 7.5)
        self.to("wait", now)

    def step(self, env):
        now, p = env.now, self.pet
        age = now - self.pt
        if self.phase == "walk":
            ty = self.floor - p.h / 2.0 + 6
            if math.hypot(self.tx - p.x, ty - p.y) < 6 or age > 10:
                p.x, p.y = self.tx, ty
                self.win = self.app.new_window()
                left = int(self.tx - p.w / 2.0 - FISH_W + 14)
                self.pos = (left, int(self.floor + 6 - FISH_H))
                self.catcher = ClickCatcher(self.app, left, self.pos[1], int(FISH_W + p.w), FISH_H,
                                            on_click=self.click, on_cancel=self.fun.cancel)
                self.last_click = now
                self.cast(now, "Click when you see the !   (right-click to stop)")
            return
        if now - self.last_click > 180:
            self.done = True
            return
        if self.phase == "wait":
            if self.msg and age > 2.5:
                self.msg = ""
            if age > self.wait:
                self.fish, self.msg = weighted(self.fun.items("fish")), ""
                self.to("bite", now)
                play("boing")
        elif self.phase == "bite":
            if age > self.fish[4]:
                self.cast(now, "It got away...")
        elif self.phase == "catch" and age > 2.8:
            self.cast(now)
        if now >= self.next_draw:
            self.next_draw = now + 0.05
            hand = int(max(30, min(150, 0.38 * p.h)))
            ent = fishing_scene(self.phase, now - self.t0, hand, self.fish, self.msg)
            safe_draw(self, ent, self.pos[0], self.pos[1], 255)
            self.win.raise_top()

    def click(self):
        now = time.perf_counter()
        self.last_click = now
        p = self.pet
        p.now = now
        if self.phase == "wait":
            self.cast(now, "Too early! You scared it off")
        elif self.phase == "bite":
            f = self.fish
            new = self.fun.add("fish", f[0])
            self.fun.data["points"] += f[3]
            self.points += f[3]
            self.msg = "%s!  +%d%s" % (f[1], f[3], "  NEW!" if new else "")
            self.to("catch", now)
            p.show_fx("confetti" if new or f[3] >= 100 else "sparkle", 2.5)
            p.start_react(now, "flip" if f[3] >= 100 else "hop")
            play("whee")

    def close(self):
        if self.catcher is not None:
            self.catcher.destroy()
            self.catcher = None
        if self.win is not None:
            self.win.destroy()
            self.win = None

    def status(self):
        return "Fishing with %s.  This trip: %d points  (right-click the water to stop)" % (
            self.pet.cfg["name"], self.points)


class FunStuff:
    def __init__(self, app):
        self.app, self.cur, self.next_gift, self.windows = app, None, 0.0, {}
        self.data = self.clean(None)

    @staticmethod
    def clean(d):
        out = {"gifts": {}, "fish": {}, "points": 0, "best_seek": 0.0, "gifts_on": True, "gift_every": 15,
               "custom": {"gifts": [], "fish": []}}
        if not isinstance(d, dict):
            return out
        cus = d.get("custom") if isinstance(d.get("custom"), dict) else {}
        for key in ("gifts", "fish"):
            rows = cus.get(key) if isinstance(cus.get(key), list) else []
            for r in rows[:300]:
                if not isinstance(r, dict):
                    continue
                cid, fn = str(r.get("id", "")), str(r.get("file", ""))
                if not re.fullmatch(r"c_[0-9a-f]{12}", cid) or not fn or os.path.basename(fn.replace("\\", "/")) != fn:
                    continue
                rar = r.get("rarity") if r.get("rarity") in RARITIES else "Common"
                rec = {"id": cid, "file": fn, "name": str(r.get("name", "")).strip()[:28] or "Custom", "rarity": rar}
                if key == "fish":
                    try:
                        rec["points"] = max(1, min(100000, int(r.get("points"))))
                    except (TypeError, ValueError, OverflowError):
                        rec["points"] = FISH_RARITY[rar][1]
                out["custom"][key].append(rec)
        for key, items in (("gifts", GIFTS), ("fish", FISH)):
            src = d.get(key)
            for it in list(items) + [(r["id"],) for r in out["custom"][key]]:
                try:
                    n = int(src.get(it[0], 0)) if isinstance(src, dict) else 0
                except (TypeError, ValueError, OverflowError):
                    n = 0
                if n > 0:
                    out[key][it[0]] = min(n, 10 ** 7)
        for key, conv, lo, hi in (("points", int, 0, 10 ** 10), ("best_seek", float, 0.0, 1e5),
                                  ("gift_every", int, 2, 120)):
            try:
                out[key] = max(lo, min(hi, conv(d.get(key, out[key]))))
            except (TypeError, ValueError, OverflowError):
                pass
        out["gifts_on"] = bool(d.get("gifts_on", True))
        return out

    def items(self, key):
        """Built-in items plus the user's own, in the same tuple shape."""
        out = list(GIFTS if key == "gifts" else FISH)
        for r in self.data["custom"][key]:
            CUSTOM_ART[r["id"]] = os.path.join(CUSTOM_DIR, r["file"])
            if key == "gifts":
                out.append((r["id"], r["name"], GIFT_WEIGHTS[r["rarity"]]))
            else:
                w, _pts, secs = FISH_RARITY[r["rarity"]]
                out.append((r["id"], r["name"], w, r["points"], secs))
        return out

    def custom_add(self, key, src, name, rarity, points=None):
        """Copy an image / GIF into the app folder and register it as a new gift or fish."""
        ext = os.path.splitext(src)[1].lower()
        if ext not in ALLOWED_EXT:
            raise ValueError("Please pick a PNG, GIF, WEBP, JPG or BMP file.")
        with Image.open(src) as im:
            im.load()
        cid = "c_" + os.urandom(6).hex()
        os.makedirs(CUSTOM_DIR, exist_ok=True)
        dest = os.path.join(CUSTOM_DIR, cid + ext)
        with open(src, "rb") as a, open(dest, "wb") as b:
            b.write(a.read())
        rec = {"id": cid, "file": cid + ext}
        self.data["custom"][key].append(rec)
        self.custom_edit(key, cid, name or os.path.splitext(os.path.basename(src))[0], rarity, points)
        return cid

    def custom_edit(self, key, cid, name, rarity, points=None):
        rec = next(r for r in self.data["custom"][key] if r["id"] == cid)
        rec["name"] = (name or "").strip()[:28] or "Custom"
        rec["rarity"] = rarity if rarity in RARITIES else "Common"
        if key == "fish":
            try:
                rec["points"] = max(1, min(100000, int(points)))
            except (TypeError, ValueError, OverflowError):
                rec["points"] = FISH_RARITY[rec["rarity"]][1]
        self.items(key)
        self.app.save_soon()

    def custom_remove(self, key, cid):
        self.cancel()
        rows = self.data["custom"][key]
        rec = next(r for r in rows if r["id"] == cid)
        rows.remove(rec)
        self.data[key].pop(cid, None)
        CUSTOM_ART.pop(cid, None)
        path = os.path.join(CUSTOM_DIR, rec["file"])
        SPRITES.pop(path, None)
        try:
            os.remove(path)
        except OSError:
            pass
        self.app.save_soon()

    def manage(self, key):
        """The 'Add custom gift / fish' window."""
        wkey = "edit_" + key
        old = self.windows.pop(wkey, None)
        if old is not None:
            try:
                old.destroy()
            except tk.TclError:
                pass
        fishy = key == "fish"
        word = "fish" if fishy else "gift"
        win = self.windows[wkey] = tk.Toplevel(self.app.root)
        win.title("Custom %s" % ("fish" if fishy else "gifts"))
        win.resizable(False, False)
        f = ttk.Frame(win, padding=10)
        f.pack()
        ttk.Label(f, text="Your custom %s" % ("fish" if fishy else "gifts"), font=("", 10, "bold")).grid(
            row=0, column=0, sticky="w")
        lb = tk.Listbox(f, width=24, height=11, exportselection=False)
        lb.grid(row=1, column=0, rowspan=8, sticky="ns", padx=(0, 12))
        pic = tk.Label(f, bd=0)
        pic.grid(row=1, column=1, columnspan=2)
        name_v, rar_v, pts_v = tk.StringVar(), tk.StringVar(value="Common"), tk.StringVar(value="10")
        ttk.Label(f, text="Name").grid(row=2, column=1, sticky="w", pady=2)
        ttk.Entry(f, textvariable=name_v, width=20).grid(row=2, column=2, sticky="w")
        ttk.Label(f, text="Rarity").grid(row=3, column=1, sticky="w", pady=2)
        cb = ttk.Combobox(f, textvariable=rar_v, values=RARITIES, state="readonly", width=17)
        cb.grid(row=3, column=2, sticky="w")
        if fishy:
            ttk.Label(f, text="Points").grid(row=4, column=1, sticky="w", pady=2)
            tk.Spinbox(f, from_=1, to=100000, textvariable=pts_v, width=8).grid(row=4, column=2, sticky="w")
            cb.bind("<<ComboboxSelected>>", lambda e: pts_v.set(str(FISH_RARITY[rar_v.get()][1])))
        msg = ttk.Label(f, foreground="gray", wraplength=270, justify="left", text=(
            "Press Add image / GIF to make a new %s. To change one, click it in the list, edit it and "
            "press Save changes. Pictures with a transparent background look best." % word))
        msg.grid(row=7, column=1, columnspan=2, sticky="w", pady=6)

        def rows():
            return self.data["custom"][key]

        def current():
            sel = lb.curselection()
            return rows()[sel[0]] if sel and sel[0] < len(rows()) else None

        def fill(select=None):
            lb.delete(0, "end")
            for i, r in enumerate(rows()):
                lb.insert("end", "%s  (%s)" % (r["name"], r["rarity"]))
                if r["id"] == select:
                    lb.selection_set(i)
                    lb.see(i)
            show()

        def show(*_):
            r = current()
            if r is None:
                pic.config(image="")
                pic.image = None
                return
            name_v.set(r["name"])
            rar_v.set(r["rarity"])
            if fishy:
                pts_v.set(str(r["points"]))
            self.items(key)
            if ImageTk is not None:
                pic.image = ImageTk.PhotoImage(fun_icon(r["id"], 96))
                pic.config(image=pic.image)

        def add():
            paths = filedialog.askopenfilenames(parent=win, title="Choose images or GIFs", filetypes=[
                ("Images", "*.png *.gif *.webp *.jpg *.jpeg *.bmp *.apng"), ("All files", "*.*")])
            last = None
            for path in paths:
                try:
                    last = self.custom_add(key, path, "", rar_v.get(), pts_v.get())
                except Exception as e:
                    messagebox.showerror("Can't use that file", "%s\n\n%s" % (path, e), parent=win)
            if last:
                fill(last)

        def save():
            r = current()
            if r is None:
                messagebox.showinfo("Save changes", "Click a %s in the list first." % word, parent=win)
                return
            self.custom_edit(key, r["id"], name_v.get(), rar_v.get(), pts_v.get())
            fill(r["id"])

        def remove():
            r = current()
            if r is None:
                messagebox.showinfo("Remove", "Click a %s in the list first." % word, parent=win)
            elif messagebox.askyesno("Remove", "Remove %s?" % r["name"], parent=win):
                self.custom_remove(key, r["id"])
                fill()

        lb.bind("<<ListboxSelect>>", show)
        btns = ttk.Frame(f)
        btns.grid(row=6, column=1, columnspan=2, sticky="w", pady=(8, 0))
        for text, cmd in (("Add image / GIF...", add), ("Save changes", save), ("Remove", remove)):
            ttk.Button(btns, text=text, command=cmd).pack(side="left", padx=2)
        fill()

    def add(self, key, item):
        new = item not in self.data[key]
        self.data[key][item] = self.data[key].get(item, 0) + 1
        self.app.save_soon()
        return new

    def primary(self):
        if IS_WIN:
            return u32.GetSystemMetrics(0), u32.GetSystemMetrics(1)
        return self.app.sw, self.app.sh

    def pick_pet(self):
        ok = [p for p in self.app.pets if p.cfg["visible"]]
        sel = self.app.selected()
        return sel if sel in ok else (ok[0] if ok else None)

    def start(self, cls, pet=None, quiet=False):
        a = self.app
        pet = pet or self.pick_pet()
        if pet is None or a.hidden or a.paused:
            if not quiet:
                messagebox.showinfo("Fun", "Show at least one pet first (and make sure pets aren't paused).")
            return
        self.cancel()
        if a.game:
            a.game_stop()
        now = time.perf_counter()
        pet.now = now
        self.cur = cls(self, pet, now)

    def cancel(self):
        act, self.cur = self.cur, None
        if act is not None:
            act.close()
            if act.pet.fun is act:
                act.pet.fun = None

    def tick(self, env):
        a, act, now = self.app, self.cur, env.now
        if act is not None:
            p = act.pet
            if (act.done or p not in a.pets or not p.cfg["visible"] or env.hidden or env.paused
                    or p.grab is not None or a.game):
                self.cancel()
            else:
                act.step(env)
            return
        d = self.data
        if not self.next_gift:
            self.next_gift = now + gift_wait()
        if not d["gifts_on"] or now < self.next_gift:
            return
        if env.hidden or env.paused or env.quiet or env.focus_perch or a.game or env.toys or env.treats:
            return
        free = [p for p in a.pets if p.cfg["visible"] and p.on_screen and p.grab is None and p.thrown is None
                and not p.dock and p.state in ("follow", "idle", "wander", "perch", "ledge")]
        if free:
            self.next_gift = 0.0
            self.start(GiftRun, random.choice(free), quiet=True)

    # ---- settings UI (top of the Games tab)
    def build(self, f):
        def head(text):
            ttk.Label(f, text=text, font=("", 10, "bold")).pack(anchor="w", pady=(4, 0))

        def note(text):
            ttk.Label(f, text=text, foreground="gray", wraplength=520, justify="left").pack(anchor="w")

        def row(*buttons):
            r = ttk.Frame(f)
            r.pack(anchor="w", pady=3)
            for text, cmd in buttons:
                ttk.Button(r, text=text, command=cmd).pack(side="left", padx=2)

        head("Gifts")
        note("Every so often a pet runs off and comes back with something. Can you collect them all?")
        row(("Get a gift now", lambda: self.start(GiftRun)), ("Gift collection", lambda: self.show("gifts")),
            ("Add custom gift", lambda: self.manage("gifts")))
        self.on_var = tk.BooleanVar(value=True)
        ttk.Checkbutton(f, text="Pets bring gifts by themselves", variable=self.on_var,
                        command=self.changed).pack(anchor="w")
        note("Gifts arrive at random times, about 10 in an 8-hour day. Petting, feeding and your "
             "daily-goal streak bring more.")
        head("Hide and seek")
        note("Your pet hides off the edge of your main screen with only its ears showing. Find it and click the ears.")
        row(("Play hide and seek", lambda: self.start(HideSeek)),)
        head("Fishing")
        note("Your pet sits on the taskbar with a rod. Wait for the ! and click the water fast. "
             "Rarer fish are worth more, and give you less time.")
        row(("Go fishing", lambda: self.start(Fishing)), ("Fish collection", lambda: self.show("fish")),
            ("Add custom fish", lambda: self.manage("fish")))
        row(("Stop", self.cancel),)
        self.lbl = ttk.Label(f, justify="left", wraplength=520)
        self.lbl.pack(anchor="w", pady=(2, 0))
        ttk.Separator(f).pack(fill="x", pady=8)

    def load_ui(self):
        self.on_var.set(self.data["gifts_on"])

    def changed(self):
        if self.app.loading_ui:
            return
        self.data["gifts_on"] = bool(self.on_var.get())
        self.app.save_soon()

    def refresh(self):
        d = self.data
        text = "Gifts found: %d/%d     Fish caught: %d/%d kinds, %d points" % (
            len(d["gifts"]), len(self.items("gifts")), len(d["fish"]), len(self.items("fish")), d["points"])
        if d["best_seek"] > 0:
            text += "     Fastest find: %.1f s" % d["best_seek"]
        if self.cur is not None and self.cur.status():
            text = self.cur.status() + "\n" + text
        self.lbl.config(text=text)

    def show(self, key):
        if ImageTk is None:
            return
        old = self.windows.pop(key, None)
        if old is not None:
            try:
                old.destroy()
            except tk.TclError:
                pass
        items = self.items(key)
        win = self.windows[key] = tk.Toplevel(self.app.root)
        win.title("%s  (%d/%d)" % ("Gift collection" if key == "gifts" else "Fish collection",
                                   len(self.data[key]), len(items)))
        win.resizable(False, False)
        photo = ImageTk.PhotoImage(collection_image(items, self.data[key]).convert("RGB"))
        h = min(photo.height(), 560)
        cv = tk.Canvas(win, width=photo.width(), height=h, highlightthickness=0,
                       scrollregion=(0, 0, photo.width(), photo.height()))
        cv.image = photo
        cv.create_image(0, 0, image=photo, anchor="nw")
        if photo.height() > h:
            sb = ttk.Scrollbar(win, orient="vertical", command=cv.yview)
            cv.configure(yscrollcommand=sb.set)
            sb.pack(side="right", fill="y")
            cv.bind("<MouseWheel>", lambda e: cv.yview_scroll(-1 if e.delta > 0 else 1, "units"))
        cv.pack(side="left")


class ScrollFrame(ttk.Frame):
    """A vertically scrolling container; put widgets into .inner"""

    def __init__(self, parent):
        ttk.Frame.__init__(self, parent)
        self.cv = tk.Canvas(self, highlightthickness=0)
        sb = ttk.Scrollbar(self, orient="vertical", command=self.cv.yview)
        self.inner = ttk.Frame(self.cv)
        self.inner.bind("<Configure>", lambda e: self.cv.configure(scrollregion=self.cv.bbox("all")))
        self._win = self.cv.create_window((0, 0), window=self.inner, anchor="nw")
        self.cv.bind("<Configure>", lambda e: self.cv.itemconfigure(self._win, width=e.width))
        self.cv.configure(yscrollcommand=sb.set)
        self.cv.pack(side="left", fill="both", expand=True)
        sb.pack(side="right", fill="y")
        for w in (self.cv, self.inner):
            w.bind("<Enter>", self._on)
            w.bind("<Leave>", self._off)

    def _on(self, _e=None):
        self.cv.bind_all("<MouseWheel>", self._wheel)
        self.cv.bind_all("<Button-4>", lambda e: self.cv.yview_scroll(-2, "units"))
        self.cv.bind_all("<Button-5>", lambda e: self.cv.yview_scroll(2, "units"))

    def _off(self, _e=None):
        for ev in ("<MouseWheel>", "<Button-4>", "<Button-5>"):
            self.cv.unbind_all(ev)

    def _wheel(self, e):
        self.cv.yview_scroll(-1 if e.delta > 0 else 1, "units")


class App:
    def __init__(self, minimized=False):
        self.root = (TkinterDnD.Tk if HAVE_DND else tk.Tk)()
        self.root.title("Pet Cursor Studio")
        try:                                                  # window / taskbar icon (same cat as the .exe)
            self._app_icon = ImageTk.PhotoImage(make_app_icon(64))
            self.root.iconphoto(True, self._app_icon)
        except Exception as e:
            log("window icon failed: %s" % e)
        self.root.geometry("980x720")
        self.root.minsize(940, 700)
        try:                                          # 15 tabs: slim paddings so every name fits
            ttk.Style().configure("TNotebook.Tab", padding=(4, 2), font=("", 8))
        except tk.TclError:
            pass
        self.pets, self.treats, self.toys = [], [], []
        self.social, self.played = Social(self), {}
        self.fun = FunStuff(self)
        self.q = queue.Queue()
        self.hidden = self.paused = False
        self.treat_overlay, self.treat_job = None, None
        self.settings = {"hotkeys": True, "sound": True,
                         "reminders": copy.deepcopy(DEFAULT_REMINDERS),
                         "update_repo": DEFAULT_UPDATE_REPO, "update_check": True, "pack_repo": DEFAULT_PACK_REPO,
                         "sprite_quality": "balanced",
                         "author": "", "shared": {},
                         "focus_work": 25, "focus_break": 5, "focus_quiet": True, "focus_perch": True,
                         "best_catch": 0, "best_rain": 0, "alive": dict(DEFAULT_ALIVE),
                         "focus_msgs": dict(DEFAULT_FOCUS_MSGS),
                         "pc": copy.deepcopy(DEFAULT_PC)}
        self.pc = PCMonitor(lambda: self.settings["pc"])
        self.pc_prev = {}
        self.stats = {k: 0.0 for k in STAT_NAMES}
        self.hats = default_hats()
        self.daily = default_daily()
        self.diary, self.keys_seen = default_diary(), 0
        self.flakes, self.fws, self.cake, self.fw_show = [], [], None, None
        self.snow_next = self.snow_force = self.fw_step = 0.0
        self.alive_slow = self.alive_fast = self.cake_flip = 0.0
        self.paws, self.paw_pool, self.fg_hwnd = [], [], 0
        self.game, self.rain = None, []
        self.unlocked, self.focus, self.ach_tick = [], None, 0.0
        self.trash, self.recent = [], []
        self.app_owner = None            # pet whose own app settings are live right now (None = yours)
        self.last_win = 0.0
        self.last_rem = [time.perf_counter()] * N_REMINDERS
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
        self.pc.start()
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
        if self.settings["update_check"]:
            self.root.after(9000, self.check_pack_updates)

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
        ttk.Label(left, text="Your pets   (\u25cf on  \u25cb off)", font=("", 11, "bold")).pack(anchor="w")
        self.listbox = tk.Listbox(left, width=26, height=6, exportselection=False)
        self.listbox.pack(fill="y", expand=True, pady=4)
        self.listbox.bind("<<ListboxSelect>>", lambda e: (self.on_select(), self.use_app_profile(self.selected())))
        # ---- enable / disable pets  (● = on, ○ = off)
        self.listbox.bind("<Double-Button-1>", lambda e: self.toggle_selected_enabled())
        self.listbox.bind("<Button-2>" if IS_MAC else "<Button-3>", self.list_right_click)
        self.list_menu = tk.Menu(self.listbox, tearoff=0)
        self.list_menu.add_command(label="Enable / disable", command=self.toggle_selected_enabled)
        self.list_menu.add_separator()
        self.list_menu.add_command(label="Enable all pets", command=lambda: self.set_all_enabled(True))
        self.list_menu.add_command(label="Disable all pets", command=lambda: self.set_all_enabled(False))
        self.enable_btn = ttk.Button(left, text="Disable selected pet", command=self.toggle_selected_enabled)
        self.enable_btn.pack(fill="x", pady=2)
        er = ttk.Frame(left)
        er.pack(fill="x", pady=(0, 8))
        self.enable_all_btn = ttk.Button(er, text="Enable all", width=10, command=lambda: self.set_all_enabled(True))
        self.enable_all_btn.pack(side="left", expand=True, fill="x", padx=(0, 1))
        self.disable_all_btn = ttk.Button(er, text="Disable all", width=10, command=lambda: self.set_all_enabled(False))
        self.disable_all_btn.pack(side="left", expand=True, fill="x", padx=(1, 0))
        for text, cmd in (("Add image / GIF…", self.add_pet), ("Pet gallery…", self.open_gallery),
                          ("Duplicate", self.duplicate), ("Remove", self.remove),
                          ("Undo remove", self.undo_remove),
                          ("Import pet pack…", self.do_import), ("Share / export pack…", self.do_export)):
            ttk.Button(left, text=text, command=cmd).pack(fill="x", pady=2)
        self.own_app_var = tk.BooleanVar(value=False)
        ttk.Checkbutton(left, text="This pet has its own\napp settings", variable=self.own_app_var,
                        command=self.toggle_own_app).pack(fill="x", pady=2)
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
        for t in ("Look", "Sprites", "Wardrobe", "Goals", "Movement", "Stay", "Behaviour", "Reactions", "Life", "Speech", "Focus", "Games", "Alive", "PC", "App"):
            f = ttk.Frame(nb, padding=8)
            nb.add(f, text=t)
            tabs[t] = f
        self.build_stay_tab(tabs["Stay"], nb, tabs)
        self.build_rx_tab(tabs["Reactions"], nb, tabs)

        sfl = ScrollFrame(tabs["Look"])
        sfl.pack(fill="both", expand=True)
        f = sfl.inner
        self.slider(f, "scale", "Size (%)", 5, 500)
        self.slider(f, "opacity", "Opacity (%)", 10, 100)
        self.slider(f, "tilt", "Lean into motion (°)", 0, 45)
        self.slider(f, "trail", "Trail length", 0, 10)
        for k, t in (("shadow", "Soft shadow under pet"), ("wobble", "Waddle while moving"),
                     ("pixel", "Pixel-art sharp scaling"),
                     ("flip", "Mirror image to face the direction it moves"),
                     ("faces_right", "Original image faces RIGHT (untick if it faces left)"),
                     ("visible", "Enabled (this pet is shown on screen)")):
            self.check(f, k, t)
        ttk.Separator(f).pack(fill="x", pady=6)
        ttk.Label(f, text="Colour  (one sprite, many pets)", font=("", 10, "bold")).pack(anchor="w")
        self.slider(f, "tint_hue", "Hue shift (°)", -180, 180)
        self.slider(f, "tint_sat", "Saturation (%)", 0, 200)
        self.slider(f, "tint_bright", "Brightness (%)", 30, 170)
        self.slider(f, "tint_amt", "Colour overlay (%)", 0, 100)
        row = ttk.Frame(f)
        row.pack(fill="x", pady=3)
        ttk.Label(row, text="Overlay colour", width=22).pack(side="left")
        self.tint_sw = tk.Label(row, width=4, relief="sunken", bg="#d9d9d9")
        self.tint_sw.pack(side="left", padx=(0, 6))
        ttk.Button(row, text="Pick colour...", command=self.tint_pick).pack(side="left")
        ttk.Button(row, text="No overlay", command=self.tint_clear_overlay).pack(side="left", padx=4)
        row = ttk.Frame(f)
        row.pack(fill="x", pady=3)
        ttk.Button(row, text="Random colour", command=self.tint_random).pack(side="left")
        ttk.Button(row, text="Original colours", command=self.tint_reset).pack(side="left", padx=4)
        ttk.Button(row, text="Recoloured copy", command=self.tint_copy).pack(side="left")
        ttk.Label(f, foreground="gray", wraplength=520, justify="left",
                  text="Hue shift recolours coloured sprites; for white or grey ones use the colour overlay. "
                       "Hats and accessories keep their own colours. 'Recoloured copy' duplicates this pet "
                       "with a new random colour.").pack(anchor="w", pady=2)

        spf = ScrollFrame(tabs["Sprites"])
        spf.pack(fill="both", expand=True)
        f = spf.inner
        ttk.Label(f, foreground="gray", wraplength=480,
                  text="Only 'Main' is required. Everything else is optional — missing ones fall back "
                       "to Main (mirrored when needed). Any image or GIF works.").pack(anchor="w", pady=(0, 6))
        for slot, label in SLOTS:
            if slot == POSE_SLOTS[0][0]:
                ttk.Separator(f).pack(fill="x", pady=6)
                ttk.Label(f, text="More poses", font=("", 10, "bold")).pack(anchor="w")
                ttk.Label(f, foreground="gray", wraplength=480, text=(
                    "Optional. When one isn't set, the pet just uses its normal sprites (Reaction, Idle, "
                    "Main...) for that moment.")).pack(anchor="w", pady=(0, 4))
            row = ttk.Frame(f)
            row.pack(fill="x", pady=1)
            ttk.Label(row, text=label, width=22).pack(side="left")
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
                     width=10).pack(side="left", padx=4)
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
        row = ttk.Frame(f)
        row.pack(fill="x", pady=2)
        ttk.Label(row, text="Walking style", width=22).pack(side="left")
        self.vars["walk"] = tk.StringVar()
        cb = ttk.Combobox(row, textvariable=self.vars["walk"], values=WALKS, state="readonly", width=10)
        cb.pack(side="left")
        cb.bind("<<ComboboxSelected>>", self.on_change)
        self.check(f, "flee", "Runs away when another pet is chasing it (game of tag)")

        bsf = ScrollFrame(tabs["Behaviour"])
        bsf.pack(fill="both", expand=True)
        f = bsf.inner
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
        cb = ttk.Combobox(row, textvariable=ev, values=EFFECT_CHOICES, state="readonly", width=10)
        cb.pack(side="left")
        cb.bind("<<ComboboxSelected>>", self.on_change)
        ttk.Button(row, text="Test", width=5, command=self.test_reaction).pack(side="left", padx=6)
        row = ttk.Frame(f)
        row.pack(fill="x", pady=2)
        ttk.Label(row, text="Effect when petted", width=18).pack(side="left")
        xv = tk.StringVar()
        self.vars["pet_fx"] = xv
        cb = ttk.Combobox(row, textvariable=xv, values=list(PET_FX), state="readonly", width=10)
        cb.pack(side="left")
        cb.bind("<<ComboboxSelected>>", self.on_change)
        ttk.Button(row, text="Test", width=5, command=self.test_pet_fx).pack(side="left", padx=6)
        ttk.Label(f, foreground="gray", wraplength=480, justify="left", text=(
            "It also reacts by itself: click it 6 times fast and it gets dizzy, treats make it sparkle, "
            "a throw leaves it seeing stars, and waking up surprises it.")).pack(anchor="w", pady=(2, 0))
        ttk.Separator(f).pack(fill="x", pady=6)
        self.check(f, "treats", "Runs to treats and eats them (Ctrl+Alt+Shift+T drops one)")

        lsf = ScrollFrame(tabs["Life"])
        lsf.pack(fill="both", expand=True)
        f = lsf.inner
        self.check(f, "needs_on", "Needs & mood: gets hungry, bored and tired")
        ttk.Label(f, foreground="gray", wraplength=520, justify="left",
                  text="Treats feed it, clicking or resting the cursor on it cheers it up, sleeping "
                       "restores energy. When Joy is very low it sulks and moves slowly. "
                       "Meters show beside the preview.").pack(anchor="w", pady=(0, 4))
        ttk.Separator(f).pack(fill="x", pady=6)
        self.check(f, "fidget_on", "Little fidgets while idle (uses the 'Fidget' sprite if you set one)")
        self.check(f, "mood_fx", "Mood effects: hearts when happy or petted, sweat drop when hungry or sad")
        self.check(f, "night_on", "Sleeps early at night")
        self.slider(f, "night_from", "   Night starts (hour, 0-23)", 0, 23)
        self.slider(f, "night_to", "   Night ends (hour, 0-23)", 0, 23)
        ttk.Separator(f).pack(fill="x", pady=6)
        self.check(f, "flock_on", "Flock: wanders together with other flock pets (the first one in the list leads)")
        self.check(f, "pounce_on", "Stalks and pounces on the cursor when you stop moving it")
        self.slider(f, "pounce_after", "   Starts stalking after cursor still (s)", 3, 120)
        ttk.Separator(f).pack(fill="x", pady=6)
        self.check(f, "perch_on", "Sits on top of your active window")
        self.check(f, "perch_always", "   ...even while I move the mouse (follows the window when it moves)")
        self.slider(f, "perch_after", "   Climb after still (s)", 2, 120)
        ttk.Label(f, foreground="gray", wraplength=480, justify="left", text=(
            "Choose the spot: Alt-drag a pet along the top edge of your window and let go. It stays there. "
            "Drag it off the edge to release it.")).pack(anchor="w")
        row = ttk.Frame(f)
        row.pack(fill="x", pady=(4, 0))
        ttk.Label(row, foreground="gray", wraplength=400, justify="left", text=(
            "Docking: Alt-drag a pet onto a window's title bar and let go. It rides along on that "
            "window wherever you move it. Alt-drag it away to undock.")).pack(side="left")
        ttk.Button(row, text="Undock", command=self.undock).pack(side="left", padx=6)
        ttk.Separator(f).pack(fill="x", pady=6)
        self.check(f, "ledge_on", "Walks along the taskbar and window edges when I stop moving")
        self.slider(f, "ledge_after", "   Starts after cursor still (s)", 1, 120)
        self.check(f, "ledge_win", "   ...also along the top edge of my active window")
        ttk.Label(f, foreground="gray", wraplength=520, justify="left", text=(
            "If the window a pet is standing on (perched, docked or walking its edge) is closed or "
            "minimised, the pet falls down to the taskbar.")).pack(anchor="w", pady=2)
        self.check(f, "prints_on", "Leaves paw prints behind as it walks (they fade away)")
        self.slider(f, "print_life", "   Prints last (s)", 2, 40)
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
        ttk.Separator(f).pack(fill="x", pady=6)
        ttk.Label(f, foreground="gray", wraplength=520, justify="left", text=(
            "Tricks (all pets): press Ctrl+Alt+Shift + 1 roll, 2 dance, 3 sit, 4 speak - or click:")
                  ).pack(anchor="w")
        tr = ttk.Frame(f)
        tr.pack(fill="x", pady=2)
        for i, (nm, lab) in enumerate((("roll", "1 Roll"), ("dance", "2 Dance"), ("sit", "3 Sit"),
                                       ("speak", "4 Speak"))):
            ttk.Button(tr, text=lab, width=9, command=lambda n=nm: self.do_trick(n)).pack(side="left", padx=2)
        cl = ttk.Frame(f)
        cl.pack(fill="x", pady=(6, 0))
        ttk.Button(cl, text="Make a conga line", command=lambda: self.conga(True)).pack(side="left", padx=2)
        ttk.Button(cl, text="Everyone follows the cursor", command=lambda: self.conga(False)).pack(side="left", padx=2)

        sf = ScrollFrame(tabs["Speech"])
        sf.pack(fill="both", expand=True)
        f = sf.inner
        pr = ttk.Frame(f)
        pr.pack(fill="x", pady=(0, 6))
        ttk.Label(pr, text="Personality").pack(side="left")
        self.pers_cb = ttk.Combobox(pr, values=list(PERSONALITIES), state="readonly", width=18)
        self.pers_cb.set(list(PERSONALITIES)[0])
        self.pers_cb.pack(side="left", padx=4)
        ttk.Button(pr, text="Apply", command=self.apply_personality).pack(side="left")
        ttk.Label(pr, text="(sets speed, distance and all the lines below)", foreground="gray").pack(side="left", padx=6)
        self.check(f, "speech", "Show speech bubbles for this pet")
        ttk.Label(f, foreground="gray", wraplength=480, justify="left", text=(
            "Type what this pet says for each event. Put | between several options and one is "
            "picked at random. Leave a line empty to keep that event silent. {name} becomes the "
            "pet's name. Any language works (Latin, Greek, Cyrillic, Chinese...); plain symbols like "
            "<3 work best instead of emoji.")).pack(anchor="w", pady=(0, 6))
        self.say_vars, self.say_snd_btns = {}, {}
        for key, label, _d in EVENTS:
            row = ttk.Frame(f)
            row.pack(fill="x", pady=1)
            ttk.Label(row, text=label, width=24).pack(side="left")
            sv = tk.StringVar()
            self.say_vars[key] = sv
            en = ttk.Entry(row, textvariable=sv, width=30)
            en.pack(side="left", padx=2)
            en.bind("<KeyRelease>", lambda e, k=key: self.on_say_edit(k))
            ttk.Button(row, text="Test", width=5, command=lambda k=key: self.test_say(k)).pack(side="left")
            sb = ttk.Button(row, text="Sound", width=8, command=lambda k=key: self.say_snd_pick(k))
            sb.pack(side="left", padx=(4, 0))
            ttk.Button(row, text="x", width=2, command=lambda k=key: self.say_snd_clear(k)).pack(side="left")
            self.say_snd_btns[key] = sb
        ttk.Label(f, foreground="gray", wraplength=480, justify="left", text=(
            "Sound: pick your own .wav / .mp3 / .ogg for a line (it replaces the pet's usual sound for that "
            "event). It plays when the bubble appears and stops when the bubble disappears. 'Sound \u2713' means "
            "one is set; x removes it.")).pack(anchor="w", pady=(4, 0))
        ttk.Button(f, text="Reset this pet's lines to defaults", command=self.reset_says).pack(anchor="w", pady=6)
        ttk.Separator(f).pack(fill="x", pady=8)
        ttk.Label(f, text="Voice", font=("", 10, "bold")).pack(anchor="w")
        self.slider(f, "voice_pitch", "Voice pitch (%)", 50, 200)
        ttk.Label(f, foreground="gray", wraplength=480, justify="left", text=(
            "Give this pet its own voice: change the pitch of the built-in sounds, or choose your own .wav, .mp3 or .ogg "
            "files of any length. A pet's voice travels inside its exported pet pack.")).pack(anchor="w", pady=(0, 4))
        self.voice_lbls = {}
        for kind in VOICE_KINDS:
            row = ttk.Frame(f)
            row.pack(fill="x", pady=1)
            ttk.Label(row, text=VOICE_LABELS[kind], width=24).pack(side="left")
            lbl = ttk.Label(row, width=20, foreground="gray")
            lbl.pack(side="left")
            ttk.Button(row, text="Choose...", width=9, command=lambda k=kind: self.voice_pick(k)).pack(side="left", padx=2)
            ttk.Button(row, text="Test", width=5, command=lambda k=kind: self.voice_test(k)).pack(side="left")
            ttk.Button(row, text="Clear", width=5, command=lambda k=kind: self.voice_clear(k)).pack(side="left", padx=2)
            self.voice_lbls[kind] = lbl
        ttk.Separator(f).pack(fill="x", pady=6)
        ttk.Label(f, text="Reminders (said by your first visible pet, for all pets)",
                  font=("", 10, "bold")).pack(anchor="w")
        self.rem_vars = []
        for i in range(N_REMINDERS):
            row = ttk.Frame(f)
            row.pack(fill="x", pady=2)
            ttk.Label(row, text="Every").pack(side="left")
            mv = tk.IntVar(value=0)
            sb = tk.Spinbox(row, from_=0, to=480, width=5, textvariable=mv, command=self.on_app_setting)
            sb.pack(side="left", padx=4)
            sb.bind("<KeyRelease>", lambda e: self.on_app_setting())
            ttk.Label(row, text="min (0 = off) say").pack(side="left")
            tv = tk.StringVar(value=DEFAULT_REMINDERS[i]["text"])
            en = ttk.Entry(row, textvariable=tv, width=30)
            en.pack(side="left", padx=4)
            en.bind("<KeyRelease>", lambda e: self.on_app_setting())
            self.rem_vars.append((mv, tv))

        self.nb, self.tabs = nb, tabs
        self.build_hats_tab(tabs["Wardrobe"])
        self.build_goals_tab(tabs["Goals"])
        self.build_games_tab(tabs["Games"])
        self.build_alive_tab(tabs["Alive"])
        self.build_pc_tab(tabs["PC"])

        sf = ScrollFrame(tabs["Focus"])
        sf.pack(fill="both", expand=True)
        f = sf.inner
        ttk.Label(f, text="Focus timer (Ctrl+Alt+Shift+G to start / stop)", font=("", 10, "bold")).pack(anchor="w")
        row = ttk.Frame(f)
        row.pack(fill="x", pady=2)
        self.fw_var, self.fb_var = tk.IntVar(value=25), tk.IntVar(value=5)
        ttk.Label(row, text="Work").pack(side="left")
        for var, hi in ((self.fw_var, 180), (self.fb_var, 60)):
            sb = tk.Spinbox(row, from_=1, to=hi, width=4, textvariable=var, command=self.on_focus_setting)
            sb.pack(side="left", padx=4)
            sb.bind("<KeyRelease>", lambda e: self.on_focus_setting())
            ttk.Label(row, text="min" if var is self.fw_var else "min").pack(side="left")
            if var is self.fw_var:
                ttk.Label(row, text="   Break").pack(side="left")
        self.fq_var = tk.BooleanVar(value=True)
        ttk.Checkbutton(f, text="Pets stay quiet (no chatter) during work sessions", variable=self.fq_var,
                        command=self.on_focus_setting).pack(anchor="w", pady=2)
        self.fp_var = tk.BooleanVar(value=True)
        ttk.Checkbutton(f, text="Pets sit on your active window during work sessions", variable=self.fp_var,
                        command=self.on_focus_setting).pack(anchor="w", pady=2)
        self.fmsg_vars = {}
        for key, lab in (("start", "Work starts"), ("break", "Break starts"), ("back", "Back to work")):
            r = ttk.Frame(f)
            r.pack(fill="x", pady=1)
            ttk.Label(r, text=lab, width=14).pack(side="left")
            sv = tk.StringVar(value=DEFAULT_FOCUS_MSGS[key])
            en = ttk.Entry(r, textvariable=sv, width=34)
            en.pack(side="left")
            en.bind("<KeyRelease>", lambda e: self.on_focus_setting())
            self.fmsg_vars[key] = sv
        fr = ttk.Frame(f)
        fr.pack(fill="x", pady=6)
        self.focus_btn = ttk.Button(fr, text="Start focus timer", command=self.focus_toggle)
        self.focus_btn.pack(side="left")
        self.focus_lbl = ttk.Label(fr, text="  not running", foreground="gray")
        self.focus_lbl.pack(side="left")
        ttk.Separator(f).pack(fill="x", pady=8)
        ttk.Label(f, text="Stats", font=("", 10, "bold")).pack(anchor="w")
        self.stats_lbl = ttk.Label(f, justify="left")
        self.stats_lbl.pack(anchor="w", pady=2)
        ttk.Label(f, text="Achievements", font=("", 10, "bold")).pack(anchor="w", pady=(8, 0))
        self.ach_lbl = ttk.Label(f, justify="left")
        self.ach_lbl.pack(anchor="w", pady=2)
        ttk.Button(f, text="Reset stats and achievements", command=self.reset_stats).pack(anchor="w", pady=6)

        f = tabs["App"]
        self.hk_var = tk.BooleanVar(value=True)
        ttk.Checkbutton(f, text="Enable global hotkeys (Windows)", variable=self.hk_var,
                        command=self.on_app_setting).pack(anchor="w")
        self.snd_var = tk.BooleanVar(value=True)
        ttk.Checkbutton(f, text="Sound effects (Windows)", variable=self.snd_var,
                        command=self.on_app_setting).pack(anchor="w", pady=2)
        uf = ttk.Frame(f)
        uf.pack(fill="x", pady=2)
        ttk.Label(uf, text="Updates: GitHub repo").pack(side="left")
        self.repo_var = tk.StringVar()
        ue = ttk.Entry(uf, textvariable=self.repo_var, width=26)
        ue.pack(side="left", padx=4)
        ue.bind("<KeyRelease>", lambda e: self.on_app_setting())
        ttk.Button(uf, text="Check now", command=lambda: self.check_updates(True)).pack(side="left")
        ttk.Label(uf, text="v" + APP_VERSION, foreground="gray").pack(side="left", padx=6)
        pf2 = ttk.Frame(f)
        pf2.pack(fill="x", pady=2)
        ttk.Label(pf2, text="Community pet packs repo").pack(side="left")
        self.packrepo_var = tk.StringVar()
        pe = ttk.Entry(pf2, textvariable=self.packrepo_var, width=26)
        pe.pack(side="left", padx=4)
        pe.bind("<KeyRelease>", lambda e: self.on_app_setting())
        ttk.Label(pf2, text="(blank = same as above; packs go in its 'pets' folder)",
                  foreground="gray").pack(side="left")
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

    # ---- mini-games
    # ---- alive: pet diary + holidays
    def build_alive_tab(self, parent):
        sf = ScrollFrame(parent)
        sf.pack(fill="both", expand=True)
        f = sf.inner
        self.al_vars = {}

        def chk(key, text):
            v = tk.BooleanVar()
            self.al_vars[key] = v
            ttk.Checkbutton(f, text=text, variable=v, command=self.alive_changed).pack(anchor="w", pady=1)

        def spin(key, label, lo, hi, tip=""):
            row = ttk.Frame(f)
            row.pack(anchor="w", pady=1)
            ttk.Label(row, text=label).pack(side="left")
            v = tk.IntVar()
            self.al_vars[key] = v
            sb = ttk.Spinbox(row, from_=lo, to=hi, width=4, textvariable=v, command=self.alive_changed)
            sb.pack(side="left", padx=4)
            sb.bind("<FocusOut>", lambda _e: self.alive_changed())
            sb.bind("<Return>", lambda _e: self.alive_changed())
            if tip:
                ttk.Label(row, text=tip, foreground="gray").pack(side="left")

        ttk.Label(f, text="Pet diary", font=("", 10, "bold")).pack(anchor="w")
        chk("diary_on", "A pet writes a diary entry about your day at night")
        spin("diary_hour", "Writes it from this hour on:", 17, 23, "(24-hour clock)")
        chk("diary_say", "The pet reads the first lines out loud")
        ttk.Label(f, foreground="gray", wraplength=520, justify="left",
                  text="Entries use today's stats: keys typed (only a count, and only while typing detection "
                       "is on in the PC tab), pets petted, treats, throws, docked windows and more. "
                       "Nothing you type is saved.").pack(anchor="w", pady=(2, 4))
        row = ttk.Frame(f)
        row.pack(anchor="w", pady=2)
        ttk.Button(row, text="Write today's entry now", command=lambda: self.diary_write(test=True)).pack(side="left")
        ttk.Button(row, text="Clear the diary", command=self.diary_clear).pack(side="left", padx=6)
        self.diary_txt = tk.Text(f, height=11, width=62, wrap="word", state="disabled")
        self.diary_txt.tag_config("h", font=("", 9, "bold"))
        self.diary_txt.pack(anchor="w", pady=4)

        ttk.Separator(f).pack(fill="x", pady=8)
        ttk.Label(f, text="Holidays", font=("", 10, "bold")).pack(anchor="w")
        chk("snow_on", "Snow at Christmas (20 to 26 December)")
        chk("fw_on", "Fireworks on New Year (once on 31 Dec evening or 1 Jan, plus a show at midnight)")
        chk("cake_on", "A birthday cake on your birthday")
        spin("bday_m", "Your birthday, month:", 0, 12, "(0 = not set)")
        spin("bday_d", "Your birthday, day:", 0, 31)
        ttk.Label(f, foreground="gray", wraplength=520, justify="left",
                  text="Effects are paused while pets are hidden and during focus work sessions."
                       "").pack(anchor="w", pady=(2, 4))
        self.alive_sync_ui()

    def alive_sync_ui(self):
        if not hasattr(self, "al_vars"):
            return
        a = self.settings["alive"]
        for k, v in self.al_vars.items():
            v.set(a[k])
        self.diary_view()

    def alive_changed(self):
        a = dict(self.settings["alive"])
        for k, v in self.al_vars.items():
            try:
                a[k] = v.get()
            except tk.TclError:
                pass                                          # half-typed number: keep the old one
        self.settings["alive"] = clean_alive(a)
        self.save_soon()

    def diary_view(self):
        t = self.diary_txt
        t.config(state="normal")
        t.delete("1.0", "end")
        for e in self.diary["entries"]:
            t.insert("end", e["date"] + "\n", "h")
            t.insert("end", e["text"] + "\n\n")
        if not self.diary["entries"]:
            t.insert("end", "No entries yet. A pet writes one each night, or press the button above.")
        t.config(state="disabled")

    def diary_clear(self):
        if self.diary["entries"] and messagebox.askyesno("Clear diary", "Delete all diary entries?"):
            self.diary["entries"] = []
            self.diary_view()
            self.save_soon()

    def diary_roll(self):
        """Start a new diary day (remember where the stats stood) when the date changes."""
        today, day = time.strftime("%Y-%m-%d"), self.diary["day"]
        if day["date"] != today:
            day.update(date=today, written=False, base={k: float(self.stats.get(k, 0.0)) for k in DIARY_STATS})
            self.save_soon()
        return today, day

    def diary_write(self, test=False):
        today, day = self.diary_roll()
        vis = [p for p in self.pets if p.cfg["visible"]]
        pool = vis or self.pets
        if not pool:
            return
        author = random.choice(pool)
        name = author.cfg["name"]
        d = {k: max(0.0, float(self.stats.get(k, 0.0)) - day["base"].get(k, 0.0)) for k in DIARY_STATS}
        full, short = diary_text(name, d, random.Random(today + name))
        ents = [e for e in self.diary["entries"] if e["date"] != today]
        ents.insert(0, {"date": today, "pet": name, "text": full})
        self.diary["entries"] = ents[:90]
        day["written"] = True
        self.diary_view()
        self.save_soon()
        quiet = bool(self.focus and self.focus["phase"] == "work" and self.settings["focus_quiet"])
        if (self.settings["alive"]["diary_say"] or test) and author in vis and not self.hidden and (test or not quiet):
            author.say(short, 10, force=True)

    def party(self, text):
        for p in self.pets:
            if p.cfg["visible"]:
                p.say(text, 6, force=True)
                p.dance_until, p.dance_i = p.now + 3.5, 0
                p.show_fx("confetti", 4)
        play("whee")

    def fw_start(self, secs, now, big=False, test=False):
        self.fw_show = {"end": now + secs, "next": now, "big": big, "test": test}
        self.party("Happy New Year!")

    def cake_start(self, secs, now):
        if self.cake and self.cake.get("holder"):
            self.cake["holder"].win.destroy()
        self.cake = {"until": now + secs, "holder": None, "frame": -1}
        self.party("Happy birthday!|Make a wish!")

    def holiday_clear(self):
        for fl in self.flakes:
            fl.destroy()
        for fw in self.fws:
            fw.destroy()
        self.flakes, self.fws = [], []
        if self.cake and self.cake.get("holder"):
            self.cake["holder"].win.destroy()
            self.cake["holder"] = None

    def alive_triggers(self, now):
        a = self.settings["alive"]
        today, day = self.diary_roll()
        tm = time.localtime()
        if a["diary_on"] and not day["written"] and tm.tm_hour >= a["diary_hour"] and self.pets:
            self.diary_write()
        quiet = bool(self.focus and self.focus["phase"] == "work" and self.settings["focus_quiet"])
        if self.hidden or quiet or not any(p.cfg["visible"] for p in self.pets):
            return
        if a["fw_on"] and self.fw_show is None:
            nyear = str(tm.tm_year + (1 if tm.tm_mon == 12 else 0))
            if tm.tm_mon == 1 and tm.tm_mday == 1 and tm.tm_hour == 0 and tm.tm_min < 2 and a["fw_mid"] != nyear:
                a["fw_mid"] = a["fw_seen"] = nyear
                self.fw_start(90, now, big=True)
                self.save_soon()
            elif a["fw_seen"] != nyear and ((tm.tm_mon == 12 and tm.tm_mday == 31 and tm.tm_hour >= 18)
                                            or (tm.tm_mon == 1 and tm.tm_mday == 1)):
                a["fw_seen"] = nyear
                self.fw_start(45, now)
                self.save_soon()
        if (a["cake_on"] and a["bday_m"] and self.cake is None and a["cake_seen"] != today
                and (tm.tm_mon, tm.tm_mday) == (a["bday_m"], a["bday_d"])):
            a["cake_seen"] = today
            self.cake_start(20 * 60, now)
            self.save_soon()

    def alive_tick(self, now, dt):
        if now - self.alive_slow >= 2.0:
            self.alive_slow = now
            self.alive_triggers(now)
        if now - self.alive_fast >= 1.0 / 15:
            step = min(0.2, now - self.alive_fast)
            self.alive_fast = now
            self.holiday_step(now, step)

    def holiday_step(self, now, dt):
        if self.hidden:
            self.holiday_clear()
            return
        a, tm = self.settings["alive"], time.localtime()
        quiet = bool(self.focus and self.focus["phase"] == "work" and self.settings["focus_quiet"])
        forced = now < self.snow_force
        snow_on = forced or (a["snow_on"] and tm.tm_mon == 12 and 20 <= tm.tm_mday <= 26 and not quiet)
        if quiet and not forced and self.flakes:
            for fl in self.flakes:
                fl.destroy()
            self.flakes = []
        if snow_on and len(self.flakes) < 30 and now >= self.snow_next:
            self.snow_next = now + 0.18
            size = random.choice((5, 7, 9, 12))
            self.flakes.append(Flake(self, self.ox + random.randint(0, self.sw), self.oy - 8, size,
                                     random.uniform(45, 110) * (0.7 + size / 24.0), random.uniform(6, 26)))
        floor = self.oy + self.sh + 12
        for fl in list(self.flakes):
            fl.step(dt)
            if fl.y > floor:
                self.flakes.remove(fl)
                fl.destroy()
        show = self.fw_show
        if show and quiet and not show["test"]:
            show = self.fw_show = None
        if show:
            if now >= show["end"]:
                self.fw_show = None
            elif now >= show["next"] and len(self.fws) < (4 if show["big"] else 3):
                show["next"] = now + random.uniform(*((0.5, 1.2) if show["big"] else (0.9, 2.2)))
                self.fws.append(Firework(self, self.ox + random.randint(int(0.1 * self.sw), int(0.9 * self.sw)),
                                         self.oy + random.randint(int(0.12 * self.sh), int(0.45 * self.sh)),
                                         now, show["big"]))
        for fw in list(self.fws):
            if not fw.step(now):
                self.fws.remove(fw)
                fw.destroy()
        ck = self.cake
        if ck:
            if now >= ck["until"]:
                if ck.get("holder"):
                    ck["holder"].win.destroy()
                self.cake = None
            else:
                if ck.get("holder") is None:
                    ck["holder"], ck["frame"] = Holder(self), -1
                if now >= self.cake_flip:
                    self.cake_flip = now + 0.16
                    ck["frame"] = (ck["frame"] + 1) % 3
                    safe_draw(ck["holder"], cake_entries()[ck["frame"]],
                              self.ox + self.sw - 220, self.oy + self.sh - 174, 255)

    def build_games_tab(self, parent):
        sf = ScrollFrame(parent)
        sf.pack(fill="both", expand=True)
        f = sf.inner
        self.fun.build(f)
        ttk.Label(f, text="Toys", font=("", 10, "bold")).pack(anchor="w")
        row = ttk.Frame(f)
        row.pack(anchor="w", pady=3)
        for kind, label in (("ball", "Drop a ball"), ("yarn", "Drop yarn"), ("laser", "Laser dot")):
            ttk.Button(row, text=label, command=lambda k=kind: self.drop_toy(k)).pack(side="left", padx=2)
        ttk.Button(row, text="Put toys away", command=self.clear_toys).pack(side="left", padx=2)
        ttk.Label(f, text="Random events", font=("", 10, "bold")).pack(anchor="w", pady=(8, 0))
        for kind, label in (("ufo", "UFO abduction"), ("thief", "Cursor thief"), ("boss", "Slime boss")):
            v = tk.BooleanVar(value=X["events"].get(kind, True))
            def flip(k=kind, v=v):
                X["events"][k] = v.get()
                x_save()
                if not v.get() and Y[k]:
                    y_end(k)
                    for q in self.pets:
                        q.goal = None
            ttk.Checkbutton(f, text=label, variable=v, command=flip).pack(anchor="w")
        ttk.Label(f, foreground="gray", wraplength=520, justify="left", text=(
            "Alt-drag the ball or yarn and let go to throw it. The laser dot follows your cursor "
            "for 30 seconds.")).pack(anchor="w")
        self.check(f, "toys", "This pet plays with toys")
        ttk.Separator(f).pack(fill="x", pady=8)
        ttk.Label(f, text="Friendships", font=("", 10, "bold")).pack(anchor="w")
        self.check(f, "friends_on", "This pet plays and naps with other pets")
        ttk.Label(f, foreground="gray", wraplength=520, justify="left", text=(
            "Needs two pets that both follow the cursor. Leave the mouse still for a few seconds.")
                  ).pack(anchor="w")
        self.friend_lbl = ttk.Label(f, justify="left")
        self.friend_lbl.pack(anchor="w", pady=4)
        ttk.Button(f, text="Reset friendships", command=self.reset_friends).pack(anchor="w")
        ttk.Separator(f).pack(fill="x", pady=8)
        ttk.Label(f, text="Mini-games (%d seconds each)" % GAME_SECS, font=("", 10, "bold")).pack(anchor="w")
        for title, kind, text in (
                ("Catch the pet", "catch",
                 "Your pets run away from the cursor. Click one (no Alt) to catch it and score; it pops up "
                 "somewhere else. Docked pets are safe."),
                ("Treat rain", "rain",
                 "Treats fall from the top of the screen. Steer your pets with the cursor so they catch them.")):
            ttk.Label(f, text=title, font=("", 10, "bold")).pack(anchor="w", pady=(10, 0))
            ttk.Label(f, text=text, foreground="gray", wraplength=520, justify="left").pack(anchor="w")
            ttk.Button(f, text="Start " + title.lower(), command=lambda k=kind: self.game_start(k)).pack(anchor="w", pady=3)
        ttk.Button(f, text="Stop the game", command=lambda: self.game_stop()).pack(anchor="w", pady=(10, 2))
        self.game_lbl = ttk.Label(f, text="No game running.", foreground="gray")
        self.game_lbl.pack(anchor="w")
        self.best_lbl = ttk.Label(f, text="")
        self.best_lbl.pack(anchor="w", pady=4)

    def game_start(self, kind):
        vis = [p for p in self.pets if p.cfg["visible"]]
        if not vis or self.hidden:
            messagebox.showinfo("Mini-game", "Show at least one pet first.")
            return
        self.game_stop(silent=True)
        now = time.perf_counter()
        self.game = {"kind": kind, "end": now + GAME_SECS, "score": 0, "next": now + 1.0}
        vis[0].say("Catch me if you can!" if kind == "catch" else "Treats incoming! Steer me!", 3, force=True)
        play("whee")
        self.refresh_stats()

    def game_stop(self, silent=False):
        for t in self.rain:
            t.destroy()
        self.rain = []
        self.game = None
        if not silent:
            self.refresh_stats()

    def game_caught(self, pet):
        g = self.game
        if not g or g["kind"] != "catch":
            return 0
        g["score"] += 1
        self.bump_stat("catches")
        return g["score"]

    def game_tick(self, now, dt):
        g = self.game
        if not g:
            return
        if now >= g["end"]:
            kind, score = g["kind"], g["score"]
            self.game_stop(silent=True)
            key = "best_" + kind
            new_best = score > self.settings[key]
            if new_best:
                self.settings[key] = score
                self.save_soon()
            vis = [p for p in self.pets if p.cfg["visible"]]
            if vis and not self.hidden:
                vis[0].say("Time! Score %d%s" % (score, " - new best!" if new_best else ""), 6, force=True)
                play("whee")
            self.refresh_stats()
            return
        if g["kind"] != "rain":
            return
        if now >= g["next"]:
            g["next"] = now + random.uniform(0.5, 1.1)
            x = self.ox + random.randint(40, max(41, self.sw - 40))
            self.rain.append(FallingTreat(self, x, self.oy, random.uniform(230, 400)))
        vis = [p for p in self.pets if p.cfg["visible"] and p.on_screen]
        for tr in list(self.rain):
            tr.step(dt)
            eater = next((p for p in vis if math.hypot(p.x - tr.x, p.y - tr.y) < 0.4 * max(p.w, p.h) + 18), None)
            if eater is not None:
                self.rain.remove(tr)
                tr.destroy()
                g["score"] += 1
                eater.on_fed()
                eater.say_score("fed", g["score"])
            elif tr.y > self.oy + self.sh + 30:
                self.rain.remove(tr)
                tr.destroy()

    # ---- toys and friendships
    def drop_toy(self, kind):
        if self.hidden or not any(p.cfg["visible"] for p in self.pets):
            messagebox.showinfo("Toys", "Show at least one pet first.")
            return
        x = self.ox + random.randint(int(self.sw * 0.2), int(self.sw * 0.8))
        y = self.oy + int(self.sh * 0.25)
        if kind == "laser":
            x, y = self.pointer()
            for t in [t for t in self.toys if t.kind == "laser"]:
                self.remove_toy(t)
        self.toys.append(Toy(self, kind, x, y, time.perf_counter()))
        while len(self.toys) > 3:
            self.remove_toy(self.toys[0])

    def remove_toy(self, toy):
        if toy in self.toys:
            self.toys.remove(toy)
            if self.env.grab_owner is toy:
                self.env.grab_owner = None
            toy.destroy()

    def clear_toys(self):
        for t in list(self.toys):
            self.remove_toy(t)

    def toy_tick(self, env):
        if self.hidden:
            self.clear_toys()
        if self.paused:
            for t in self.toys:
                t.end += env.dt
            return
        for t in list(self.toys):
            if env.now >= t.end and t.grab is None:
                self.remove_toy(t)
            else:
                t.step(env)

    def shared_play(self, pet, toy):
        """Two pets batting the same toy get closer."""
        now = pet.now
        last = self.played.get(toy)
        self.played = {t: v for t, v in self.played.items() if t in self.toys}
        self.played[toy] = (pet, now)
        if last and last[0] is not pet and last[0] in self.pets and now - last[1] < 6:
            if pet.cfg["friends_on"] and last[0].cfg["friends_on"]:
                self.social.add(pet, last[0], 2)

    def reset_friends(self):
        if messagebox.askyesno("Friendships", "Reset all friendship levels?"):
            self.social.points.clear()
            self.save_soon()
            self.refresh_friends()

    def refresh_friends(self):
        names = [p.cfg["name"] for p in self.pets]
        lines = []
        for i, a in enumerate(names):
            for b in names[i + 1:]:
                pts = self.social.points.get(Social.key(a, b), 0.0)
                lv = friend_level(pts)
                nxt = (" (%d/%d)" % (pts, FRIEND_LEVELS[lv + 1][0])) if lv + 1 < len(FRIEND_LEVELS) else ""
                lines.append("%s + %s: %s%s" % (a, b, FRIEND_LEVELS[lv][1], nxt))
        self.friend_lbl.config(text="\n".join(lines) or "Add a second pet to start a friendship.")

    # ---- wardrobe: item library, per-pet outfit (hat + accessories) and the position editor
    def item_open(self, h):
        """Free items are always open; reward items open once their streak reward is earned."""
        if h["kind"] in KIND_PRICE:
            return h["kind"] in X["own"]
        return not KIND_DAYS.get(h["kind"], 0) or h["kind"] in self.daily["rewards"]

    def open_items(self):
        return [h for h in self.hats if self.item_open(h)]

    def slot_names(self, slot):
        return [h["name"] for h in self.open_items() if item_slot(h) == slot]

    def slot_key(self, label):
        return next((s for s in ALL_SLOTS if SLOT_LABELS[s] == label), "hat")

    def build_hats_tab(self, parent):
        sf = ScrollFrame(parent)
        sf.pack(fill="both", expand=True)
        f = sf.inner
        ttk.Label(f, text="Item library", font=("", 10, "bold")).pack(anchor="w")
        row = ttk.Frame(f)
        row.pack(fill="x", pady=2)
        self.hat_list = tk.Listbox(row, height=8, exportselection=False, width=38)
        self.hat_list.pack(side="left")
        col = ttk.Frame(row)
        col.pack(side="left", padx=6, anchor="n")
        ttk.Button(col, text="Add item (PNG / GIF)...", command=self.hat_add).pack(fill="x", pady=1)
        ar = ttk.Frame(col)
        ar.pack(fill="x", pady=1)
        ttk.Label(ar, text="as").pack(side="left")
        self.add_slot_cb = ttk.Combobox(ar, state="readonly", width=10,
                                        values=[SLOT_LABELS[s] for s in ALL_SLOTS])
        self.add_slot_cb.current(0)
        self.add_slot_cb.pack(side="left", padx=3)
        ttk.Button(col, text="Remove selected item", command=self.hat_remove).pack(fill="x", pady=1)
        ttk.Button(col, text="Restore built-in items", command=self.hat_restore).pack(fill="x", pady=1)
        ttk.Label(f, foreground="gray", wraplength=560, justify="left",
                  text="Custom items: a PNG or GIF with a transparent background. Greyed items are rewards - "
                       "earn them with daily-goal streaks (Goals tab). Hats sit on the head, glasses on the eyes, "
                       "scarves and collars at the neck, capes behind the pet.").pack(anchor="w", pady=(2, 6))
        ttk.Separator(f).pack(fill="x", pady=4)
        ttk.Label(f, text="Selected pet wears", font=("", 10, "bold")).pack(anchor="w")
        self.slot_cb = {}
        for slot in ALL_SLOTS:
            r = ttk.Frame(f)
            r.pack(fill="x", pady=1)
            ttk.Label(r, text=SLOT_LABELS[slot], width=9).pack(side="left")
            cb = ttk.Combobox(r, state="readonly", width=28)
            cb.pack(side="left", padx=4)
            cb.bind("<<ComboboxSelected>>", lambda e, s=slot: self.slot_pick(s))
            self.slot_cb[slot] = cb
        self.hat_cb = self.slot_cb["hat"]
        self.check(f, "season_hat", "Auto hat: Santa hat in December, witch hat 24-31 October")
        self.check(f, "night_hat", "Auto hat: nightcap during the night hours (needs \"Sleeps early at night\")")
        ttk.Separator(f).pack(fill="x", pady=6)
        ttk.Label(f, text="Position editor", font=("", 10, "bold")).pack(anchor="w")
        r = ttk.Frame(f)
        r.pack(fill="x", pady=2)
        ttk.Label(r, text="Adjust the pet's").pack(side="left")
        self.edit_slot = tk.StringVar(value=SLOT_LABELS["hat"])
        ecb = ttk.Combobox(r, state="readonly", width=10, textvariable=self.edit_slot,
                           values=[SLOT_LABELS[s] for s in ALL_SLOTS])
        ecb.pack(side="left", padx=4)
        ecb.bind("<<ComboboxSelected>>", lambda e: (self.hat_load_sliders(), self.hat_preview()))
        self.hat_edit_lbl = ttk.Label(f, foreground="gray")
        self.hat_edit_lbl.pack(anchor="w")
        self.hat_cv = tk.Canvas(f, width=420, height=330, bg="#e1e1e1", highlightthickness=1, cursor="fleur")
        self.hat_cv.pack(anchor="w", pady=4)
        self.hat_cv.bind("<ButtonPress-1>", self.hat_press)
        self.hat_cv.bind("<B1-Motion>", self.hat_drag)
        self.hat_scale = tk.IntVar(value=100)
        self.hat_rot = tk.IntVar(value=0)
        for lab, var, lo, hi in (("Item size (%)", self.hat_scale, 10, 300), ("Item tilt (°)", self.hat_rot, -180, 180)):
            fr = ttk.Frame(f)
            fr.pack(fill="x")
            ttk.Label(fr, text=lab, width=22).pack(side="left")
            tk.Scale(fr, from_=lo, to=hi, orient="horizontal", variable=var, showvalue=True, length=260,
                     command=lambda _v: self.hat_slide()).pack(side="left", fill="x", expand=True)
        ttk.Button(f, text="Reset this item's position", command=self.hat_reset).pack(anchor="w", pady=4)
        ttk.Label(f, foreground="gray", wraplength=560, justify="left",
                  text="Drag the item in the preview to move it. Positions are saved per pet and per item, and "
                       "everything flips with the pet. GIF items animate on the desktop (the preview is a still).").pack(anchor="w")
        self.hat_drag_from = None
        self.hat_sync()

    def hat_names(self):
        return [h["name"] for h in self.hats]

    def hat_sync(self):
        """Refresh the list, the 'wears' boxes and the editor for the selected pet."""
        self.hat_list.delete(0, "end")
        for i, h in enumerate(self.hats):
            if self.item_open(h):
                tag = "" if h["kind"] == "file" else "  (built-in)"
            else:
                tag = "  - locked: " + lock_text(h["kind"])
            self.hat_list.insert("end", "%s [%s]%s" % (h["name"], SLOT_LABELS[item_slot(h)].lower(), tag))
            if not self.item_open(h):
                self.hat_list.itemconfig(i, foreground="gray")
        pet = self.selected()
        for slot in ALL_SLOTS:
            names = self.slot_names(slot)
            cb = self.slot_cb[slot]
            cb["values"] = (["Auto (season / night)", "None"] if slot == "hat" else ["None"]) + names
            if pet is None:
                continue
            if slot == "hat":
                sel = pet.cfg["hat"]
                if sel == "auto" or (sel != "none" and sel not in names):
                    cb.current(0)
                elif sel == "none":
                    cb.current(1)
                else:
                    cb.current(2 + names.index(sel))
            else:
                sel = pet.cfg["acc"].get(slot)
                cb.current(1 + names.index(sel) if sel in names else 0)
        self.hat_load_sliders()
        self.hat_preview()

    def item_for(self, pet, slot):
        lib = self.open_items()
        return pet.pick_hat(lib) if slot == "hat" else pet.pick_acc(lib, slot)

    def hat_target(self, pet):
        """The worn item the position editor is working on (depends on the 'Adjust' box)."""
        return self.item_for(pet, self.slot_key(self.edit_slot.get())) if pet is not None else None

    def hat_adj_of(self, pet, name):
        return list(pet.cfg["hat_adj"].get(name, HAT_DEFAULT_ADJ))

    def hat_load_sliders(self):
        pet = self.selected()
        ho = self.hat_target(pet)
        was, self.loading_ui = self.loading_ui, True
        try:
            if ho is None:
                self.hat_scale.set(100)
                self.hat_rot.set(0)
            else:
                a = self.hat_adj_of(pet, ho["name"])
                self.hat_scale.set(int(round(a[2])))
                self.hat_rot.set(int(round(a[3])))
        finally:
            self.loading_ui = was

    def hat_slide(self):
        if self.loading_ui:
            return
        pet = self.selected()
        ho = self.hat_target(pet)
        if ho is None:
            return
        a = self.hat_adj_of(pet, ho["name"])
        a[2], a[3] = float(self.hat_scale.get()), float(self.hat_rot.get())
        pet.cfg["hat_adj"][ho["name"]] = a
        self.save_soon()
        self.hat_preview()

    def hat_press(self, e):
        self.hat_drag_from = (e.x, e.y)

    def hat_drag(self, e):
        pet = self.selected()
        ho = self.hat_target(pet)
        if ho is None or self.hat_drag_from is None or not getattr(self, "hat_geom", None):
            return
        fw, fh = self.hat_geom
        dx, dy = e.x - self.hat_drag_from[0], e.y - self.hat_drag_from[1]
        self.hat_drag_from = (e.x, e.y)
        a = self.hat_adj_of(pet, ho["name"])
        a[0] = max(-150.0, min(150.0, a[0] + dx / float(fw) * 100.0))
        a[1] = max(-150.0, min(150.0, a[1] + dy / float(fh) * 100.0))
        pet.cfg["hat_adj"][ho["name"]] = a
        self.save_soon()
        self.hat_preview()

    def hat_reset(self):
        pet = self.selected()
        ho = self.hat_target(pet)
        if ho is not None:
            pet.cfg["hat_adj"].pop(ho["name"], None)
            self.save_soon()
            self.hat_load_sliders()
            self.hat_preview()

    def hat_preview(self):
        cv = self.hat_cv
        cv.delete("all")
        pet = self.selected()
        self.hat_geom = None
        if pet is None or ImageTk is None:
            return
        sp = pet.sprites.get("main")
        if sp is None:
            return
        frame = get_frame(sp, 0, 150.0 / max(sp.w, sp.h), False, False, tint_of(pet.cfg))
        self.hat_geom = frame.size
        slot = self.slot_key(self.edit_slot.get())
        ho = self.hat_target(pet)
        what = SLOT_LABELS[slot].lower()
        if ho is None:
            self.hat_edit_lbl.config(text="This pet has no %s right now. Pick one above to position it." % what)
        elif hat_sprite(ho) is None:
            self.hat_edit_lbl.config(text="Can't read the file for '%s'." % ho["name"])
        else:
            self.hat_edit_lbl.config(text="Editing: %s" % ho["name"])
        hat, acc, _k = pet.outfit(self.open_items(), 0.0)
        ent = build_entry(frame, 0, False, -1, None, hat, False, acc)
        bg = Image.new("RGBA", ent.size, (225, 225, 225, 255))
        bg.alpha_composite(ent.img)
        self.hat_photo = ImageTk.PhotoImage(bg.convert("RGB"))
        cv.create_image(210, 165, image=self.hat_photo)

    def slot_pick(self, slot):
        pet = self.selected()
        if pet is None:
            return
        i = self.slot_cb[slot].current()
        names = self.slot_names(slot)
        if slot == "hat":
            pet.cfg["hat"] = "auto" if i <= 0 else "none" if i == 1 else names[i - 2]
        elif i <= 0:
            pet.cfg["acc"].pop(slot, None)
        else:
            pet.cfg["acc"][slot] = names[i - 1]
        self.edit_slot.set(SLOT_LABELS[slot])             # the editor follows what you just changed
        self.save_soon()
        self.hat_load_sliders()
        self.hat_preview()

    def hat_add(self):
        paths = filedialog.askopenfilenames(title="Choose item pictures",
                                            filetypes=[("Images", "*.png *.gif *.webp *.apng"), ("All files", "*.*")])
        slot = self.slot_key(self.add_slot_cb.get())
        for pth in paths:
            try:
                load_sprite(pth)
            except Exception as e:
                messagebox.showerror("Can't open that file", "%s\n\n%s" % (pth, e))
                continue
            base = os.path.splitext(os.path.basename(pth))[0].strip()[:26] or SLOT_LABELS[slot]
            name, n = base, 2
            while name.lower() in {x.lower() for x in self.hat_names()} | {"auto", "none"}:
                name, n = "%s %d" % (base, n), n + 1
            self.hats.append({"name": name, "kind": "file", "slot": slot, "path": pth})
        self.save_soon()
        self.hat_sync()

    def hat_remove(self):
        sel = self.hat_list.curselection()
        if not sel:
            messagebox.showinfo("Remove item", "Select an item in the list first.")
            return
        gone = self.hats[sel[0]]
        if not self.item_open(gone):
            messagebox.showinfo("Locked", "Locked: " + lock_text(gone["kind"]))
            return
        self.hats.pop(sel[0])
        for p in self.pets:                            # pets wearing it go back to Auto / nothing
            if p.cfg["hat"] == gone["name"]:
                p.cfg["hat"] = "auto"
            for sl in [sl for sl, n in p.cfg["acc"].items() if n == gone["name"]]:
                p.cfg["acc"].pop(sl)
            p.cfg["hat_adj"].pop(gone["name"], None)
        self.save_soon()
        self.hat_sync()

    def hat_restore(self):
        have = {h["kind"] for h in self.hats if h["kind"] != "file"}
        names = {x.lower() for x in self.hat_names()}
        for i, (nm, kind, slot, _d) in enumerate(BUILTIN_ITEMS):
            if kind not in have and nm.lower() not in names:
                self.hats.insert(min(i, len(self.hats)), {"name": nm, "kind": kind, "slot": slot, "path": ""})
        self.save_soon()
        self.hat_sync()

    def ensure_item(self, kind):
        """Make sure a built-in item is in the library (e.g. a reward the player had deleted)."""
        if any(h["kind"] == kind for h in self.hats):
            return
        name, n = KIND_NAME[kind], 2
        while name.lower() in {x.lower() for x in self.hat_names()}:
            name, n = "%s %d" % (KIND_NAME[kind], n), n + 1
        self.hats.append({"name": name, "kind": kind, "slot": KIND_SLOT[kind], "path": ""})

    # ---- colour (tint) controls on the Look tab
    def tint_refresh(self):
        pet = self.selected()
        col = pet.cfg["tint_color"] if pet else ""
        self.tint_sw.config(bg=col or "#d9d9d9")

    def tint_changed(self):
        pet = self.selected()
        pet.cfg_changed()
        self.save_soon()
        self.on_select()

    def tint_pick(self):
        pet = self.selected()
        if pet is None:
            return
        res = colorchooser.askcolor(color=pet.cfg["tint_color"] or "#ff9040", title="Overlay colour", parent=self.root)
        if res and res[1] and HEX_RE.match(res[1]):
            pet.cfg["tint_color"] = res[1].lower()
            if pet.cfg["tint_amt"] == 0:
                pet.cfg["tint_amt"] = 60
            self.tint_changed()

    def tint_clear_overlay(self):
        pet = self.selected()
        if pet is not None:
            pet.cfg.update(tint_color="", tint_amt=0)
            self.tint_changed()

    def tint_reset(self):
        pet = self.selected()
        if pet is not None:
            pet.cfg.update(tint_hue=0, tint_sat=100, tint_bright=100, tint_color="", tint_amt=0)
            self.tint_changed()

    def tint_random(self):
        pet = self.selected()
        if pet is None:
            return
        sp = pet.sprites.get("main")
        if sp is not None and sprite_is_grey(sp):          # grey / white sprite: a hue shift would do nothing
            col = "#%02x%02x%02x" % tuple(int(255 * v) for v in colorsys.hsv_to_rgb(random.random(), 0.55, 1.0))
            pet.cfg.update(tint_hue=0, tint_sat=100, tint_bright=100, tint_color=col, tint_amt=75)
        else:
            pet.cfg.update(tint_hue=random.choice((-1, 1)) * random.randint(30, 170), tint_sat=random.choice((100, 115, 130)),
                           tint_bright=100, tint_color="", tint_amt=0)
        self.tint_changed()

    def tint_copy(self):
        """Duplicate the selected pet and give the copy a random colour - one sprite, many pets."""
        before = len(self.pets)
        self.duplicate()
        if len(self.pets) > before:
            self.tint_random()

    # ---- daily goals + streaks
    def goal_state(self, g):
        cur = max(0.0, self.stats[GOAL_BY_ID[g["id"]][1]] - g["base"])
        if g["id"] == "out":
            cur /= 60.0
        return int(cur), g["target"]

    def goal_text(self, g):
        return GOAL_BY_ID[g["id"]][2].format(n=g["target"])

    def daily_tick(self):
        d, today = self.daily, time.strftime("%Y-%m-%d")
        if d["date"] != today:
            yesterday = (datetime.date.today() - datetime.timedelta(days=1)).isoformat()
            if d["last_done"] not in (yesterday, today):
                d["streak"] = 0                                   # a day was missed
            d["date"], d["done"], d["swaps"], d["new"] = today, d["last_done"] == today, 0, []
            d["goals"] = make_goals(today, self.stats, goal_count(today, d["streak"]))
            self.save_soon()
        n = goal_count(today, d["streak"] - d["done"])        # streak as it was this morning
        if len(d["goals"]) != n:
            d["goals"] = make_goals(today, self.stats, n)
        for g in d["goals"]:                                      # stats were reset: start counting again
            st = self.stats[GOAL_BY_ID[g["id"]][1]]
            if st < g["base"]:
                g["base"] = st
        if not d["done"] and all(self.goal_state(g)[0] >= g["target"] for g in d["goals"]):
            self.daily_complete()

    def daily_complete(self):
        d = self.daily
        d["done"] = True
        d["streak"] += 1
        d["best"] = max(d["best"], d["streak"])
        d["last_done"] = d["date"]
        d["total"] += 1
        got = []
        for days, kind in REWARDS:
            if d["streak"] >= days and kind not in d["rewards"]:
                d["rewards"].append(kind)
                self.ensure_item(kind)
                got.append(kind)
        d["new"] = ["%s (%s)" % (KIND_NAME[k], SLOT_LABELS[KIND_SLOT[k]].lower()) for k in got]
        msg = "Daily goals done! %d-day streak." % d["streak"]
        if got:
            msg += " Unlocked: %s!" % ", ".join(KIND_NAME[k] for k in got)
        vis = [p for p in self.pets if p.cfg["visible"]]
        if vis and not self.hidden:
            talker = next((p for p in vis if p.cfg["speech"]), vis[0])
            talker.say(msg, 8, force=True)
            play("whee")
        self.save_soon()
        if got and hasattr(self, "hat_list"):
            self.hat_sync()

    def goal_swap(self, i):
        d = self.daily
        if d["done"] or d["swaps"] >= 1 or i >= len(d["goals"]) or self.goal_state(d["goals"][i])[0] >= d["goals"][i]["target"]:
            return
        used = {g["id"] for g in d["goals"]}
        choices = [g for g in GOAL_POOL if g[0] not in used]
        if choices:
            gid, stat, _t, targets = random.choice(choices)
            d["goals"][i] = {"id": gid, "target": random.choice(targets), "base": float(self.stats[stat])}
            d["swaps"] += 1
            self.save_soon()
            self.refresh_daily()

    def reset_daily(self):
        if messagebox.askyesno("Reset", "Reset your streak and lock all reward items again?"):
            self.daily = default_daily()
            self.daily_tick()
            self.save_soon()
            self.hat_sync()
            self.refresh_daily()

    def build_goals_tab(self, parent):
        sf = ScrollFrame(parent)
        sf.pack(fill="both", expand=True)
        f = sf.inner
        ttk.Label(f, text="Today's goals", font=("", 10, "bold")).pack(anchor="w")
        self.goal_date_lbl = ttk.Label(f, foreground="gray")
        self.goal_date_lbl.pack(anchor="w", pady=(0, 4))
        self.goal_rows = []
        for i in range(N_GOALS):
            row = ttk.Frame(f)
            row.pack(fill="x", pady=2)
            lbl = ttk.Label(row, width=40, anchor="w")
            lbl.pack(side="left")
            pb = ttk.Progressbar(row, maximum=100, length=130)
            pb.pack(side="left", padx=4)
            cnt = ttk.Label(row, width=8)
            cnt.pack(side="left")
            sw = ttk.Button(row, text="Swap", width=6, command=lambda i=i: self.goal_swap(i))
            sw.pack(side="left")
            self.goal_rows.append((lbl, pb, cnt, sw))
        self.streak_lbl = ttk.Label(f, font=("", 10, "bold"))
        self.streak_lbl.pack(anchor="w", pady=(10, 2))
        self.next_lbl = ttk.Label(f, foreground="gray", wraplength=560, justify="left")
        self.next_lbl.pack(anchor="w")
        self.new_lbl = ttk.Label(f, foreground="#b06000", wraplength=560, justify="left")
        self.new_lbl.pack(anchor="w", pady=2)
        ttk.Separator(f).pack(fill="x", pady=8)
        ttk.Label(f, text="Streak rewards", font=("", 10, "bold")).pack(anchor="w")
        self.reward_lbl = ttk.Label(f, justify="left")
        self.reward_lbl.pack(anchor="w", pady=2)
        ttk.Label(f, foreground="gray", wraplength=560, justify="left",
                  text="Finish all of the day's goals before midnight to keep your streak going; miss a day and it starts "
                       "again, but items you've unlocked stay yours. You can swap one unfinished goal per day. "
                       "Wear rewards in the Wardrobe tab.").pack(anchor="w", pady=4)
        row = ttk.Frame(f)
        row.pack(anchor="w", pady=4)
        ttk.Button(row, text="Open wardrobe", command=lambda: self.nb.select(self.tabs["Wardrobe"])).pack(side="left")
        ttk.Button(row, text="Reset streak and rewards", command=self.reset_daily).pack(side="left", padx=6)

    def refresh_daily(self):
        if not hasattr(self, "goal_rows"):
            return
        d = self.daily
        self.goal_date_lbl.config(text=time.strftime("%A %d %B") + ("   -   all done today!" if d["done"] else ""))
        for i, (lbl, pb, cnt, sw) in enumerate(self.goal_rows):
            if i >= len(d["goals"]):
                lbl.master.pack_forget()
            else:
                lbl.master.pack(fill="x", pady=2, before=self.streak_lbl)
            if i >= len(d["goals"]):
                lbl.config(text="")
                cnt.config(text="")
                pb["value"] = 0
                sw.state(["disabled"])
                continue
            g = d["goals"][i]
            cur, tgt = self.goal_state(g)
            ok = cur >= tgt
            lbl.config(text=("[x] " if ok else "[  ] ") + self.goal_text(g))
            pb["value"] = min(100.0, 100.0 * cur / tgt)
            cnt.config(text="%d / %d" % (min(cur, tgt), tgt))
            sw.state(["!disabled"] if (d["swaps"] < 1 and not d["done"] and not ok) else ["disabled"])
        self.streak_lbl.config(text="Streak: %d day%s     Best: %d     Days completed: %d" % (
            d["streak"], "" if d["streak"] == 1 else "s", d["best"], d["total"]))
        nxt = next(((days, k) for days, k in REWARDS if k not in d["rewards"]), None)
        if nxt is None:
            self.next_lbl.config(text="You've unlocked every reward!")
        else:
            more = max(0, nxt[0] - d["streak"])
            self.next_lbl.config(text="Next reward: %s (%s) at a %d-day streak - %d more day%s to go." % (
                KIND_NAME[nxt[1]], SLOT_LABELS[KIND_SLOT[nxt[1]]].lower(), nxt[0], more, "" if more == 1 else "s"))
        self.new_lbl.config(text=("Just unlocked: " + ", ".join(d["new"])) if d["new"] else "")
        self.reward_lbl.config(text="\n".join("%s %-14s %-8s  %d-day streak" % (
            "[x]" if k in d["rewards"] else "[  ]", KIND_NAME[k], "(" + SLOT_LABELS[KIND_SLOT[k]].lower() + ")", days)
            for days, k in REWARDS))

    # ---- Reactions tab: what the pet does when something happens
    RX_ROWS = (("Hears music", "rx_music_move", "rx_music_fx", "sways and bobs  /  music notes"),
               ("Fast typing (excited)", "rx_excited_move", None, "happy little hops"),
               ("Gets petted (click, hover)", "rx_pet_move", "rx_pet_fx", "hop, spin...  /  hearts, sparkles..."),
               ("Startled by a fast mouse", "rx_fast_move", "rx_fast_fx", "shake...  /  '!' burst"),
               ("Tricks (dance, roll over)", "rx_trick_move", "rx_trick_fx", "dance moves  /  confetti, stars"),
               ("CPU maxed out", None, "rx_hot_fx", "sweat drops"),
               ("Battery low", None, "rx_batt_fx", "sleepy Zzz"),
               ("Everything else", "rx_event_move", None, "treats, messages, friends, landing..."))

    def rx_check(self, parent, key, row, col):
        v = tk.BooleanVar()
        self.vars[key] = v
        ttk.Checkbutton(parent, variable=v, command=self.on_change).grid(row=row, column=col, padx=16)

    def build_rx_tab(self, tab, nb, tabs):
        sf = ScrollFrame(tab)
        sf.pack(fill="both", expand=True)
        f = sf.inner
        ttk.Label(f, text="Reactions", font=("", 10, "bold")).pack(anchor="w")
        ttk.Label(f, foreground="gray", wraplength=520, justify="left", text=(
            "Choose what this pet does when something happens. 'Movement' is the dancing / hopping / spinning, "
            "'Effects' are the icons and particles (notes, hearts, sweat drops...). Turn one off and keep the other - "
            "for example no dancing to music but still floating notes. Each pet has its own settings.")).pack(anchor="w", pady=(0, 6))
        self.check(f, "rx_anim", "All reaction movement on (turn off for a pet that never hops, spins or dances)")
        grid = ttk.Frame(f)
        grid.pack(fill="x", pady=6)
        for c_, t in enumerate(("When...", "Movement", "Effects", "")):
            ttk.Label(grid, text=t, font=("", 9, "bold")).grid(row=0, column=c_, sticky="w", padx=8)
        for r, (label, mv, fx, note) in enumerate(self.RX_ROWS, 1):
            ttk.Label(grid, text=label).grid(row=r, column=0, sticky="w", padx=8, pady=2)
            if mv:
                self.rx_check(grid, mv, r, 1)
            if fx:
                self.rx_check(grid, fx, r, 2)
            ttk.Label(grid, text=note, foreground="gray").grid(row=r, column=3, sticky="w", padx=8)
        ttk.Label(f, foreground="gray", wraplength=520, justify="left", text=(
            "What it says and the sounds it makes for each event are in the Speech tab (clear a line to silence it). "
            "Petting on/off itself is in the Behaviour tab.")).pack(anchor="w")
        ttk.Separator(f).pack(fill="x", pady=8)
        ttk.Label(f, text="Which reaction moves may it use?", font=("", 10, "bold")).pack(anchor="w")
        ttk.Label(f, foreground="gray", wraplength=520, justify="left", text=(
            "Untick a move you find annoying. If the move you picked in the Behaviour tab is unticked here, "
            "it uses one of the others.")).pack(anchor="w")
        mv = ttk.Frame(f)
        mv.pack(fill="x", pady=4)
        self.rx_vars = {}
        for i, name in enumerate(EFFECTS):
            v = tk.BooleanVar(value=True)
            self.rx_vars[name] = v
            ttk.Checkbutton(mv, text=name, variable=v, command=self.rx_edit).grid(row=i // 3, column=i % 3,
                                                                                   sticky="w", padx=8, pady=1)
        row = ttk.Frame(f)
        row.pack(fill="x", pady=4)
        ttk.Button(row, text="All on", width=8, command=lambda: self.rx_all(True)).pack(side="left", padx=2)
        ttk.Button(row, text="All off", width=8, command=lambda: self.rx_all(False)).pack(side="left", padx=2)
        ttk.Button(row, text="Try a petting reaction", command=self.test_reaction).pack(side="left", padx=10)
        ttk.Button(row, text="Try the petting effect", command=self.test_pet_fx).pack(side="left", padx=2)
        ttk.Separator(f).pack(fill="x", pady=8)
        ttk.Label(f, text="Speed (big pets and GIFs)", font=("", 10, "bold")).pack(anchor="w")
        self.check(f, "perf_lite", "Light effects for big pets (smoother reactions: coarser tilt, cheaper squash)")
        row = ttk.Frame(f)
        row.pack(fill="x", pady=4)
        ttk.Label(row, text="Long / huge GIFs (all pets):").pack(side="left")
        self.sq_var = tk.StringVar()
        cb = ttk.Combobox(row, textvariable=self.sq_var, state="readonly", width=28,
                          values=[v[0] for v in SPRITE_QUALITY.values()])
        cb.pack(side="left", padx=6)
        cb.bind("<<ComboboxSelected>>", self.sprite_quality_changed)
        ttk.Label(f, foreground="gray", wraplength=520, justify="left", text=(
            "A GIF with a lot of frames can use hundreds of MB. 'Balanced' keeps every 2nd or 3rd frame of very long GIFs "
            "(same speed, less memory); 'Fastest' does it more. Still laggy? Lower the pet's Size in the Look tab - "
            "a smaller pet is much cheaper to draw.")).pack(anchor="w")

    def rx_load(self):
        pet = self.selected()
        if hasattr(self, "rx_vars") and pet is not None:
            for name, v in self.rx_vars.items():
                v.set(name not in pet.cfg["rx_off"])
        if hasattr(self, "sq_var"):
            self.sq_var.set(SPRITE_QUALITY[self.settings.get("sprite_quality", "balanced")][0])

    def rx_edit(self):
        pet = self.selected()
        if pet is not None and not self.loading_ui:
            pet.cfg["rx_off"] = [n for n, v in self.rx_vars.items() if not v.get()]
            self.save_soon()

    def rx_all(self, on):
        for v in self.rx_vars.values():
            v.set(on)
        self.rx_edit()

    def sprite_quality_changed(self, *_):
        key = next((k for k, v in SPRITE_QUALITY.items() if v[0] == self.sq_var.get()), None)
        if key is None or key == SPRITE_Q[0]:
            return
        self.settings["sprite_quality"] = key
        set_sprite_quality(key)
        for p in self.pets:                          # reload every sprite the new way
            for slot in list(p.cfg["sprites"]):
                p.load_slot(slot)
            p.cfg_changed()
        self.save_soon()

    # ---- Stay mode tab
    def build_stay_tab(self, tab, nb, tabs):
        sf = ScrollFrame(tab)
        sf.pack(fill="both", expand=True)
        f = sf.inner
        ttk.Label(f, text="Stay mode - a desktop companion", font=("", 10, "bold")).pack(anchor="w")
        ttk.Label(f, foreground="gray", wraplength=520, justify="left", text=(
            "Instead of chasing your cursor, this pet stands still on your desktop. Press and drag it to move it "
            "somewhere new (it stays where you put it, even after a restart), click it to pet it, and it chats in "
            "speech bubbles every so often. Every pet has its own Stay settings.")).pack(anchor="w", pady=(0, 6))
        self.check(f, "stay_on", "Stay mode: this pet stands still instead of following the cursor")
        self.check(f, "stay_drag", "   Drag it with the mouse (a plain click pets it)")
        self.check(f, "stay_fling", "   ...and let it fly if I let go while moving fast")
        self.check(f, "stay_solid", "   Clicks on the pet stay on the pet (they don't reach the window under it)")
        self.check(f, "stay_eat", "   It walks to a treat, eats it, then goes back to its spot")
        row = ttk.Frame(f)
        row.pack(fill="x", pady=(6, 2))
        ttk.Label(row, text="Move it to:").pack(side="left")
        for label, where in (("Middle", "middle"), ("Bottom right", "bottom right"), ("Bottom left", "bottom left"),
                             ("Top right", "top right"), ("Top left", "top left")):
            ttk.Button(row, text=label, width=11, command=lambda w=where: self.stay_move(w)).pack(side="left", padx=2)
        ttk.Label(f, foreground="gray", wraplength=520, justify="left", text=(
            "Handy if you lose it: these also switch Stay mode on and bring the pet back to that spot. "
            "Stay mode ignores 'Follow' and the cursor-chasing options; sleeping, fidgets, moods and hats all still work. "
            "Set an Idle sprite, a 'Happy (petted)' sprite and a 'Picked up' sprite in the Sprites tab to make it "
            "react while you pet or hold it.")).pack(anchor="w", pady=2)
        ttk.Separator(f).pack(fill="x", pady=8)
        ttk.Label(f, text="Talking", font=("", 10, "bold")).pack(anchor="w")
        self.check(f, "stay_chat", "It says something by itself every so often (needs 'Show speech bubbles' in Speech)")
        self.slider(f, "stay_chat_min", "   Shortest wait (s)", 5, 300)
        self.slider(f, "stay_chat_max", "   Longest wait (s)", 10, 900)
        self.check(f, "stay_chat_snd", "   Its voice squeaks when it talks")
        ttk.Label(f, text="What it says - one line per bubble ({name} = its name):").pack(anchor="w", pady=(6, 2))
        self.stay_txt = tk.Text(f, height=9, width=52, wrap="word", undo=True)
        self.stay_txt.pack(fill="x", pady=2)
        self.stay_txt.bind("<KeyRelease>", lambda e: self.stay_edit())
        row = ttk.Frame(f)
        row.pack(fill="x", pady=4)
        ttk.Button(row, text="Say something now", command=self.stay_say).pack(side="left", padx=2)
        ttk.Button(row, text="Back to the default lines", command=self.stay_defaults).pack(side="left", padx=2)
        ttk.Label(f, foreground="gray", wraplength=520, justify="left", text=(
            "What it says when you pet it, pick it up or put it down - and the sounds for those - are in the Speech tab "
            "('Gets petted / clicked', 'Picked up', 'Put down (Stay mode)'). Whether it reacts to a click or to the "
            "cursor resting on it is in the Behaviour tab.")).pack(anchor="w", pady=2)
        ttk.Button(f, text="Open the Speech tab", command=lambda: nb.select(tabs["Speech"])).pack(anchor="w", pady=2)
        ttk.Separator(f).pack(fill="x", pady=8)
        ttk.Label(f, text="All pets", font=("", 10, "bold")).pack(anchor="w")
        row = ttk.Frame(f)
        row.pack(fill="x", pady=2)
        ttk.Button(row, text="Every pet stays (spread along the bottom)",
                   command=lambda: self.stay_all(True)).pack(side="left", padx=2)
        ttk.Button(row, text="Every pet follows the cursor again",
                   command=lambda: self.stay_all(False)).pack(side="left", padx=2)

    def stay_load(self):
        pet = self.selected()
        if pet is None or not hasattr(self, "stay_txt"):
            return
        self.stay_txt.delete("1.0", "end")
        self.stay_txt.insert("1.0", "\n".join(pet.cfg["stay_lines"]))

    def stay_edit(self):
        pet = self.selected()
        if pet is None or self.loading_ui:
            return
        raw = self.stay_txt.get("1.0", "end").splitlines()
        pet.cfg["stay_lines"] = [t.strip()[:120] for t in raw if t.strip()][:40]
        self.save_soon()

    def stay_defaults(self):
        pet = self.selected()
        if pet is not None:
            pet.cfg["stay_lines"] = list(STAY_LINES)
            self.stay_load()
            self.save_soon()

    def stay_say(self):
        pet = self.selected()
        if pet is None:
            return
        if not pet.cfg["stay_lines"]:
            messagebox.showinfo("Nothing to say", "Type at least one line in the box first.")
            return
        pet.now = time.perf_counter()
        pet.stay_talk(force=True)

    def stay_move(self, where):
        pet = self.selected()
        if pet is None:
            return
        fx, fy = {"middle": (0.5, 0.5), "bottom right": (0.88, 0.82), "bottom left": (0.12, 0.82),
                  "top right": (0.88, 0.18), "top left": (0.12, 0.18)}[where]
        if not pet.cfg["stay_on"]:
            self.vars["stay_on"].set(True)
            self.on_change()
        pet.stay_place(self.ox + self.sw * fx, self.oy + self.sh * fy)
        if not pet.cfg["visible"]:
            self.set_enabled(pet, True)

    def stay_all(self, on):
        n = len(self.pets)
        for i, p in enumerate(self.pets):
            p.cfg["stay_on"] = bool(on)
            if on:
                p.stay_place(self.ox + self.sw * (i + 1) / (n + 1), self.oy + self.sh * 0.82)
            p.cfg_changed()
        self.on_select()
        self.save_soon()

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

    # ---- enable / disable pets
    def list_label(self, p):
        return ("\u25cf " + p.cfg["name"]) if p.cfg["visible"] else ("\u25cb %s  (off)" % p.cfg["name"])

    def _fill_list(self):
        self.listbox.delete(0, "end")
        for i, p in enumerate(self.pets):
            self.listbox.insert("end", self.list_label(p))
            if not p.cfg["visible"]:
                self.listbox.itemconfig(i, foreground="gray55")

    def refresh_list_labels(self):
        """Redraw the names (with their on/off marks) without losing the selection or scroll position."""
        sel, top = self.listbox.curselection(), self.listbox.yview()[0]
        self._fill_list()
        if sel and sel[0] < len(self.pets):
            self.listbox.selection_set(sel[0])
        self.listbox.yview_moveto(top)
        self.update_enable_buttons()
        self.tray_refresh()

    def update_enable_buttons(self):
        if not hasattr(self, "enable_btn"):
            return
        pet = self.selected()
        if pet is None:
            self.enable_btn.config(text="Disable selected pet", state="disabled")
        else:
            self.enable_btn.config(text="Disable selected pet" if pet.cfg["visible"] else "Enable selected pet",
                                   state="normal")
        on = sum(1 for p in self.pets if p.cfg["visible"])
        self.enable_all_btn.config(state="normal" if on < len(self.pets) else "disabled")
        self.disable_all_btn.config(state="normal" if on else "disabled")

    def tray_refresh(self):
        try:
            if self.tray:
                self.tray.update_menu()
        except Exception as e:
            log("tray refresh failed: %s" % e)

    def set_enabled(self, pet, on):
        """Switch one pet on or off. Off = hidden and frozen (no hunger, no chatter); settings are kept."""
        on = bool(on)
        if pet is None or pet.cfg["visible"] == on:
            return
        pet.cfg["visible"] = on
        self.enabled_changed(pet)

    def set_all_enabled(self, on):
        for p in list(self.pets):
            self.set_enabled(p, on)

    def toggle_selected_enabled(self):
        pet = self.selected()
        if pet is not None:
            self.set_enabled(pet, not pet.cfg["visible"])

    def enabled_changed(self, pet):
        """Everything that follows a pet being switched on or off (button, list, hotkey, tray, checkbox)."""
        if pet.cfg["visible"]:
            pet.reappear(*self.pointer())
            if self.hidden:                          # "Hide all pets" would make enabling look broken
                self.toggle_hidden()
        if "visible" in self.vars and pet is self.selected():
            self.loading_ui = True
            try:
                self.vars["visible"].set(pet.cfg["visible"])
            finally:
                self.loading_ui = False
        self.refresh_list_labels()
        self.save_soon()

    def list_right_click(self, e):
        i = self.listbox.nearest(e.y)
        if 0 <= i < len(self.pets) and self.listbox.bbox(i):
            if not self.listbox.selection_includes(i):
                self.listbox.selection_clear(0, "end")
                self.listbox.selection_set(i)
                self.on_select()
                self.use_app_profile(self.selected())
            p = self.pets[i]
            self.list_menu.entryconfig(0, label=("Disable " if p.cfg["visible"] else "Enable ") + p.cfg["name"])
        else:
            self.list_menu.entryconfig(0, label="Enable / disable selected pet")
        try:
            self.list_menu.tk_popup(e.x_root, e.y_root)
        finally:
            self.list_menu.grab_release()

    def refresh_list(self, select=0):
        self._fill_list()
        if self.pets:
            self.listbox.selection_set(max(0, min(select, len(self.pets) - 1)))
        self.on_select()
        self.tray_refresh()

    def on_select(self):
        pet = self.selected()
        self.loading_ui = True
        try:
            names = ["Cursor"] + [p.cfg["name"] for p in self.pets if p is not pet]
            self.follow_cb["values"] = names
            if pet is None:
                return
            c = pet.cfg
            if hasattr(self, "own_app_var"):
                self.own_app_var.set(bool(c.get("app")))
            for k, v in self.vars.items():
                if k == "follow":
                    v.set("Cursor" if c["follow"] == CURSOR else c["follow"])
                else:
                    v.set(c[k])
            for key, sv in self.say_vars.items():
                sv.set(c["says"].get(key, DEFAULT_SAYS[key]))
            self.say_snd_refresh()
            for slot, lb in self.slot_lbl.items():
                p = c["sprites"].get(slot)
                lb.config(text="—" if not p else ("built-in demo cat" if p == DEMO
                                                   else os.path.basename(p))[:26])
        finally:
            self.loading_ui = False
            self.update_enable_buttons()
        if hasattr(self, "tint_sw"):
            self.tint_refresh()
        if hasattr(self, "voice_lbls"):
            self.voice_refresh()
        if hasattr(self, "hat_cb") and self.selected() is not None:
            self.hat_sync()
        self.stay_load()
        self.rx_load()

    def on_change(self, *_):
        if self.loading_ui:
            return
        pet = self.selected()
        if pet is None:
            return
        c = pet.cfg
        was_on = c["visible"]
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
        if c["visible"] != was_on:                   # the Enabled checkbox was ticked / unticked
            self.enabled_changed(pet)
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
        self.social.rename(old, new)
        for p in self.pets:
            if p.cfg["follow"] == old:
                p.cfg["follow"] = new
        self.refresh_list_labels()
        self.save_soon()

    def apply_preset(self):
        pet = self.selected()
        if pet is None:
            return
        # undo whatever the previous preset / personality switched on, so they don't pile up
        reset = {"perch_pos", "perch_always"}
        for part in list(PRESETS.values()) + [v[0] for v in PERSONALITIES.values()]:
            reset.update(part)
        for k in reset:
            pet.cfg[k] = DEFAULTS[k]
        pet.cfg.update(PRESETS[self.preset_cb.get()])
        pet.cfg = clean_cfg(pet.cfg)
        pet.dock = pet.ledge = pet.stand_hwnd = pet.pfx = pet.pz = pet.wtarget = None
        pet.cfg_changed()
        self.on_select()
        self.save_soon()

    def test_reaction(self):
        pet = self.selected()
        if pet is not None:
            pet.react = None
            pet.start_react(time.perf_counter(), None, "pet")

    def test_pet_fx(self):
        pet = self.selected()
        if pet is not None:
            fx = pet.cfg["pet_fx"]
            pet.show_fx(random.choice([v for v in PET_FX.values() if v]) if fx == "random" else PET_FX.get(fx), 2.5)

    def resize_for_new_main(self, pet, old):
        """The main picture was replaced: keep the pet's size on screen (a pet that had no real picture yet
        starts tiny, like any newly imported picture)."""
        new = pet.sprites.get("main")
        if new is None:
            return
        if old is None or old.path == DEMO:
            pet.cfg["scale"] = fit_scale(new)
        else:
            shown = max(old.w, old.h) * pet.cfg["scale"] / 100.0
            pet.cfg["scale"] = max(5, min(500, int(round(100.0 * shown / max(new.w, new.h)))))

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
        old = pet.sprites.get("main")
        pet.cfg["sprites"][slot] = path
        pet.load_slot(slot)
        if slot == "main":
            self.resize_for_new_main(pet, old)
        pet.cfg_changed()
        self.note_recent(path)
        self.on_select()
        self.save_soon()

    # ---- tricks, conga, personalities
    def do_trick(self, name):
        for p in self.pets:
            if p.cfg["visible"] and p.on_screen:
                p.trick(name)

    def conga(self, line):
        if line and len(self.pets) < 2:
            messagebox.showinfo("Conga line", "Add at least two pets first.")
            return
        if not hasattr(self, "conga_backup"):
            self.conga_backup = {}
        if line:
            for p in self.pets:                        # remember the originals (once)
                if p not in self.conga_backup:
                    self.conga_backup[p] = (p.cfg["follow"], p.cfg["off_x"], p.cfg["off_y"])
            for i, p in enumerate(self.pets):
                if i == 0:
                    p.cfg["follow"] = CURSOR
                else:
                    p.cfg["follow"] = self.pets[i - 1].cfg["name"]
                    p.cfg["off_x"], p.cfg["off_y"] = -55, 0
                p.cfg_changed()
        else:
            for p in self.pets:
                f, ox, oy = self.conga_backup.get(p, (CURSOR, DEFAULTS["off_x"], DEFAULTS["off_y"]))
                p.cfg["follow"], p.cfg["off_x"], p.cfg["off_y"] = CURSOR, ox, oy
                p.cfg_changed()
            self.conga_backup = {}
        self.on_select()
        self.save_soon()

    def apply_personality(self):
        pet = self.selected()
        if pet is None:
            return
        cfg_part, says = PERSONALITIES[self.pers_cb.get()]
        for _p in PERSONALITIES.values():              # back to baseline so types don't pile up
            for k in _p[0]:
                pet.cfg[k] = DEFAULTS[k]
        pet.cfg.update(cfg_part)
        pet.cfg["says"] = dict(says)
        pet.cfg = clean_cfg(pet.cfg)
        pet.cfg_changed()
        self.on_select()
        self.save_soon()

    # ---- reactions to the computer
    def build_pc_tab(self, parent):
        sf = ScrollFrame(parent)
        sf.pack(fill="both", expand=True)
        f = sf.inner
        self.pc_vars, self.pc_apps = {}, []
        self.pc_lbl = ttk.Label(f, justify="left")
        if not IS_WIN:
            ttk.Label(f, text="These reactions only work on Windows.", foreground="#a00").pack(anchor="w")

        def head(title):
            ttk.Separator(f).pack(fill="x", pady=6)
            ttk.Label(f, text=title, font=("", 10, "bold")).pack(anchor="w")

        def check(key, text, test=None):
            row = ttk.Frame(f)
            row.pack(fill="x", pady=1)
            v = tk.BooleanVar(value=DEFAULT_PC[key])
            self.pc_vars[key] = v
            ttk.Checkbutton(row, text=text, variable=v, command=self.on_pc_setting).pack(side="left")
            if test:
                ttk.Button(row, text="Test", width=5, command=lambda: self.pc_test(test)).pack(side="left", padx=6)

        def scale(key, text):
            row = ttk.Frame(f)
            row.pack(fill="x")
            ttk.Label(row, text=text, width=28).pack(side="left")
            v = tk.IntVar(value=DEFAULT_PC[key])
            self.pc_vars[key] = v
            lo, hi = PC_RANGES[key]
            tk.Scale(row, from_=lo, to=hi, orient="horizontal", variable=v, length=220,
                     command=lambda _v: self.on_pc_setting()).pack(side="left")

        ttk.Label(f, text="Right now", font=("", 10, "bold")).pack(anchor="w")
        self.pc_lbl.pack(anchor="w")
        head("Typing and music")
        check("typing", "Gets excited when you type fast", "typing")
        scale("type_speed", "   Fast = this many keys / second")
        check("music", "Dances when audio is playing", "music")
        head("System mood")
        check("cpu", "Sweats when the CPU is maxed out", "cpu")
        scale("cpu_at", "   Maxed out = CPU at (%)")
        check("battery", "Gets sleepy when the battery is low", "battery")
        scale("batt_at", "   Low = battery at or under (%)")
        check("plug", "Says hi when you plug in the charger", "plugged")
        head("Says hi when you open an app")
        check("apps_on", "Greet me when these apps open")
        ttk.Label(f, foreground="gray", wraplength=520, justify="left", text=(
            "Type the program's .exe name (like chrome.exe) or press Browse. It reacts when the app "
            "goes from closed to running. Put | between several messages for a random one.")).pack(anchor="w", pady=2)
        for i in range(N_APP_GREETS):
            row = ttk.Frame(f)
            row.pack(fill="x", pady=2)
            ev, tv = tk.StringVar(), tk.StringVar()
            a = ttk.Entry(row, textvariable=ev, width=15)
            a.pack(side="left")
            ttk.Button(row, text="Browse", width=7, command=lambda j=i: self.pc_browse(j)).pack(side="left", padx=2)
            b = ttk.Entry(row, textvariable=tv, width=25)
            b.pack(side="left", padx=2)
            ttk.Button(row, text="Test", width=5, command=lambda j=i: self.pc_test_app(j)).pack(side="left")
            for en in (a, b):
                en.bind("<KeyRelease>", lambda e: self.on_pc_setting())
            self.pc_apps.append((ev, tv))
        ttk.Label(f, foreground="gray", wraplength=520, justify="left", text=(
            "\nWhat the pet says for typing, music, CPU, battery and plugging in can be edited per pet in "
            "the Speech tab. Typing detection only counts key presses (nothing you type is saved), and "
            "music detection only reads the volume level (nothing is recorded).")).pack(anchor="w")

    def pc_load_ui(self):
        was, self.loading_ui = self.loading_ui, True
        try:
            s = self.settings["pc"]
            for k, v in self.pc_vars.items():
                v.set(s[k])
            for (ev, tv), a in zip(self.pc_apps, s["apps"]):
                ev.set(a["exe"])
                tv.set(a["text"])
        finally:
            self.loading_ui = was

    def on_pc_setting(self):
        if self.loading_ui:
            return
        d = dict(self.settings["pc"])
        for k, v in self.pc_vars.items():
            try:
                d[k] = v.get()
            except tk.TclError:
                pass
        d["apps"] = [{"exe": ev.get().strip(), "text": tv.get()} for ev, tv in self.pc_apps]
        self.settings["pc"] = clean_pc(d)
        self.save_soon()

    def pc_browse(self, i):
        path = filedialog.askopenfilename(title="Choose the app's .exe",
                                          filetypes=[("Programs", "*.exe"), ("All files", "*.*")])
        if path:
            self.pc_apps[i][0].set(os.path.basename(path))
            self.on_pc_setting()

    def pc_talker(self):
        if self.hidden or self.paused:
            return None
        vis = [p for p in self.pets if p.cfg["visible"] and p.on_screen]
        return next((p for p in vis if p.cfg["speech"]), vis[0] if vis else None)

    def pc_test(self, what):
        if what == "plugged":
            self.pc.events.put(("plugged",))
        else:
            self.pc.forced = {what: time.perf_counter() + 7}
            self.pc_prev.pop(what, None)
        p = self.pc_talker()
        if p:
            p.ev_cool.pop(what, None)

    def pc_test_app(self, i):
        p, text = self.pc_talker(), self.pc_apps[i][1].get().strip()
        if p and text:
            p.say(text, 5, force=True)
            p.start_react(time.perf_counter(), "hop")

    def pc_tick(self, now):
        m, e = self.pc, self.env
        m.refresh(now)
        e.excited, e.music, e.cpu_hot, e.low_batt, e.level = m.excited, m.music, m.cpu_hot, m.low_batt, m.level
        talker = self.pc_talker()
        for attr, ev in (("excited", "typing"), ("music", "music"), ("cpu_hot", "cpu"), ("low_batt", "battery")):
            val = getattr(m, attr)
            if val and not self.pc_prev.get(ev) and talker:
                talker.say_ev(ev)
            self.pc_prev[ev] = val
        while True:
            try:
                ev = m.events.get_nowait()
            except queue.Empty:
                break
            if not talker:
                continue
            if ev[0] == "plugged":
                talker.say_ev("plugged")
                talker.start_react(now, "hop")
                play("squeak")
            elif ev[0] == "app" and self.settings["pc"]["apps_on"]:
                for a in self.settings["pc"]["apps"]:
                    if a["text"].strip() and exe_key(a["exe"]) == ev[1]:
                        if not e.quiet:
                            talker.say(a["text"], 5)
                            talker.start_react(now, "hop")
                            play("squeak")
                        break

    def refresh_pc(self):
        m = self.pc
        if not IS_WIN:
            text = "Not available on this system."
        else:
            text = "Typing: %.1f keys/s%s     Audio: %s\nCPU: %s%s     Battery: %s" % (
                len(m.keys) / 2.0, "  (excited!)" if m.excited else "",
                "music!" if m.music else ("sound" if m.peak > 0.015 else "quiet"),
                "..." if m.cpu is None else "%d%%" % m.cpu, "  (hot!)" if m.cpu_hot else "",
                "no battery" if m.batt is None else "%d%% %s%s" % (
                    m.batt, "(plugged in)" if m.ac == 1 else "(on battery)", "  (low!)" if m.low_batt else ""))
        self.pc_lbl.config(text=text)

    # ---- stats + achievements
    def bump_stat(self, key, n=1):
        if key in self.stats:
            self.stats[key] += n

    def check_achievements(self):
        for aid, title, stat, goal, _d in ACHIEVEMENTS:
            if aid not in self.unlocked and self.stats[stat] >= goal:
                self.unlocked.append(aid)
                vis = [p for p in self.pets if p.cfg["visible"]]
                if vis and not self.hidden:
                    talker = next((p for p in vis if p.cfg["speech"]), vis[0])
                    talker.say("Achievement unlocked: %s!" % title, 7, force=True)
                    play("whee")
                self.save_soon()

    def refresh_stats(self):
        self.refresh_friends()
        st = self.stats
        secs = int(st["seconds"])
        self.stats_lbl.config(text=(
            "Treats eaten: %d     Pets petted: %d     Throws: %d\n"
            "Windows docked: %d     Tricks: %d     Focus sessions: %d\n"
            "Distance walked: %s px     Time out: %dh %02dm\n"
            "Time docked: %dh %02dm     Pounces: %d     Caught: %d") % (
            st["treats"], st["petted"], st["throws"], st["docks"], st["tricks"], st["focus_sessions"],
            format(int(st["distance"]), ","), secs // 3600, secs % 3600 // 60,
            int(st["docked_s"]) // 3600, int(st["docked_s"]) % 3600 // 60, st["pounces"], st["catches"]))
        self.ach_lbl.config(text="\n".join(
            "%s %s - %s%s" % ("[x]" if aid in self.unlocked else "[  ]", title, desc,
                              "" if aid in self.unlocked else "  (%s/%s)" % (
                                  format(int(min(st[stat], goal)), ","), format(goal, ",")))
            for aid, title, stat, goal, desc in ACHIEVEMENTS))
        g = self.game
        self.game_lbl.config(text=("%s: score %d, %d s left" % (
            "Catch the pet" if g["kind"] == "catch" else "Treat rain", g["score"],
            max(0, int(g["end"] - time.perf_counter())))) if g else "No game running.",
            foreground="black" if g else "gray")
        self.best_lbl.config(text="Best scores:  catch the pet %d    treat rain %d" % (
            self.settings["best_catch"], self.settings["best_rain"]))
        if self.focus:
            left = max(0, int(self.focus["end"] - time.perf_counter()))
            self.focus_lbl.config(text="  %s: %d:%02d left" % (
                "Work" if self.focus["phase"] == "work" else "Break", left // 60, left % 60),
                foreground="black")
            self.focus_btn.config(text="Stop focus timer")
        else:
            self.focus_lbl.config(text="  not running", foreground="gray")
            self.focus_btn.config(text="Start focus timer")
        self.refresh_daily()

    def reset_stats(self):
        if messagebox.askyesno("Reset", "Reset all stats and achievements?"):
            self.stats = {k: 0.0 for k in STAT_NAMES}
            self.unlocked = []
            self.save_soon()
            self.refresh_stats()

    # ---- focus timer
    def on_focus_setting(self, *_):
        try:
            w = max(1, min(180, int(self.fw_var.get())))
            b = max(1, min(60, int(self.fb_var.get())))
        except (tk.TclError, ValueError):
            w, b = self.settings["focus_work"], self.settings["focus_break"]
        self.settings.update(focus_work=w, focus_break=b, focus_quiet=bool(self.fq_var.get()), focus_perch=bool(self.fp_var.get()),
                             focus_msgs={k: v.get().strip()[:120] for k, v in self.fmsg_vars.items()})
        self.save_soon()

    def focus_toggle(self):
        if self.focus:
            self.focus = None
        else:
            self.focus_begin("work", "start")
        self.refresh_stats()

    def focus_begin(self, phase, msg_key):
        mins = self.settings["focus_work" if phase == "work" else "focus_break"]
        self.focus = {"phase": phase, "end": time.perf_counter() + mins * 60}
        text = self.settings["focus_msgs"].get(msg_key, "")
        for p in self.pets:
            if p.cfg["visible"] and not self.hidden:
                if text:
                    p.say(text, 6, force=True)
                if phase == "break":
                    p.trick("dance")
        play("whee" if phase == "break" else "squeak")

    def focus_tick(self, t0):
        f = self.focus
        if f and t0 >= f["end"]:
            if f["phase"] == "work":
                self.bump_stat("focus_sessions")
                self.focus_begin("break", "break")
            else:
                self.focus_begin("work", "back")

    def undock(self):
        pet = self.selected()
        if pet is not None:
            pet.dock = None

    def _load_extra(self, data):
        if not isinstance(data, dict):
            return
        hl = data.get("hats")
        if isinstance(hl, list):
            ver = data.get("wardrobe_v")
            self.hats[:] = clean_wardrobe(hl, ver if isinstance(ver, int) else 1)
        self.daily = clean_daily(data.get("daily"))
        self.diary = clean_diary(data.get("diary"))
        ap = data.get("app") if isinstance(data.get("app"), dict) else {}
        try:
            self.settings["focus_work"] = max(1, min(180, int(ap.get("focus_work", 25))))
            self.settings["focus_break"] = max(1, min(60, int(ap.get("focus_break", 5))))
        except (TypeError, ValueError):
            pass
        self.settings["focus_quiet"] = bool(ap.get("focus_quiet", True))
        self.settings["focus_perch"] = bool(ap.get("focus_perch", True))
        for gk in ("best_catch", "best_rain"):
            try:
                self.settings[gk] = max(0, min(9999, int(ap.get(gk, 0))))
            except (TypeError, ValueError):
                pass
        fm = ap.get("focus_msgs")
        msgs = dict(DEFAULT_FOCUS_MSGS)
        if isinstance(fm, dict):
            msgs.update({k: v[:120] for k, v in fm.items() if k in msgs and isinstance(v, str)})
        self.settings["focus_msgs"] = msgs
        bk = ap.get("_app_backup")
        if isinstance(bk, dict) and bk:
            self.settings["_app_backup"] = bk            # re-checked by apply_pack_app when restored
        else:
            self.settings.pop("_app_backup", None)
        self.fw_var.set(self.settings["focus_work"])
        self.fb_var.set(self.settings["focus_break"])
        self.fq_var.set(self.settings["focus_quiet"])
        self.fp_var.set(self.settings["focus_perch"])
        for k, v in self.fmsg_vars.items():
            v.set(msgs[k])
        st = data.get("stats")
        if isinstance(st, dict):
            for k in STAT_NAMES:
                try:
                    self.stats[k] = max(0.0, float(st.get(k, 0)))
                except (TypeError, ValueError):
                    pass
        un = data.get("unlocked")
        if isinstance(un, list):
            self.unlocked = [u for u in un if u in {a[0] for a in ACHIEVEMENTS}]

    def on_say_edit(self, key):
        pet = self.selected()
        if pet is not None and not self.loading_ui:
            pet.cfg["says"][key] = self.say_vars[key].get()[:120]
            self.save_soon()

    def test_say(self, key):
        pet = self.selected()
        if pet is not None:
            pet.ev_cool.pop(key, None)
            text = self.say_vars[key].get()
            pet.say(text, max(2.5, min(8.0, 1.2 + 0.06 * len(text))), force=True,
                    snd=say_sound_wav(pet, key))

    # ---- per-line speech sounds
    def say_snd_refresh(self):
        pet = self.selected()
        for key, btn in self.say_snd_btns.items():
            has = bool(pet and pet.cfg.get("say_sound", {}).get(key))
            btn.config(text="Sound \u2713" if has else "Sound")

    def say_snd_pick(self, key):
        pet = self.selected()
        if pet is None:
            return
        label = next((lb for k, lb, _d in EVENTS if k == key), key)
        path = filedialog.askopenfilename(
            title="Choose a sound for what the pet says: " + label,
            filetypes=[("Sound files", "*.wav *.mp3 *.ogg"), ("All files", "*.*")])
        if not path:
            return
        ext = os.path.splitext(path)[1].lower()
        if ext not in SOUND_EXT:
            messagebox.showerror("Can't use that sound", "Choose a .wav, .mp3 or .ogg file.")
            return
        if miniaudio is None and not (ext == ".wav" and plain_wav(path)):
            messagebox.showerror("One more install needed",
                                 "For this file, run:\n\n    pip install miniaudio\n\nthen restart the app.")
            return
        d = os.path.join(APP_DIR, "voices")
        try:
            os.makedirs(d, exist_ok=True)
            h = hashlib.sha1()
            with open(path, "rb") as f:
                for chunk in iter(lambda: f.read(1024 * 1024), b""):
                    h.update(chunk)
            dest = os.path.join(d, "say_%s_%s%s" % (key, h.hexdigest()[:10], ext))
            if not os.path.exists(dest):
                shutil.copyfile(path, dest)
        except OSError as e:
            messagebox.showerror("Can't open that file", str(e))
            return
        self.root.config(cursor="watch")
        self.root.update_idletasks()
        wav = playable_wav(dest)
        self.root.config(cursor="")
        if not wav:
            messagebox.showerror("Can't use that sound", "That file couldn't be read. It may be damaged, "
                                 "or an OGG using Opus instead of Vorbis.")
            return
        pet.cfg.setdefault("say_sound", {})[key] = dest
        self.save_soon()
        self.say_snd_refresh()
        play_say_sound(wav, 0.0)                    # quick preview (use Test to hear it with the bubble)

    def say_snd_clear(self, key):
        pet = self.selected()
        if pet is not None and pet.cfg.get("say_sound", {}).pop(key, None):
            stop_sound()
            self.save_soon()
            self.say_snd_refresh()

    def reset_says(self):
        pet = self.selected()
        if pet is not None:
            pet.cfg["says"] = {}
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
        old = pet.sprites.get("main")
        pet.cfg["sprites"][slot] = self.recent[i]
        pet.load_slot(slot)
        if slot == "main":
            self.resize_for_new_main(pet, old)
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
            cfg["scale"] = fit_scale(sp)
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
            self.capture_owner()
            cfg = copy.deepcopy(pet.cfg)
            cfg["name"] += " copy"
            cfg["off_x"] = max(-400, min(400, cfg["off_x"] + 40))
            cfg["speed"] = max(1, cfg["speed"] - 8)
            if cfg["stay_set"]:                          # don't stack the copy on top of the original
                cfg["stay_x"] += 70
                cfg["stay_y"] += 40
            self.spawn(cfg)

    def remove(self):
        s = self.listbox.curselection()
        if not s:
            return
        if self.pets[s[0]] is self.app_owner:       # its app settings go with it; yours come back
            self.capture_owner()
            self.restore_own_app()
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
        old = pet.sprites.get("main")
        pet.cfg["sprites"][slot] = out
        pet.load_slot(slot)
        if slot == "main":
            self.resize_for_new_main(pet, old)
        pet.cfg_changed()
        self.on_select()
        self.save_soon()
        messagebox.showinfo("Sprite sheet loaded", "%d frames set as '%s'." % (n, slot))

    def open_gallery(self):
        os.makedirs(GALLERY_DIR, exist_ok=True)
        win = tk.Toplevel(self.root)
        win.title("Pet gallery")
        win.geometry("460x380")
        ttk.Label(win, foreground="gray", wraplength=430, justify="left", text=(
            "Pick a pet and press Add. Drop .pet files into the gallery folder "
            "to see them listed here, or press Community to download packs from GitHub.")
                  ).pack(anchor="w", padx=8, pady=(8, 0))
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
                self.import_path(val, os.path.basename(val))

        lb.bind("<Double-Button-1>", add)
        bf = ttk.Frame(win)
        bf.pack(fill="x", padx=8, pady=(0, 8))
        ttk.Button(bf, text="Add selected", command=add).pack(side="left")
        ttk.Button(bf, text="Open folder", command=lambda: open_folder(GALLERY_DIR)).pack(side="left", padx=4)
        ttk.Button(bf, text="Refresh", command=refresh).pack(side="left")
        ttk.Button(bf, text="Community…", command=lambda: self.open_community(refresh)).pack(side="left", padx=4)
        refresh()

    def open_community(self, on_change=None):
        """Browse the community repo: thumbnails, descriptions, download, and update tracking."""
        repo = (self.settings["pack_repo"] or self.settings["update_repo"]).strip()
        if not repo:
            messagebox.showinfo("Community pets", "Type a GitHub repo (owner/name) in the App tab first "
                                                  "(\"Community pet packs repo\").")
            return
        win = tk.Toplevel(self.root)
        win.title("Community pets - " + repo)
        win.geometry("840x520")
        win.minsize(700, 420)
        status = ttk.Label(win, text="Loading...", foreground="gray", wraplength=800, justify="left")
        status.pack(side="bottom", anchor="w", padx=8, pady=(0, 6))
        body = ttk.Frame(win)
        body.pack(fill="both", expand=True, padx=8, pady=8)
        left = ttk.Frame(body)
        left.pack(side="left", fill="both", expand=True)
        ttk.Style().configure("Pack.Treeview", rowheight=52)
        tree = ttk.Treeview(left, columns=("state",), style="Pack.Treeview", selectmode="browse")
        tree.heading("#0", text="Pack")
        tree.heading("state", text="Status")
        tree.column("#0", width=300)
        tree.column("state", width=110, anchor="center")
        tree.tag_configure("update", foreground="#b06000")
        sb = ttk.Scrollbar(left, orient="vertical", command=tree.yview)
        tree.configure(yscrollcommand=sb.set)
        tree.pack(side="left", fill="both", expand=True)
        sb.pack(side="left", fill="y")
        side = ttk.Frame(body, width=290)
        side.pack(side="left", fill="y", padx=(10, 0))
        side.pack_propagate(False)
        prev_lbl = ttk.Label(side, anchor="center")
        prev_lbl.pack(fill="x", pady=(0, 6), ipady=4)
        name_lbl = ttk.Label(side, font=("", 11, "bold"), wraplength=270, justify="left")
        name_lbl.pack(anchor="w")
        by_lbl = ttk.Label(side, foreground="gray")
        by_lbl.pack(anchor="w")
        desc_lbl = ttk.Label(side, wraplength=270, justify="left")
        desc_lbl.pack(anchor="w", pady=6)
        extra_lbl = ttk.Label(side, foreground="gray", wraplength=270, justify="left")
        extra_lbl.pack(anchor="w")
        state_lbl = ttk.Label(side, wraplength=270, justify="left")
        state_lbl.pack(anchor="w", pady=4)
        get_btn = ttk.Button(side, text="Download && add as a new pet".replace("&&", "&"), state="disabled")
        get_btn.pack(fill="x", pady=2)
        upd_btn = ttk.Button(side, text="Update my pets from this pack", state="disabled")
        upd_btn.pack(fill="x", pady=2)
        all_btn = ttk.Button(side, text="Update all", state="disabled")
        all_btn.pack(fill="x", pady=2)
        ref_btn = ttk.Button(side, text="Refresh list")
        ref_btn.pack(fill="x", pady=(10, 2))

        items, by_iid, photos = [], {}, {}
        installed = load_installed()
        inbox, stop = queue.Queue(), threading.Event()
        win.bind("<Destroy>", lambda e: stop.set() if e.widget is win else None)

        def state_of(it):
            return pack_state(it, installed, repo)

        def row_text(it):
            info = it.get("info") or {}
            return info.get("name") or os.path.splitext(it["name"])[0]

        def paint_row(it):
            st = state_of(it)
            tree.item(it["iid"], text=row_text(it), values=({"": "", "installed": "Installed", "update": "UPDATE"}[st],),
                      tags=("update",) if st == "update" else ())
            n_up = sum(1 for x in items if state_of(x) == "update")
            all_btn.config(text="Update all (%d)" % n_up if n_up else "Update all", state="normal" if n_up else "disabled")

        def show(it):
            info = it.get("info") or {}
            name_lbl.config(text=row_text(it))
            by_lbl.config(text=("by " + info["author"]) if info.get("author") else "")
            if info.get("description"):
                desc_lbl.config(text=info["description"])
            else:
                desc_lbl.config(text="No description." if it.get("done") else "Loading details...")
            bits = ["%d KB" % max(1, it["size"] // 1024)]
            if info.get("version", 1) > 1:
                bits.insert(0, "version %d" % info["version"])
            if info.get("voices"):
                bits.append("custom sounds")
            if info.get("app"):
                bits.append("app settings")
            extra_lbl.config(text="  -  ".join(bits))
            st = state_of(it)
            state_lbl.config(text={"": "Not installed yet.", "installed": "Installed - up to date.",
                                   "update": "A newer version is in the repo!"}[st],
                             foreground="#b06000" if st == "update" else "")
            ph = photos.get(it["name"])
            prev_lbl.config(image=ph[1] if ph else "", text="" if ph else "(no preview)")
            prev_lbl.image = ph[1] if ph else None
            get_btn.config(state="normal")
            upd_btn.config(state="normal" if st else "disabled")

        def pump():
            if stop.is_set() or not win.winfo_exists():
                return
            try:
                while True:
                    res = inbox.get_nowait()
                    it = next((x for x in items if x["name"] == res["name"]), None)
                    if it is None:
                        continue
                    it["done"] = True
                    for k in ("info", "raw"):
                        if res.get(k):
                            it[k] = res[k]
                    if res.get("small") is not None and ImageTk is not None:
                        photos[it["name"]] = (ImageTk.PhotoImage(res["small"]), ImageTk.PhotoImage(res["big"]))
                        tree.item(it["iid"], image=photos[it["name"]][0])
                    paint_row(it)
                    if tree.selection() and tree.selection()[0] == it["iid"]:
                        show(it)
            except queue.Empty:
                pass
            win.after(200, pump)

        def fetch_details(batch, budget):
            for it in batch:
                if stop.is_set():
                    return
                it["asked"] = True
                res = {"name": it["name"]}
                try:
                    if it["info_url"]:
                        res["info"] = parse_sidecar(it["info_url"], http_get(it["info_url"], MAX_INFO_BYTES))
                    if it["preview_url"]:
                        res["preview"] = http_get(it["preview_url"], MAX_PREVIEW_BYTES)
                    if (not res.get("info") or not res.get("preview")) and it["size"] <= PREFETCH_PACK_BYTES \
                            and budget[0] >= it["size"]:
                        budget[0] -= it["size"]
                        raw = http_get(it["url"], MAX_PACK_BYTES)
                        pi = read_pack_info(raw)
                        res["raw"] = raw
                        if not res.get("info"):
                            res["info"] = {k: pi[k] for k in ("name", "author", "description", "version")}
                        res["info"]["voices"], res["info"]["app"] = pi["voices"], pi["app"]
                        if not res.get("preview"):
                            res["preview"] = pi["preview"]
                except Exception as e:
                    log("pack details for %s: %s" % (it["name"], e))
                if res.get("preview"):
                    res["small"], res["big"] = thumb_image(res["preview"], 44), thumb_image(res["preview"], 150)
                    if res["small"] is None:
                        res.pop("small"), res.pop("big")
                inbox.put(res)

        def run(job, done):
            box = {}

            def work():
                try:
                    box["ok"] = job()
                except Exception as e:
                    box["err"] = str(e)

            def poll():
                if not win.winfo_exists():
                    return
                if "ok" in box or "err" in box:
                    done(box.get("ok"), box.get("err"))
                else:
                    win.after(150, poll)
            threading.Thread(target=work, daemon=True).start()
            poll()

        def loaded(res, err):
            items[:] = []
            by_iid.clear()
            tree.delete(*tree.get_children())
            if err:
                status.config(text="Couldn't load the list: %s" % err)
                return
            for i, it in enumerate(res):
                it["iid"] = "p%d" % i
                tree.insert("", "end", iid=it["iid"], text=os.path.splitext(it["name"])[0], values=("",))
                items.append(it)
                by_iid[it["iid"]] = it
                paint_row(it)
            n_up = sum(1 for x in items if state_of(x) == "update")
            status.config(text=("%d pack(s). Select one to see its preview and description." % len(items)
                                + ("  %d update(s) available." % n_up if n_up else ""))
                          if items else "No .pet packs found in that repo (put them in a 'pets' folder).")
            threading.Thread(target=fetch_details, args=(list(items), [PREFETCH_BUDGET]), daemon=True).start()

        def refresh():
            status.config(text="Loading...")
            run(lambda: fetch_pack_index(repo), loaded)

        def on_select(*_):
            sel = tree.selection()
            if not sel:
                return
            it = by_iid[sel[0]]
            show(it)
            if not it.get("asked"):                                   # not fetched yet: fetch this one now
                threading.Thread(target=fetch_details, args=([it], [MAX_PACK_BYTES]), daemon=True).start()

        def current():
            sel = tree.selection()
            return by_iid[sel[0]] if sel else None

        def get(*_):
            it = current()
            if it is None:
                return
            status.config(text="Downloading %s..." % it["name"])

            def done(path, err):
                if err:
                    status.config(text="Download failed: %s" % err)
                    return
                installed[it["name"]] = {"sha": it["sha"], "repo": repo}
                save_installed(installed)
                paint_row(it)
                show(it)
                if on_change:
                    on_change()
                self.import_path(path, os.path.basename(path))
                status.config(text="Added %s to your pets." % row_text(it))
            run(lambda: download_pack(it["url"], it["name"], it.get("raw")), done)

        def update_pairs(todo):
            def job():
                return [(it, download_pack(it["url"], it["name"], it.get("raw"))) for it in todo]

            def done(pairs, err):
                if err:
                    status.config(text="Update failed: %s" % err)
                    return
                n = self.apply_downloaded(pairs, repo)
                installed.update(load_installed())
                for it, _p in pairs:
                    paint_row(it)
                cur = current()
                if cur:
                    show(cur)
                status.config(text="Updated %d pack(s); %d of your pets refreshed." % (len(pairs), n))
            status.config(text="Updating...")
            run(job, done)

        def upd(*_):
            it = current()
            if it:
                update_pairs([it])

        def upd_all():
            update_pairs([x for x in items if state_of(x) == "update"])

        tree.bind("<<TreeviewSelect>>", on_select)
        tree.bind("<Double-Button-1>", get)
        get_btn.config(command=get)
        upd_btn.config(command=upd)
        all_btn.config(command=upd_all)
        ref_btn.config(command=refresh)
        pump()
        refresh()

    # ---- keeping downloaded packs up to date
    def refresh_pack_pets(self, filename):
        """A pack changed: bring every pet that came from it up to date (keeps name, hotkey, visibility...)."""
        new = import_pack(os.path.join(GALLERY_DIR, filename), filename)
        new.pop("_app", None)                     # updates never touch your app-wide settings
        n = 0
        for pet in self.pets:
            if pet.cfg["pack_src"] != filename:
                continue
            keep = {k: pet.cfg[k] for k in PACK_KEEP}
            pet.cfg.update(copy.deepcopy(new))
            pet.cfg.update(keep)
            for slot in SLOT_KEYS:
                pet.load_slot(slot)
            pet.cfg_changed()
            n += 1
        if n:
            self.on_select()
            self.save_soon()
        return n

    def apply_downloaded(self, pairs, repo):
        """Record freshly downloaded packs as installed and refresh the pets made from them."""
        inst, total = load_installed(), 0
        for it, path in pairs:
            inst[it["name"]] = {"sha": it["sha"], "repo": repo}
            try:
                total += self.refresh_pack_pets(os.path.basename(path))
            except Exception as e:
                log("pack update failed for %s: %s" % (it["name"], e))
        save_installed(inst)
        return total

    def check_pack_updates(self):
        """At startup: has anything I downloaded changed in the community repo?"""
        repo = (self.settings["pack_repo"] or self.settings["update_repo"]).strip()
        inst = load_installed()
        if not repo or not any(isinstance(r, dict) and r.get("repo") == repo for r in inst.values()):
            return

        def work():
            try:
                changed = [it for it in fetch_pack_index(repo) if pack_state(it, inst, repo) == "update"]
                if changed:
                    self.q.put(("packupd", changed, repo))
            except Exception as e:
                log("pack update check: %s" % e)
        threading.Thread(target=work, daemon=True).start()

    def show_pack_updates(self, changed, repo):
        names = "\n".join("  - " + os.path.splitext(it["name"])[0] for it in changed[:8])
        if not messagebox.askyesno("Pet pack updates", "%d pack(s) you downloaded changed in the community repo:\n\n%s\n\n"
                                                         "Update your pets from them now?" % (len(changed), names)):
            return

        def work():
            try:
                pairs = [(it, download_pack(it["url"], it["name"])) for it in changed]
                self.q.put(("packapply", pairs, repo))
            except Exception as e:
                log("pack update download: %s" % e)
        threading.Thread(target=work, daemon=True).start()

    # ---- sharing
    def do_export(self):
        """Share dialog: describe the pet, then write a share-ready .pet file (plus repo preview files)."""
        pet = self.selected()
        if pet is None:
            return
        shared = self.settings["shared"].get(pet.cfg["name"], {})
        win = tk.Toplevel(self.root)
        win.title("Share pet pack")
        win.transient(self.root)
        win.resizable(False, False)
        top = ttk.Frame(win, padding=10)
        top.pack(fill="both", expand=True)
        form = ttk.Frame(top)
        form.pack(side="left", fill="both")
        v_name = tk.StringVar(value=pet.cfg["name"])
        v_author = tk.StringVar(value=self.settings["author"])
        v_ver = tk.IntVar(value=int(shared.get("version", 0)) + 1)
        for r, (lab, var) in enumerate((("Pack name", v_name), ("Your name", v_author))):
            ttk.Label(form, text=lab, width=12).grid(row=r, column=0, sticky="w", pady=2)
            ttk.Entry(form, textvariable=var, width=34).grid(row=r, column=1, sticky="w")
        ttk.Label(form, text="Version", width=12).grid(row=2, column=0, sticky="w", pady=2)
        ttk.Spinbox(form, from_=1, to=9999, width=6, textvariable=v_ver).grid(row=2, column=1, sticky="w")
        ttk.Label(form, text="Description", width=12).grid(row=3, column=0, sticky="nw", pady=2)
        desc = tk.Text(form, width=34, height=5, wrap="word")
        desc.grid(row=3, column=1, sticky="w")
        desc.insert("1.0", shared.get("description", ""))
        has_voice = any(os.path.isfile(p) for p in list(pet.cfg["voice"].values()) + list(pet.cfg.get("say_sound", {}).values()))
        v_snd = tk.BooleanVar(value=has_voice)
        ttk.Checkbutton(form, text="Include this pet's custom sounds" + ("" if has_voice else " (none set)"),
                        variable=v_snd, state="normal" if has_voice else "disabled").grid(row=4, column=0, columnspan=2, sticky="w")
        v_side = tk.BooleanVar(value=True)
        ttk.Checkbutton(form, text="Also write preview + info files for the community repo",
                        variable=v_side).grid(row=5, column=0, columnspan=2, sticky="w")
        v_app = tk.BooleanVar(value=True)
        ttk.Checkbutton(form, text="Include my app settings (PC reactions, focus, reminders, alive)",
                        variable=v_app).grid(row=6, column=0, columnspan=2, sticky="w")
        pv = ttk.Label(top, anchor="center")
        pv.pack(side="left", padx=(12, 0), anchor="n")
        try:
            im = thumb_image(pack_preview_png(pet.cfg), 130)
            if im is not None and ImageTk is not None:
                pv.image = ImageTk.PhotoImage(im)
                pv.config(image=pv.image)
        except Exception:
            pass
        result = ttk.Label(win, wraplength=520, justify="left", foreground="gray")
        result.pack(anchor="w", padx=10)
        bf = ttk.Frame(win, padding=10)
        bf.pack(fill="x")
        saved = {}

        def save():
            name = v_name.get().strip() or pet.cfg["name"]
            path = filedialog.asksaveasfilename(parent=win, defaultextension=".pet", initialfile=name + ".pet",
                                                filetypes=[("Pet pack", "*.pet")])
            if not path:
                return
            try:
                ver = max(1, int(v_ver.get()))
            except (tk.TclError, ValueError):
                ver = 1
            info = {"name": name, "author": v_author.get(), "description": desc.get("1.0", "end"), "version": ver}
            try:
                export_pack(pet.cfg, path, info, v_snd.get(), v_side.get(),
                            self.pack_app_settings() if v_app.get() else None)
            except Exception as e:
                messagebox.showerror("Export failed", str(e), parent=win)
                return
            self.settings["author"] = v_author.get().strip()[:40]
            sh = self.settings["shared"]
            sh[pet.cfg["name"]] = {"version": ver, "description": info["description"].strip()[:400]}
            while len(sh) > 40:
                sh.pop(next(iter(sh)))
            self.save_soon()
            saved["path"] = path
            extra = " (plus %s and %s)" % (os.path.basename(os.path.splitext(path)[0]) + ".png",
                                          os.path.basename(os.path.splitext(path)[0]) + ".json") if v_side.get() else ""
            result.config(foreground="", text=(
                "Saved %s%s.\nTo share it: upload the file(s) to the 'pets' folder of your community GitHub repo. "
                "Everyone using that repo sees it with its preview in the Community window - and when you upload a "
                "new version later, they are offered an update." % (os.path.basename(path), extra)))
            show_btn.config(state="normal")
            copy_btn.config(state="normal")

        def show_folder():
            if saved.get("path"):
                open_folder(os.path.dirname(saved["path"]))

        def copy_path():
            if saved.get("path"):
                self.root.clipboard_clear()
                self.root.clipboard_append(saved["path"])

        ttk.Button(bf, text="Save pack...", command=save).pack(side="left")
        show_btn = ttk.Button(bf, text="Show in folder", command=show_folder, state="disabled")
        show_btn.pack(side="left", padx=4)
        copy_btn = ttk.Button(bf, text="Copy path", command=copy_path, state="disabled")
        copy_btn.pack(side="left")
        ttk.Button(bf, text="Close", command=win.destroy).pack(side="right")

    def do_import(self):
        path = filedialog.askopenfilename(filetypes=[("Pet pack", "*.pet *.zip")])
        if path:
            self.import_path(path)

    def import_path(self, path, src=""):
        try:
            cfg = import_pack(path, src)
            app = cfg.pop("_app", None)
            new_pet = self.spawn(cfg)
        except Exception as e:
            messagebox.showerror("Import failed", "%s\n\n%s" % (path, e))
            return
        if app and messagebox.askyesno(
                "App settings in this pack",
                "This pack also comes with its maker's app settings:\n\n"
                "  - PC reactions and app greetings\n  - Focus timer and its messages\n"
                "  - Reminder texts\n  - Alive options (diary, snow, fireworks, cake)\n\n"
                "Keep them with this pet? They switch on whenever you pick this pet, and your own "
                "settings come back when you pick another one. (Your pets, coins, streak and "
                "birthday are not touched.)"):
            self.give_app_profile(new_pet, app)

    def pack_app_settings(self):
        """The app-wide settings a pack can carry along (nothing personal like coins, streak or birthday)."""
        st = self.settings
        al = {k: st["alive"][k] for k in ("diary_on", "diary_hour", "diary_say", "snow_on", "fw_on", "cake_on")}
        return {"pc": copy.deepcopy(st["pc"]), "alive": al, "reminders": copy.deepcopy(st["reminders"]),
                "focus_work": st["focus_work"], "focus_break": st["focus_break"],
                "focus_quiet": st["focus_quiet"], "focus_perch": st["focus_perch"],
                "focus_msgs": dict(st["focus_msgs"])}

    def apply_pack_app(self, ap):
        """Take over a set of app-wide settings (everything is re-checked first)."""
        st = self.settings
        try:
            if isinstance(ap.get("pc"), dict):
                st["pc"] = clean_pc(ap["pc"])
                self.pc_load_ui()
            if isinstance(ap.get("alive"), dict):
                a = dict(st["alive"])
                a.update({k: v for k, v in ap["alive"].items()
                          if k in ("diary_on", "diary_hour", "diary_say", "snow_on", "fw_on", "cake_on")})
                st["alive"] = clean_alive(a)
                self.alive_sync_ui()
            rl = ap.get("reminders")
            if isinstance(rl, list):
                rems = copy.deepcopy(DEFAULT_REMINDERS)
                for i, r in enumerate(rl[:N_REMINDERS]):
                    if isinstance(r, dict):
                        try:
                            rems[i]["min"] = max(0, min(480, int(r.get("min", 0))))
                        except (TypeError, ValueError):
                            pass
                        if isinstance(r.get("text"), str) and r["text"].strip():
                            rems[i]["text"] = r["text"].strip()[:120]
                st["reminders"] = rems
                for (mv, tv), r in zip(self.rem_vars, rems):
                    mv.set(r["min"])
                    tv.set(r["text"])
            for key, lo, hi, var in (("focus_work", 1, 180, self.fw_var), ("focus_break", 1, 60, self.fb_var)):
                try:
                    st[key] = max(lo, min(hi, int(ap.get(key, st[key]))))
                    var.set(st[key])
                except (TypeError, ValueError):
                    pass
            for key, var in (("focus_quiet", self.fq_var), ("focus_perch", self.fp_var)):
                if isinstance(ap.get(key), bool):
                    st[key] = ap[key]
                    var.set(st[key])
            fm = ap.get("focus_msgs")
            if isinstance(fm, dict):
                st["focus_msgs"].update({k: v[:120] for k, v in fm.items()
                                         if k in DEFAULT_FOCUS_MSGS and isinstance(v, str)})
                for k, v in self.fmsg_vars.items():
                    v.set(st["focus_msgs"][k])
        except Exception as e:
            log("applying pack app settings failed: %s" % e)
        self.save_soon()

    # ---- every pet is a full small config: its own app settings too
    # cfg["app"] holds a pet's profile ({} = the pet just uses yours). Exactly one profile is live at a
    # time (self.app_owner, None = yours). While a pet's profile is live, your own settings wait in
    # settings["_app_backup"]; picking a pet without a profile brings them back.
    def capture_owner(self):
        """Write the live app settings into the pet that owns them (so your edits to them stick)."""
        if self.app_owner is not None and self.app_owner in self.pets:
            self.app_owner.cfg["app"] = self.pack_app_settings()

    def restore_own_app(self):
        """Put YOUR app settings back (call capture_owner first if the current owner should keep its edits)."""
        bk = self.settings.pop("_app_backup", None)
        self.app_owner = None
        if isinstance(bk, dict):
            self.apply_pack_app(bk)

    def use_app_profile(self, pet):
        """You picked `pet`: its app settings go live (or yours, if it has none of its own)."""
        target = pet if (pet is not None and pet.cfg.get("app")) else None
        if target is self.app_owner:
            return
        self.capture_owner()
        if target is None:
            self.restore_own_app()
        else:
            if self.app_owner is None:
                self.settings["_app_backup"] = self.pack_app_settings()
            self.apply_pack_app(target.cfg["app"])
            self.app_owner = target
        self.save_soon()

    def give_app_profile(self, pet, ap):
        """A pack's app settings become this pet's own profile (layered on YOUR settings) and go live."""
        self.capture_owner()
        bk = self.settings.get("_app_backup")
        if self.app_owner is None or not isinstance(bk, dict):
            self.settings["_app_backup"] = self.pack_app_settings()
        else:
            self.apply_pack_app(bk)                               # start from yours, not another pet's
        self.apply_pack_app(ap)
        pet.cfg["app"] = self.pack_app_settings()                 # the checked, complete version
        self.app_owner = pet
        self.own_app_var.set(True)
        self.save_soon()

    def toggle_own_app(self):
        """Checkbox: give the selected pet its own app settings (a copy of the live ones), or take them away."""
        pet = self.selected()
        if pet is None or self.loading_ui:
            return
        if self.own_app_var.get():
            self.capture_owner()
            if self.app_owner is None:
                self.settings["_app_backup"] = self.pack_app_settings()
            pet.cfg["app"] = self.pack_app_settings()
            self.app_owner = pet
        else:
            if not messagebox.askyesno("Remove this pet's app settings?",
                                       "This pet will use your own app settings again, and the ones it "
                                       "had are forgotten."):
                self.own_app_var.set(True)
                return
            pet.cfg["app"] = {}
            if pet is self.app_owner:
                self.restore_own_app()
        self.save_soon()

    # ---- per-pet voice
    def voice_refresh(self):
        pet = self.selected()
        for kind, lbl in self.voice_lbls.items():
            p = pet.cfg["voice"].get(kind) if pet else None
            lbl.config(text=os.path.basename(p)[:22] if p else "(default)")

    def voice_pick(self, kind):
        pet = self.selected()
        if pet is None:
            return
        path = filedialog.askopenfilename(
            title="Choose a sound for: " + VOICE_LABELS[kind],
            filetypes=[("Sound files", "*.wav *.mp3 *.ogg"), ("All files", "*.*")])
        if not path:
            return
        ext = os.path.splitext(path)[1].lower()
        if ext not in SOUND_EXT:
            messagebox.showerror("Can't use that sound", "Choose a .wav, .mp3 or .ogg file.")
            return
        if miniaudio is None and not (ext == ".wav" and plain_wav(path)):
            messagebox.showerror("One more install needed",
                                 "For this file, run:\n\n    pip install miniaudio\n\nthen restart the app.")
            return
        d = os.path.join(APP_DIR, "voices")
        try:
            os.makedirs(d, exist_ok=True)
            h = hashlib.sha1()
            with open(path, "rb") as f:
                for chunk in iter(lambda: f.read(1024 * 1024), b""):
                    h.update(chunk)
            dest = os.path.join(d, "%s_%s%s" % (kind, h.hexdigest()[:10], ext))
            if not os.path.exists(dest):
                shutil.copyfile(path, dest)
        except OSError as e:
            messagebox.showerror("Can't open that file", str(e))
            return
        self.root.config(cursor="watch")            # long files take a moment to convert
        self.root.update_idletasks()
        ok = playable_wav(dest)
        self.root.config(cursor="")
        if not ok:
            messagebox.showerror("Can't use that sound", "That file couldn't be read. It may be damaged, "
                                 "or an OGG using Opus instead of Vorbis.")
            return
        pet.cfg["voice"][kind] = dest
        self.save_soon()
        self.voice_refresh()
        play(kind, pet, force=True)

    def voice_clear(self, kind):
        pet = self.selected()
        if pet is not None:
            pet.cfg["voice"].pop(kind, None)
            stop_sound()
            self.save_soon()
            self.voice_refresh()

    def voice_test(self, kind):
        pet = self.selected()
        if pet is not None:
            play(kind, pet, force=True)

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
            img = make_app_icon(64)
            q = self.q

            def pet_toggle(name):                    # exactly (icon, item): pystray rejects extra arguments
                return lambda icon, item: q.put(("toggle_pet", name))

            def pet_checked(p):
                return lambda item: bool(p.cfg["visible"])

            def pet_items():                         # rebuilt each time, so it always lists your current pets
                try:
                    return [pystray.MenuItem(p.cfg["name"], pet_toggle(p.cfg["name"]), checked=pet_checked(p))
                            for p in list(self.pets)] or [pystray.MenuItem("(no pets)", None, enabled=False)]
                except Exception as e:
                    log("tray pet list failed: %s" % e)
                    return []

            menu = pystray.Menu(
                pystray.MenuItem("Show settings", lambda i, it: q.put("show"), default=True),
                pystray.MenuItem("Pets (tick = enabled)", pystray.Menu(lambda: pet_items())),
                pystray.MenuItem("Enable all pets", lambda i, it: q.put("enable_all")),
                pystray.MenuItem("Disable all pets", lambda i, it: q.put("disable_all")),
                pystray.MenuItem("Hide / show pets", lambda i, it: q.put("hide")),
                pystray.MenuItem("Pause / resume pets", lambda i, it: q.put("pause")),
                pystray.MenuItem("Start / stop focus timer", lambda i, it: q.put("focus")),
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
        stop_sound()
        try:
            self.fun.cancel()
            self.save_config()
            if self.tray:
                self.tray.stop()
            for t in self.treats:
                t.destroy()
            for t in self.toys:
                t.destroy()
            for p in self.pets:
                p.destroy()
        finally:
            self.root.destroy()

    def on_app_setting(self, *_):
        rems = []
        for i, (mv, tv) in enumerate(self.rem_vars):
            try:
                m = max(0, min(480, int(mv.get())))
            except (tk.TclError, ValueError):
                m = self.settings["reminders"][i]["min"]
            if m != self.settings["reminders"][i]["min"]:
                self.last_rem[i] = time.perf_counter()
            rems.append({"min": m, "text": tv.get().strip()[:120]})
        self.settings.update(update_repo=self.repo_var.get().strip()[:80],
                             pack_repo=self.packrepo_var.get().strip()[:80],
                             update_check=bool(self.upd_var.get()),
                             hotkeys=bool(self.hk_var.get()), sound=bool(self.snd_var.get()),
                             reminders=rems)
        SOUND_ON[0] = self.settings["sound"]
        if not SOUND_ON[0]:
            stop_sound()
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
        self.capture_owner()
        try:
            owner = self.pets.index(self.app_owner) if self.app_owner in self.pets else None
            with open(CONFIG_PATH, "w", encoding="utf-8") as f:
                json.dump({"version": 2, "app": dict(self.settings, recent=self.recent, _app_owner=owner),
                           "stats": self.stats, "unlocked": self.unlocked, "hats": self.hats,
                           "wardrobe_v": WARDROBE_VERSION, "daily": self.daily, "diary": self.diary,
                           "pets": [p.cfg for p in self.pets],
                           "friends": self.social.dump(), "fun": self.fun.data}, f, indent=2)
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
            sq = ap.get("sprite_quality")
            self.settings["sprite_quality"] = sq if sq in SPRITE_QUALITY else "balanced"
            set_sprite_quality(self.settings["sprite_quality"])
            self.settings["alive"] = clean_alive(ap.get("alive"))
            au = ap.get("author", "")
            self.settings["author"] = au.strip()[:40] if isinstance(au, str) else ""
            sh = ap.get("shared", {})
            self.settings["shared"] = {}
            for nm, rec in (list(sh.items())[:40] if isinstance(sh, dict) else []):
                if isinstance(nm, str) and isinstance(rec, dict):
                    try:
                        self.settings["shared"][nm[:40]] = {"version": max(0, min(9999, int(rec.get("version", 0)))),
                                                           "description": str(rec.get("description", ""))[:400]}
                    except (TypeError, ValueError):
                        pass
            rl = ap.get("reminders")
            if not isinstance(rl, list):                      # migrate the old single reminder
                rl = [{"min": ap.get("reminder_min", 0), "text": ap.get("reminder_text", "")}]
            rems = copy.deepcopy(DEFAULT_REMINDERS)
            for i, r in enumerate(rl[:N_REMINDERS]):
                if isinstance(r, dict):
                    try:
                        rems[i]["min"] = max(0, min(480, int(r.get("min", 0))))
                    except (TypeError, ValueError):
                        pass
                    if isinstance(r.get("text"), str) and r["text"].strip():
                        rems[i]["text"] = r["text"].strip()[:120]
            self.settings["reminders"] = rems
        if isinstance(data, dict) and isinstance(data.get("app"), dict):
            rc = data["app"].get("recent", [])
            self.recent = [r for r in rc if isinstance(r, str) and os.path.exists(r)][:8] if isinstance(rc, list) else []
            self.recent_cb["values"] = [os.path.basename(r) for r in self.recent]
        self.hk_var.set(self.settings["hotkeys"])
        self.snd_var.set(self.settings["sound"])
        self.alive_sync_ui()
        for (mv, tv), r in zip(self.rem_vars, self.settings["reminders"]):
            mv.set(r["min"])
            tv.set(r["text"])
        self._load_extra(data)
        if isinstance(data, dict) and isinstance(data.get("app"), dict):
            self.settings["pc"] = clean_pc(data["app"].get("pc"))
        self.pc_load_ui()
        if isinstance(data, dict) and isinstance(data.get("app"), dict):
            ur = data["app"].get("update_repo") or DEFAULT_UPDATE_REPO
            self.settings["update_repo"] = ur.strip()[:80] if isinstance(ur, str) else DEFAULT_UPDATE_REPO
            self.settings["update_check"] = bool(data["app"].get("update_check", True))
        pr = (data["app"].get("pack_repo") if isinstance(data, dict) and isinstance(data.get("app"), dict) else "") or DEFAULT_PACK_REPO
        self.settings["pack_repo"] = pr.strip()[:80] if isinstance(pr, str) else DEFAULT_PACK_REPO
        self.repo_var.set(self.settings["update_repo"])
        self.packrepo_var.set(self.settings["pack_repo"])
        self.upd_var.set(self.settings["update_check"])
        SOUND_ON[0] = self.settings["sound"]
        if isinstance(data, dict):
            self.social.load(data.get("friends"))
            self.fun.data = self.fun.clean(data.get("fun"))
        self.fun.load_ui()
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
        self.app_owner = None                            # whose app settings were live when we last saved
        ap = data.get("app") if isinstance(data, dict) and isinstance(data.get("app"), dict) else {}
        oi, bk = ap.get("_app_owner"), self.settings.get("_app_backup")
        if isinstance(oi, int) and not isinstance(oi, bool) and 0 <= oi < len(self.pets) \
                and self.pets[oi].cfg.get("app") and isinstance(bk, dict):
            self.app_owner = self.pets[oi]
        elif isinstance(bk, dict):                       # owner is gone: put your own settings back
            self.apply_pack_app(bk)
            self.settings.pop("_app_backup", None)
        self.use_app_profile(self.selected())            # the pet you see selected decides which settings are live
        self.hat_sync()                                  # library may have been loaded from the config

    # ---- main loop
    def rect_of(self, hwnd):
        """Rect of a tracked window, "min" if hidden/minimised, None if it no longer exists."""
        if not IS_WIN:
            return None
        try:
            if not u32.IsWindow(hwnd):
                return None
            if u32.IsIconic(hwnd) or not u32.IsWindowVisible(hwnd):
                return "min"
            r = RECT()
            if not u32.GetWindowRect(hwnd, ctypes.byref(r)):
                return None
            return (r.left, r.top, r.right, r.bottom)
        except Exception:
            return None

    def find_dock(self, x, y, h):
        """If the pet was dropped on/near a window's title bar, return (hwnd, fraction across)."""
        if not IS_WIN:
            return None
        try:
            feet = int(y + h / 2.0)
            for below in (8, 30, 70, 120, int(h) + 50):
                hw = u32.WindowFromPoint(POINT(int(x), feet + below))
                if not hw:
                    continue
                root = u32.GetAncestor(hw, 2) or hw
                if u32.IsIconic(root) or not u32.IsWindowVisible(root):
                    continue
                if u32.GetWindowLongW(root, -20) & WS_EX_TRANSPARENT:
                    continue                          # one of our own click-through windows
                buf = ctypes.create_unicode_buffer(64)
                u32.GetClassNameW(root, buf, 64)
                if buf.value in ("Progman", "WorkerW", "Shell_TrayWnd", "Shell_SecondaryTrayWnd"):
                    continue
                r = RECT()
                if not u32.GetWindowRect(root, ctypes.byref(r)):
                    continue
                w = r.right - r.left
                if w < 120 or r.bottom - r.top < 60 or not (r.left <= x <= r.right):
                    continue
                if -h - 50 <= feet - r.top <= 150:    # near the top edge / title bar
                    return int(root), max(0.05, min(0.95, (x - r.left) / float(w)))
        except Exception:
            log("find_dock failed: " + traceback.format_exc())
        return None

    def floor_at(self, x, y):
        """(top of the taskbar, left, right) of the work area on the monitor nearest (x, y)."""
        if IS_WIN:
            try:
                mi = MONITORINFO()
                mi.cbSize = ctypes.sizeof(MONITORINFO)
                hm = u32.MonitorFromPoint(POINT(int(x), int(y)), 2)
                if hm and u32.GetMonitorInfoW(hm, ctypes.byref(mi)):
                    w = mi.rcWork
                    return w.bottom, w.left, w.right
            except Exception:
                pass
        return self.oy + self.sh - 40, self.ox, self.ox + self.sw

    def drop_print(self, pet, x, y, vx, vy, side):
        """Leave one paw print under the pet's feet; it fades away on its own (see paws_tick)."""
        n = math.hypot(vx, vy)
        if not LAYERED_OK or self.hidden or n < 20:
            return
        ux, uy = vx / n, vy / n
        size = int(max(10, min(38, 0.2 * max(pet.w, pet.h))))
        ang = int(round(math.degrees(math.atan2(ux, -uy)) / 15.0)) * 15       # toes point where it is going
        ent = paw_entry(pet.paw_color(), size, ang % 360)
        off = side * 0.12 * max(pet.w, pet.h)                                  # left / right foot
        cx, cy = x - uy * off, y + 0.36 * pet.h + ux * off
        now = time.perf_counter()
        if self.paw_pool:
            win = self.paw_pool.pop()
        elif len(self.paws) >= MAX_PAWS:
            win = self.paws.pop(0)["win"]                                      # recycle the oldest
        else:
            try:
                win = LayeredWindow()
            except Exception:
                return
        self.paws.append({"win": win, "ent": ent, "born": now, "life": float(pet.cfg["print_life"]), "lvl": -1,
                          "l": int(cx - ent.size[0] / 2.0), "t": int(cy - ent.size[1] / 2.0)})

    def paws_tick(self, now):
        keep = []
        for p in self.paws:
            f = (now - p["born"]) / p["life"]
            a = 1.0 if f < 0.3 else 1.0 - (f - 0.3) / 0.7           # hold, then fade out
            lvl = int(a * 12)
            if self.hidden or f >= 1.0 or lvl <= 0:
                try:
                    p["win"].show(False)
                except Exception:
                    pass
                self.paw_pool.append(p["win"])
                continue
            if lvl != p["lvl"]:                                       # only redraw when the opacity step changes
                p["lvl"] = lvl
                try:
                    p["win"].draw(p["ent"], p["l"], p["t"], int(255 * 0.75 * lvl / 12.0))
                except Exception:
                    pass
            keep.append(p)
        self.paws = keep
        while len(self.paw_pool) > 12:                                # don't hoard idle windows
            self.paw_pool.pop().destroy()

    def foreground_rect(self):
        self.fg_hwnd = 0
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
            self.fg_hwnd = int(hwnd)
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
        if e.grab_owner is not None and e.grab_owner not in self.toys and (e.grab_owner not in self.pets or not e.grab_owner.on_screen):
            e.grab_owner = None
        fast = e.focus_perch or any(p.cfg["perch_on"] and p.cfg["perch_always"] for p in self.pets)
        if now - self.last_win > (0.0 if fast else 0.4):
            self.last_win = now
            e.winrect = (self.foreground_rect()
                         if e.focus_perch or any(p.cfg["perch_on"] or (p.cfg["ledge_on"] and p.cfg["ledge_win"])
                                                 for p in self.pets) else None)
            e.winhwnd = self.fg_hwnd if e.winrect else 0
        if IS_WIN and self.settings["hotkeys"]:
            mods = key_down(0x11) and key_down(0x12) and key_down(0x10)
            for ch, act in (("H", "hide"), ("T", "treat"), ("S", "panel"),
                            ("P", "pause"), ("F", "treatmode"), ("G", "focus"), ("1", "trick:roll"),
                            ("2", "trick:dance"), ("3", "trick:sit"), ("4", "trick:speak")):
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
                    self.set_enabled(p, not p.cfg["visible"])
                self.hk["pet" + ch] = down

    def process_queue(self):
        while True:
            try:
                cmd = self.q.get_nowait()
            except queue.Empty:
                return
            if isinstance(cmd, tuple) and cmd and cmd[0] == "update":
                self.show_update_result(*cmd[1:])
            elif isinstance(cmd, tuple) and cmd and cmd[0] == "packupd":
                self.show_pack_updates(cmd[1], cmd[2])
            elif isinstance(cmd, tuple) and cmd and cmd[0] == "packapply":
                n = self.apply_downloaded(cmd[1], cmd[2])
                messagebox.showinfo("Pet pack updates", "Updated %d pack(s); %d of your pets refreshed." % (len(cmd[1]), n))
            elif isinstance(cmd, tuple) and cmd and cmd[0] == "toggle_pet":
                p = next((p for p in self.pets if p.cfg["name"] == cmd[1]), None)
                if p is not None:
                    self.set_enabled(p, not p.cfg["visible"])
            elif cmd == "enable_all":
                self.set_all_enabled(True)
            elif cmd == "disable_all":
                self.set_all_enabled(False)
            elif cmd == "focus":
                self.focus_toggle()
            elif isinstance(cmd, str) and cmd.startswith("trick:"):
                self.do_trick(cmd[6:])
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
            e.find_dock, e.rect_of = self.find_dock, self.rect_of
            e.floor_at, e.paw = self.floor_at, self.drop_print
            e.stat = self.bump_stat
            e.hats = self.open_items()
            e.game_catch = bool(self.game and self.game["kind"] == "catch")
            e.caught = self.game_caught
            e.quiet = bool(self.focus and self.focus["phase"] == "work" and self.settings["focus_quiet"])
            e.focus_perch = bool(self.focus and self.focus["phase"] == "work" and self.settings["focus_perch"])
            if not self.paused and not self.hidden and any(p.cfg["visible"] for p in self.pets):
                self.stats["seconds"] += dt
            self.focus_tick(t0)
            self.game_tick(t0, dt)
            kt = self.pc.total_keys
            if kt > self.keys_seen:
                self.stats["keys"] += kt - self.keys_seen
            self.keys_seen = kt
            try:
                self.alive_tick(t0, dt)
            except Exception:
                log("alive error: " + traceback.format_exc())
            if t0 - self.ach_tick > 2:
                self.ach_tick = t0
                self.check_achievements()
                try:
                    self.daily_tick()
                except Exception:
                    log("daily goals error: " + traceback.format_exc())
            e.by_name = {p.cfg["name"]: p for p in self.pets}
            e.pets, e.paused = self.pets, self.paused
            self.poll_input(t0, dt)
            self.pc_tick(t0)
            e.toys, e.shared_play = self.toys, self.shared_play
            self.toy_tick(e)
            self.social.tick(e, bool(self.game or e.focus_perch or e.quiet or self.fun.cur))
            try:
                self.fun.tick(e)
            except Exception:
                log("fun error: " + traceback.format_exc())
                self.fun.cancel()
            for t in list(self.treats):
                if t0 - t.born > 90:
                    self.remove_treat(t)
            for i, r in enumerate(self.settings["reminders"]):
                if r["min"] > 0 and r["text"] and t0 - self.last_rem[i] >= r["min"] * 60:
                    self.last_rem[i] = t0
                    vis = [p for p in self.pets if p.cfg["visible"]]
                    if vis and not self.hidden:
                        talker = next((p for p in vis if p.cfg["speech"]), vis[0])
                        talker.say(r["text"], 8, force=True)
                        play("squeak")
            for pet in list(self.pets):
                try:
                    pet.update(e)
                except Exception:
                    log("pet update error: " + traceback.format_exc())
            try:
                self.paws_tick(t0)
            except Exception:
                log("paws error: " + traceback.format_exc())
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
            self.pv_n = getattr(self, "pv_n", 0) + 1
            if self.pv_n % 8 == 0:
                self.refresh_stats()
                self.refresh_pc()
                self.fun.refresh()
            self.root.after(120, self.update_preview)
        except tk.TclError:
            pass
        except Exception:
            log("preview error: " + traceback.format_exc())
            self.root.after(500, self.update_preview)

    def run(self):
        self.root.mainloop()


# ================= EXTRAS: notes, timers, memory, app opinions, silly physics =================
X_PATH = os.path.join(HOME, ".pet_cursor_studio_extras.json")
X = {"plans": [], "events": {}, "notes": [], "timers": [], "seen": 0, "throws": {}}
try:
    with open(X_PATH, encoding="utf-8") as _f:
        X.update(json.load(_f))
except (OSError, ValueError):
    pass
XR = {"app": None, "ring": 0.0, "nag": 0.0, "slow": 0.0, "save": 0.0, "said": {}}

def x_save():
    try:
        with open(X_PATH, "w", encoding="utf-8") as f:
            json.dump(X, f)
    except OSError:
        pass

def x_look(p):
    t = time.time()
    fat = getattr(p, "fat", 0)
    return (getattr(p, "gone", False), bool(getattr(p, "splat", 0)), fat, int(p.x // 12) if fat >= 7 else 0,
            bool(getattr(p, "chute", False)), getattr(p, "silly", "") if t < getattr(p, "silly_until", 0) else "",
            t < getattr(p, "box_until", 0), W["weather"], X.get("wear", ""), "balloon" in X.get("own", []),
            bool(X["notes"] or X.get("plans")))

def x_care():
    today = str(datetime.date.today())
    if X.get("care_day") != today:
        X["care_day"], X["care"] = today, 0
    return X["care"]

def gift_wait():
    """Seconds until the next gift: 10 per 8 hours, up to 8 more for care and 7 for streak."""
    app = XR["app"]
    streak = app.daily.get("streak", 0) if app else 0
    per_day = 10 + min(8, x_care() // 3) + min(7, streak)
    return 8 * 3600.0 / per_day * random.uniform(0.3, 1.7)

def x_window(app):
    w = tk.Toplevel(app.root)
    w.title("Reminders & timers")
    w.attributes("-topmost", True)
    now = datetime.datetime.now() + datetime.timedelta(hours=1)
    note, mins, box = tk.StringVar(), tk.StringVar(value="20"), ttk.Frame(w)
    day, clock = tk.StringVar(value=now.strftime("%Y-%m-%d")), tk.StringVar(value=now.strftime("%H:%M"))
    msg = ttk.Label(w, foreground="red")

    def fill():
        for c in box.winfo_children():
            c.destroy()
        rows = [("plans", n, time.strftime("%a %d %b %H:%M  ", time.localtime(n[0])) + n[1]) for n in sorted(X["plans"])]
        rows += [("notes", n, "NOW: " + n) for n in X["notes"]]
        rows += [("timers", t, "Timer at " + time.strftime("%H:%M", time.localtime(t))) for t in X["timers"]]
        for key, item, label in rows:
            r = ttk.Frame(box)
            r.pack(fill="x")
            ttk.Label(r, text=label, wraplength=320).pack(side="left")
            ttk.Button(r, text="Done" if key == "notes" else "Delete",
                       command=lambda k=key, i=item: drop(k, i)).pack(side="right")

    def drop(key, item):
        if item in X[key]:
            X[key].remove(item)
        x_save()
        fill()

    def add_plan():
        try:
            when = time.mktime(time.strptime(day.get().strip() + " " + clock.get().strip(), "%Y-%m-%d %H:%M"))
        except (ValueError, OverflowError):
            msg.config(text="Use a date like 2026-12-24 and a time like 18:30")
            return
        if when <= time.time() or not note.get().strip():
            msg.config(text="Write something and pick a time in the future")
            return
        X["plans"].append([when, note.get().strip()[:120]])
        note.set("")
        msg.config(text="")
        x_save()
        fill()

    def add_timer():
        try:
            m = float(mins.get())
        except ValueError:
            return
        if 0 < m <= 1440:
            X["timers"].append(time.time() + m * 60)
            x_save()
            fill()

    for label, var in (("Remind me to", note), ("Date (YYYY-MM-DD)", day), ("Time (24h HH:MM)", clock),
                       ("Or timer (minutes)", mins)):
        r = ttk.Frame(w, padding=2)
        r.pack(fill="x")
        ttk.Label(r, text=label, width=20).pack(side="left")
        ttk.Entry(r, textvariable=var, width=28).pack(side="left")
    r = ttk.Frame(w)
    r.pack()
    ttk.Button(r, text="Add reminder", command=add_plan).pack(side="left")
    ttk.Button(r, text="Start timer", command=add_timer).pack(side="left")
    ttk.Button(r, text="Stop alarm", command=lambda: XR.update(ring=0)).pack(side="left")
    msg.pack()
    box.pack(fill="both", padx=4, pady=4)
    fill()

def x_foreground_title():
    if not IS_WIN:
        return ""
    buf = ctypes.create_unicode_buffer(256)
    u = ctypes.windll.user32
    u.GetWindowTextW(ctypes.c_void_p(u.GetForegroundWindow()), buf, 256)
    return buf.value.lower()

def x_tick(app):
    now = time.time()
    if now < XR["slow"]:
        return
    XR["slow"] = now + 1
    p = app.fun.pick_pet()
    ready = [n for n in X["plans"] if n[0] <= now]
    if ready:
        X["plans"] = [n for n in X["plans"] if n[0] > now]
        X["notes"] += [n[1] for n in ready]
        XR["nag"] = 0
        x_save()
    due = [t for t in X["timers"] if t <= now]
    if due:
        X["timers"] = [t for t in X["timers"] if t > now]
        XR["ring"] = now + 30
        x_save()
    if now > XR["save"]:
        XR["save"], X["seen"] = now + 60, now
        x_save()
    if not p or app.hidden:
        return
    p.now = time.perf_counter()
    if now < XR["ring"]:
        p.say("TIME'S UP!!", 1.5, force=True)
        play("squeak", p)
    elif X["notes"]:
        if now > XR["nag"]:
            XR["nag"] = now + 45
        if XR["nag"] - now > 40:          # comes to bug you for a few seconds
            p.say("Don't forget: " + X["notes"][0], 2, force=True)
    title = x_foreground_title()
    for word, line in (("steam", "STEAM!! What are we playing?!"), ("excel", "Spreadsheets... so bored..."),
                       ("youtube", "YouTube? At this hour? Go to bed.")):
        if word in title and now > XR["said"].get(word, 0):
            if word == "youtube" and not 0 <= time.localtime().tm_hour < 5:
                continue
            XR["said"][word] = now + 600
            p.say(line, 4)
            if word == "steam":
                p.start_react(p.now, "triple hop")

def x_greet(app):
    p = app.fun.pick_pet()
    if not p:
        return
    p.now = time.perf_counter()
    days = int((time.time() - X["seen"]) // 86400) if X["seen"] else 0
    yday = str(datetime.date.today() - datetime.timedelta(days=1))
    if days >= 1:
        p.say("You were gone for %d day%s??" % (days, "s" if days > 1 else ""), 6, force=True)
    elif X["throws"].get(yday, 0) >= 10:
        p.joy = 10.0
        p.say("You threw me %d times yesterday. Hmph." % X["throws"][yday], 6, force=True)

_x_build_entry = build_entry
def build_entry(frame, angle, shadow, zzz, fx=None, hat=None, mirror=False, acc=None):
    p = VOICE[0]
    fat = getattr(p, "fat", 0) if p else 0
    splat = p and getattr(p, "splat", 0)
    if splat:
        frame = frame.resize((max(1, int(frame.width * 0.35)), int(frame.height * 1.25)))
    elif fat:
        frame = frame.resize((int(frame.width * (1 + 0.05 * fat)), frame.height))
        if fat >= 7:                       # too round to walk: roll
            frame = frame.rotate(-(p.x * 0.8) % 360, expand=True)
    e = _x_build_entry(frame, angle, shadow, zzz, fx, hat, mirror, acc)
    chute = p and getattr(p, "chute", False) and p.thrown is not None and p.thrown[1] > 0
    note = p and X["notes"] and XR["app"] and p is XR["app"].fun.pick_pet()
    if not (chute or note):
        return e
    w, h = e.img.size
    im = Image.new("RGBA", (w, h * 2), (0, 0, 0, 0))
    im.alpha_composite(e.img, (0, h // 2))
    d = ImageDraw.Draw(im)
    if chute:
        box = (w * 0.15, h * 0.2, w * 0.85, h * 0.9)
        d.pieslice(box, 180, 360, fill=(235, 70, 70, 255), outline=(60, 30, 30, 255))
        for x in (0.17, 0.5, 0.83):
            d.line((w * x, h * 0.55, w * 0.5, h * 0.85), fill=(60, 30, 30, 255), width=2)
    if note:
        s = max(12, frame.width // 3)
        x, y = w // 2 + frame.width // 6, h
        d.rectangle((x, y, x + s, y + s), fill=(255, 232, 90, 255), outline=(120, 100, 20, 255))
        for k in (1, 2, 3):
            d.line((x + 3, y + k * s // 4, x + s - 3, y + k * s // 4), fill=(120, 100, 20, 255))
    return Entry(im)

_x_fly = Pet._fly
def _x_fly_new(self, env, dt):
    vx, vy = self.thrown
    hw = self.w / 2.0
    if getattr(self, "splat", 0):
        self.y += 70 * dt
        self.tumble = 0.0
        if self.now > self.splat:
            self.splat = 0
            self.thrown = [150.0 * self.splat_dir, 0.0]
        elif self.y > env.oy + env.sh - self.h / 2.0 - 40:
            self.splat = self.now
            self.splat_dir = 1 if self.x < env.ox + env.sw / 2 else -1
        return
    nx = self.x + vx * dt
    if abs(vx) > 1500 and (nx < env.ox + hw or nx > env.ox + env.sw - hw):
        left = vx < 0
        self.splat, self.splat_dir = self.now + 3, 1 if left else -1
        self.x = env.ox + hw * 0.35 if left else env.ox + env.sw - hw * 0.35
        self.thrown, self.chute = [0.0, 0.0], False
        play("boing")
        self.say("SPLAT.", 2)
        return
    if self.y < env.oy + env.sh * 0.2:
        self.chute = True
    if getattr(self, "chute", False) and vy > 0:
        self.thrown = [vx * 0.97, min(vy, 140 - 2600 * dt)]
    _x_fly(self, env, dt)
Pet._fly = _x_fly_new

_x_update = Pet.update
def _x_update_new(self, env):
    if self.thrown is None:
        self.chute, self.splat = False, 0
    if getattr(self, "fat", 0) and env.now > self.diet:
        self.fat, self.diet = self.fat - 1, env.now + 20       # slims down one step every 20 s
        if self.fat == 6:
            self.now = env.now
            self.say("Phew! I can walk again!", 2.5)
    app, t = XR["app"], time.time()
    self.alarm = bool(app and self is app.fun.pick_pet()
                      and (t < XR["ring"] or (X["notes"] and XR["nag"] - t > 40)))
    self.alarm = self.alarm or bool(getattr(self, "goal", None))
    _x_update(self, env)
Pet.update = _x_update_new

_x_fed = Pet.on_fed
def _x_fed_new(self):
    _x_fed(self)
    X["care"] = x_care() + 1
    self.fat, self.diet = min(8, getattr(self, "fat", 0) + 1), self.now + 25
    if self.fat >= 7:
        self.say("I... can only... roll.", 3)
Pet.on_fed = _x_fed_new

_x_bump = Pet.bump
def _x_bump_new(self, key, n=1):
    _x_bump(self, key, n)
    if key == "throws":
        d = str(datetime.date.today())
        X["throws"] = {k: v for k, v in X["throws"].items() if k >= str(datetime.date.today() - datetime.timedelta(days=2))}
        X["throws"][d] = X["throws"].get(d, 0) + n
Pet.bump = _x_bump_new

def x_snap(app, pet, x, y):
    app.fun.cancel()
    pet.now = time.perf_counter()
    pet.say("THAT'S IT!! *SNAP*", 4, force=True)
    pet.start_react(pet.now, "shake")
    holder = Holder(app)
    im = Image.new("RGBA", (120, 80), (0, 0, 0, 0))
    d = ImageDraw.Draw(im)
    d.line((5, 70, 52, 30), fill=(130, 85, 40, 255), width=6)
    d.line((68, 35, 115, 72), fill=(130, 85, 40, 255), width=6)
    def fall(i=0):
        if i >= 40:
            holder.win.destroy()
            return
        safe_draw(holder, Entry(im), int(x), int(y + i * i * 0.1), 255)
        app.root.after(30, fall, i + 1)
    fall()

_x_cast = Fishing.cast
def _x_cast_new(self, now, msg=""):
    _x_cast(self, now, msg)
    if msg.startswith(("Too early", "It got away")):
        self.fails = getattr(self, "fails", 0) + 1
        if self.fails == 3:
            app = self.fun.app
            app.root.after(1, x_snap, app, self.pet, self.pet.x - 60, self.pet.y - 40)
    elif not msg:
        self.fails = 0
Fishing.cast = _x_cast_new

_x_ui = App.build_ui
def _x_ui_new(self):
    _x_ui(self)
    XR["app"] = self
    bar = tk.Menu(self.root)
    bar.add_command(label="Reminders", command=lambda: x_window(self))
    self.root.config(menu=bar)
    self.root.after(3000, x_greet, self)
App.build_ui = _x_ui_new

_x_apptick = App.tick
def _x_apptick_new(self):
    try:
        x_tick(self)
    except Exception:
        log("extras error: " + traceback.format_exc())
    _x_apptick(self)
App.tick = _x_apptick_new


# ================= EXTRAS 2: file muncher, UFO, cursor thief, graffiti, slime boss =================
Y = {"ufo": None, "thief": None, "boss": None, "art": [], "mouth": None,
     "next_event": time.time() + random.uniform(180, 900), "next_art": time.time() + 600}

def y_pic(w, h, draw):
    im = Image.new("RGBA", (w, h), (0, 0, 0, 0))
    draw(ImageDraw.Draw(im))
    return Entry(im)

def y_cursor(d):
    d.polygon([(2, 2), (2, 26), (9, 20), (14, 30), (19, 28), (14, 18), (23, 18)], fill="white", outline="black")

def y_ufo(d):
    d.polygon([(55, 50), (105, 50), (150, 200), (10, 200)], fill=(190, 255, 150, 90))
    d.ellipse((50, 5, 110, 50), fill=(150, 220, 255, 230))
    d.ellipse((10, 25, 150, 60), fill=(150, 150, 170, 255), outline=(60, 60, 80, 255))

def y_slime(d):
    d.pieslice((0, 10, 180, 190), 180, 360, fill=(90, 210, 90, 235), outline=(30, 110, 30, 255))
    for x in (60, 108):
        d.ellipse((x, 45, x + 14, 65), fill="black")

def y_recycle(path):
    class OP(ctypes.Structure):
        _fields_ = [("hwnd", ctypes.c_void_p), ("func", ctypes.c_uint), ("src", ctypes.c_void_p),
                    ("dst", ctypes.c_void_p), ("flags", ctypes.c_ushort), ("aborted", ctypes.c_int),
                    ("maps", ctypes.c_void_p), ("title", ctypes.c_void_p)]
    buf = ctypes.create_unicode_buffer(os.path.abspath(path) + "\0")
    # delete, allow undo, and let Windows warn first if it could not be recovered
    op = OP(None, 3, ctypes.cast(buf, ctypes.c_void_p), None, 0x40 | 0x10 | 0x4 | 0x4000, 0, None, None)
    return ctypes.windll.shell32.SHFileOperationW(ctypes.byref(op)) == 0 and not op.aborted

def y_eat(app, event):
    p = app.fun.pick_pet()
    for path in app.root.tk.splitlist(event.data):
        if not (p and IS_WIN and os.path.isfile(path)):
            continue
        p.now = time.perf_counter()
        if y_recycle(path):
            p.say("NOM. %s (it's in the Recycle Bin)" % os.path.basename(path)[:30], 4, force=True)
            p.start_react(p.now, "jelly")
            play("munch", p)
        else:
            p.say("Couldn't eat that one.", 3, force=True)

def y_mouth(app, p):
    """A nearly invisible window that follows the pet and catches dropped files."""
    if not (HAVE_DND and IS_WIN):
        return
    m = Y["mouth"]
    if m is None:
        m = Y["mouth"] = tk.Toplevel(app.root)
        m.overrideredirect(True)
        m.attributes("-topmost", True)
        m.attributes("-alpha", 0.01)
        m.drop_target_register(DND_FILES)
        m.dnd_bind("<<Drop>>", lambda e: y_eat(app, e))
    if p and p.cfg["visible"] and not app.hidden:
        m.deiconify()
        m.geometry("%dx%d+%d+%d" % (p.w, p.h, p.x - p.w / 2, p.y - p.h / 2))
    else:
        m.withdraw()

def y_start(app, kind):
    p = app.fun.pick_pet()
    if not p or Y[kind]:
        return
    p.now = time.perf_counter()
    if kind == "ufo":
        Y["ufo"] = {"t": time.time(), "w": Holder(app), "pet": p}
    elif kind == "thief":
        Y["thief"] = {"t": time.time(), "w": Holder(app), "pet": p}
        p.say("Yoink! Mine now.", 3, force=True)
    else:
        Y["boss"] = {"hp": 20, "w": Holder(app), "x": app.ox + app.sw // 2, "y": app.oy + app.sh - 140}
        p.say("A GIANT SLIME! Click it, help me!", 4, force=True)

def y_end(kind):
    a, Y[kind] = Y[kind], None
    a["w"].win.destroy()
    if "pet" in a:
        a["pet"].goal, a["pet"].gone = None, False

def y_tick(app):
    now, (px, py), p = time.time(), app.pointer(), app.fun.pick_pet()
    y_mouth(app, p)
    if not p or app.hidden or app.paused:
        return
    if now > Y["next_event"]:
        Y["next_event"] = now + random.uniform(300, 2400)        # 5 to 40 minutes, never the same
        on = [k for k in ("ufo", "thief", "boss") if X["events"].get(k, True)]
        if on and not (Y["ufo"] or Y["thief"] or Y["boss"] or Z["race"] or p.asleep):
            y_start(app, random.choice(on))
    u = Y["ufo"]
    if u:
        q, age = u["pet"], now - u["t"]
        q.gone = 1.5 < age < 5
        safe_draw(u["w"], y_pic(160, 200, y_ufo), int(q.x - 80), int(q.y - 170), 255)
        if age > 6.5:
            q.silly, q.silly_until = random.choice(("cone", "propeller", "duck")), now + 120
            q.now = time.perf_counter()
            q.say("...what am I WEARING?", 4, force=True)
            y_end("ufo")
    c = Y["thief"]
    if c:
        q = c["pet"]
        dx, dy = q.x - px, q.y - py
        d = math.hypot(dx, dy) or 1
        gx = max(app.ox + 60, min(app.ox + app.sw - 60, q.x + dx / d * 300))
        gy = max(app.oy + 60, min(app.oy + app.sh - 100, q.y + dy / d * 300))
        if abs(gx - q.x) < 80 and abs(gy - q.y) < 80:          # cornered: dash across the screen
            gx, gy = app.ox + app.sw / 2, app.oy + app.sh / 2
        q.goal = (gx, gy)
        cx, cy = q.x + q.w / 3, q.y
        safe_draw(c["w"], y_pic(32, 32, y_cursor), int(cx), int(cy), 255)
        caught = math.hypot(px - cx, py - cy) < 30 and now - c["t"] > 1
        if caught or now - c["t"] > 30:
            q.now = time.perf_counter()
            q.say("Aww, fine. Take it." if caught else "Keeping it! ...ok no, boring.", 3, force=True)
            y_end("thief")
    b = Y["boss"]
    if b:
        safe_draw(b["w"], y_pic(180, 110, y_slime), b["x"] - 90, b["y"] - 50, 100 + b["hp"] * 7)
        p.goal = (b["x"] - 120, b["y"])
        if app.env.click and math.hypot(px - b["x"], py - b["y"]) < 90:
            b["hp"] -= 1
            play("boing", p)
        if b["hp"] <= 0:
            y_end("boss")
            p.goal = None
            app.fun.data["points"] += 250
            p.now = time.perf_counter()
            p.say("WE WON! It dropped a Golden Slime Core! +250", 6, force=True)
            X["core"] = X.get("core", 0) + 1
            x_save()
            p.show_fx("confetti", 4)
    if now > Y["next_art"] and len(Y["art"]) < 6:
        Y["next_art"] = now + 60
        if now - XR.get("attn", now) > 600:
            col = random.choice(("red", "blue", "orange", "purple", "green"))
            pts = [(random.randint(8, 132), random.randint(8, 92)) for _ in range(9)]
            a = {"w": Holder(app), "e": y_pic(140, 100, lambda d: d.line(pts, fill=col, width=5, joint="curve")),
                 "x": int(p.x - 70), "y": int(p.y - 50), "a": 255, "last": (px, py)}
            safe_draw(a["w"], a["e"], a["x"], a["y"], 255)
            Y["art"].append(a)
    for a in list(Y["art"]):
        if 0 <= px - a["x"] <= 140 and 0 <= py - a["y"] <= 100 and (px, py) != a["last"]:
            a["a"] -= int(min(40, math.hypot(px - a["last"][0], py - a["last"][1]) / 3)) + 1
            if a["a"] <= 30:
                a["w"].win.destroy()
                Y["art"].remove(a)
            else:
                safe_draw(a["w"], a["e"], a["x"], a["y"], a["a"])
        a["last"] = (px, py)

XR["attn"] = time.time()
_y_petted = Pet.on_petted
def _y_petted_new(self):
    XR["attn"] = time.time()
    _y_petted(self)
Pet.on_petted = _y_petted_new

_y_build = build_entry
def build_entry(frame, angle, shadow, zzz, fx=None, hat=None, mirror=False, acc=None):
    e = _y_build(frame, angle, shadow, zzz, fx, hat, mirror, acc)
    p = VOICE[0]
    if p and getattr(p, "gone", False):
        return Entry(Image.new("RGBA", e.img.size, (0, 0, 0, 0)))
    if not (p and time.time() < getattr(p, "silly_until", 0)):
        return e
    im = e.img.copy()
    d = ImageDraw.Draw(im)
    x, y, s = im.width / 2, im.height / 2 - frame.height / 2, frame.width / 4
    if p.silly == "cone":
        d.polygon([(x, y - s), (x - s * 0.7, y + s * 0.6), (x + s * 0.7, y + s * 0.6)], fill=(255, 130, 20, 255))
    elif p.silly == "duck":
        d.ellipse((x - s * 0.7, y - s * 0.1, x + s * 0.7, y + s * 0.6), fill=(255, 220, 40, 255))
        d.ellipse((x, y - s * 0.6, x + s * 0.7, y + s * 0.1), fill=(255, 220, 40, 255))
    else:
        d.pieslice((x - s * 0.7, y, x + s * 0.7, y + s), 180, 360, fill=(60, 110, 230, 255))
        d.line((x - s, y - s * 0.2, x + s, y - s * 0.2), fill=(220, 40, 40, 255), width=4)
        d.line((x, y - s * 0.2, x, y), fill=(40, 40, 40, 255), width=3)
    return Entry(im)

_y_ui = App.build_ui
def _y_ui_new(self):
    _y_ui(self)
    bar = self.root.nametowidget(self.root["menu"])
App.build_ui = _y_ui_new

_y_tick_app = App.tick
def _y_tick_new(self):
    try:
        y_tick(self)
    except Exception:
        log("extras 2 error: " + traceback.format_exc())
    _y_tick_app(self)
App.tick = _y_tick_new


# ================= EXTRAS 3: fish & gift shop, house, pet racing =================
Z = {"house": None, "home": False, "race": None, "fx": 0.0}
for _k, _v in (("coins", 0), ("own", []), ("wear", ""), ("decor", [])):
    X.setdefault(_k, _v)
Z_SHOP = [("cone", "Traffic cone hat", 60), ("propeller", "Propeller hat", 120), ("duck", "Duck hat", 150),
          ("balloon", "Balloon toy", 80), ("hearts", "Heart effect", 200), ("bed", "Cosy bed", 100)]
Z_SHOP += [(k, n, c) for n, k, c in SHOP_ITEMS]

def z_value(key, it):
    return int(it[3]) if key == "fish" else max(2, int(60 / it[2]))

def z_shop(app):
    w = tk.Toplevel(app.root)
    w.title("Fish & gift shop")
    w.attributes("-topmost", True)

    def draw():
        for c in w.winfo_children():
            c.destroy()
        ttk.Label(w, text="Coins: %d" % X["coins"], padding=6).pack()
        for key in ("fish", "gifts"):
            have = app.fun.data[key]
            spare = [(it, have[it[0]] - 1) for it in app.fun.items(key) if have.get(it[0], 0) > 1]
            total = sum(z_value(key, it) * n for it, n in spare)
            ttk.Button(w, text="Sell spare %s (+%d)" % (key, total),
                       command=lambda k=key, s=spare, t=total: sell(k, s, t)).pack(fill="x", padx=8)
        for kind, name, cost in Z_SHOP:
            text = "%s: %d coins" % (name, cost)
            if kind in X["own"]:
                text = name + (" (wearing)" if X["wear"] == kind else " (owned)")
            ttk.Button(w, text=text, command=lambda k=kind, c=cost: buy(k, c)).pack(fill="x", padx=8)
        ttk.Label(w, text="House decorations (up to 6)", padding=6).pack()
        row = ttk.Frame(w)
        row.pack()
        owned = [it for it in app.fun.items("gifts") if app.fun.data["gifts"].get(it[0])]
        for i, it in enumerate(owned):
            mark = "* " if it[0] in X["decor"] else ""
            ttk.Button(row, text=mark + it[1], command=lambda g=it[0]: decorate(g)).grid(row=i // 3, column=i % 3)

    def sell(key, spare, total):
        for it, _n in spare:
            app.fun.data[key][it[0]] = 1
        X["coins"] += total
        app.save_soon()
        x_save()
        draw()

    def buy(kind, cost):
        if kind not in X["own"]:
            if X["coins"] < cost:
                return
            X["coins"] -= cost
            X["own"].append(kind)
        if kind in ("cone", "propeller", "duck"):
            X["wear"] = "" if X["wear"] == kind else kind
        x_save()
        app.hat_sync()
        draw()

    def decorate(g):
        if g in X["decor"]:
            X["decor"].remove(g)
        else:
            X["decor"] = (X["decor"] + [g])[-6:]
        x_save()
        draw()

    draw()

def z_house_pic(asleep):
    im = Image.new("RGBA", (180, 140), (0, 0, 0, 0))
    d = ImageDraw.Draw(im)
    d.polygon([(5, 55), (90, 5), (175, 55)], fill=(190, 70, 60, 255), outline=(80, 30, 30, 255))
    d.rectangle((20, 55, 160, 138), fill=(240, 210, 160, 255), outline=(110, 80, 50, 255), width=3)
    if "bed" in X["own"]:
        d.rounded_rectangle((55, 112, 125, 134), 8, fill=(90, 130, 220, 255))
    for i, g in enumerate(X["decor"]):
        icon = fun_icon(g, 28).convert("RGBA")
        im.alpha_composite(icon, (27 + (i % 3) * 50, 58 + (i // 3) * 28))
    if asleep:
        _draw_z(d, 150, 20, 14)
    return Entry(im)

def z_toggle_house(app):
    if Z["house"]:
        Z["house"].win.destroy()
        p = app.fun.pick_pet()
        Z["house"], Z["home"] = None, False
        for q in app.pets:
            q.gone, q.goal = False, None
    else:
        Z["house"] = Holder(app)

def z_race(app):
    if Z["race"]:
        return
    w = tk.Toplevel(app.root)
    w.title("Pet racing")
    w.attributes("-topmost", True)
    pets = [p for p in app.pets if p.cfg["visible"] and p.last_entry is not None][:4]
    racers = [{"name": p.cfg["name"], "e": p.last_entry, "pet": p} for p in pets]
    while len(racers) < 3:
        racers.append({"name": "Gloop %d" % len(racers), "pet": None,
                       "e": y_pic(70, 50, lambda d: d.pieslice((0, 5, 70, 85), 180, 360, fill=(90, 210, 90, 255)))})
    ttk.Label(w, text="Coins: %d. Winner pays %dx your bet." % (X["coins"], len(racers)), padding=6).pack()
    bet = tk.IntVar(value=10)
    for amount in (0, 10, 50):
        ttk.Radiobutton(w, text="Bet %d" % amount, variable=bet, value=amount).pack()

    def go(i):
        stake = bet.get()
        if stake > X["coins"]:
            return
        X["coins"] -= stake
        x_save()
        w.destroy()
        for n, r in enumerate(racers):
            r.update(x=app.ox + 20.0, y=app.oy + app.sh - 160 - n * 90, w=Holder(app))
        Z["race"] = {"r": racers, "pick": i, "stake": stake}

    for i, r in enumerate(racers):
        ttk.Button(w, text="Back " + r["name"], command=lambda i=i: go(i)).pack(fill="x", padx=8)

def z_tick(app):
    now, p = time.time(), app.fun.pick_pet()
    race = Z["race"]
    if race:
        won = None
        for r in race["r"]:
            if r["pet"]:
                r["pet"].gone = True
            r["x"] += random.uniform(2, 12)
            safe_draw(r["w"], r["e"], int(r["x"]), int(r["y"]), 255)
            if r["x"] >= app.ox + app.sw - 180 and (won is None or r["x"] > won["x"]):
                won = r
        if won:
            prize = race["stake"] * len(race["r"]) if won is race["r"][race["pick"]] else 0
            X["coins"] += prize
            x_save()
            for r in race["r"]:
                r["w"].win.destroy()
                if r["pet"]:
                    r["pet"].gone = False
            Z["race"] = None
            if p:
                p.now = time.perf_counter()
                p.say("%s wins! %s" % (won["name"], "+%d coins!" % prize if prize else "No payout."), 5, force=True)
        return
    h = Z["house"]
    if not p or app.hidden:
        return
    if h:
        hx, hy = app.ox + app.sw - 210, app.oy + app.sh - 180
        idle = time.perf_counter() - app.last_move > 120
        near = math.hypot(p.x - (hx + 90), p.y - (hy + 100)) < 70
        p.goal = (hx + 90, hy + 100) if idle else None
        Z["home"] = idle and (near or Z["home"])
        p.gone = Z["home"]
        safe_draw(h, z_house_pic(Z["home"]), hx, hy, 255)
    if "hearts" in X["own"] and now > Z["fx"]:
        Z["fx"] = now + 12
        p.now = time.perf_counter()
        p.show_fx("heart")

_z_build = build_entry
def build_entry(frame, angle, shadow, zzz, fx=None, hat=None, mirror=False, acc=None):
    p = VOICE[0]
    if p and X["wear"] and time.time() >= getattr(p, "silly_until", 0):
        p.silly, p.silly_until = X["wear"], time.time() + 1
    e = _z_build(frame, angle, shadow, zzz, fx, hat, mirror, acc)
    if not (p and "balloon" in X["own"]) or getattr(p, "gone", False):
        return e
    w, h = e.img.size
    im = Image.new("RGBA", (w, h * 2), (0, 0, 0, 0))
    im.alpha_composite(e.img, (0, h // 2))
    d = ImageDraw.Draw(im)
    x, y = w / 2 + frame.width / 2, h - frame.height / 2
    d.line((x - 8, y + 20, x, y - 20), fill=(90, 90, 90, 255), width=2)
    d.ellipse((x - 12, y - 52, x + 12, y - 20), fill=(230, 60, 90, 255))
    return Entry(im)

_z_ui = App.build_ui
def _z_ui_new(self):
    _z_ui(self)
    bar = self.root.nametowidget(self.root["menu"])
    bar.add_command(label="Shop", command=lambda: z_shop(self))
    bar.add_command(label="House on/off", command=lambda: z_toggle_house(self))
    bar.add_command(label="Race", command=lambda: z_race(self))
App.build_ui = _z_ui_new

_z_tick_app = App.tick
def _z_tick_new(self):
    try:
        z_tick(self)
    except Exception:
        log("extras 3 error: " + traceback.format_exc())
    _z_tick_app(self)
App.tick = _z_tick_new


# ================= EXTRAS 4: pocket, break buddy, downloads, dreams, favourites, weather, digging =================
W = {"clips": [], "poll": 0.0, "dl": None, "sizes": {}, "dl_poll": 0.0, "run": 0.0, "keys": 0, "key_t": 0.0,
     "start": 0.0, "lie": None, "dreams": [], "dream_t": 0.0, "dig": None, "weather": ""}
X.setdefault("snacks", {})
W_DL = os.path.join(HOME, "Downloads")

def w_memory(text):
    W["dreams"] = (W["dreams"] + [text])[-8:]

def w_say(p, text, secs=4):
    p.now = time.perf_counter()
    p.say(text, secs, force=True)

def w_pocket(app):
    w = tk.Toplevel(app.root)
    w.title("Clipboard pocket")
    w.attributes("-topmost", True)
    if not W["clips"]:
        ttk.Label(w, text="Nothing in my pocket yet.", padding=10).pack()
    for text in W["clips"]:
        def use(t=text):
            app.root.clipboard_clear()
            app.root.clipboard_append(t)
            w.destroy()
        ttk.Button(w, text=" ".join(text.split())[:50], command=use).pack(fill="x", padx=6, pady=2)

def w_snack(app, food):
    p = app.fun.pick_pet()
    if not p:
        return
    p.now = time.perf_counter()
    last, streak = W.get("last"), W.get("streak", 0)
    W["last"], W["streak"] = food, streak + 1 if food == last else 1
    X["snacks"][food] = X["snacks"].get(food, 0) + 1
    fav = max(X["snacks"], key=X["snacks"].get)
    p.on_fed()
    if W["streak"] >= 4:
        w_say(p, "%s AGAIN? I'm sick of it." % food)
    elif food == fav:
        p.joy = min(100.0, p.joy + 15)
        w_say(p, "%s!! My favourite!" % food)
    else:
        w_say(p, "It's ok. I prefer %s." % fav)
    w_memory("eating " + food.lower())
    x_save()

def w_dig(app):
    p = app.fun.pick_pet()
    if p and not W["dig"]:
        W["dig"] = {"t": time.time(), "x": random.randint(app.ox + 100, app.ox + app.sw - 100),
                    "y": random.randint(app.oy + app.sh // 2, app.oy + app.sh - 100), "w": None}
        w_say(p, "*sniff sniff* Something's buried! Click where!")

def w_end(key):
    a, W[key] = W[key], None
    if a and a.get("w"):
        a["w"].win.destroy()

def w_tick(app):
    now, p = time.time(), app.fun.pick_pet()
    if now > W["poll"]:
        W["poll"] = now + 1
        try:
            text = app.root.clipboard_get()
        except tk.TclError:
            text = ""
        if text.strip() and len(text) < 5000:         # kept in memory only, never saved to disk
            W["clips"] = ([text] + [c for c in W["clips"] if c != text])[:6]
    if not p or app.hidden:
        return
    if now > W["dl_poll"]:
        W["dl_poll"] = now + 4
        try:
            files = {e.name: e.stat().st_size for e in os.scandir(W_DL)
                     if e.is_file() and not e.name.lower().endswith((".crdownload", ".part", ".tmp", ".partial"))}
        except OSError:
            files = {}
        if W["dl"] is None:
            W["dl"] = set(files)
        for name, size in files.items():
            if name not in W["dl"] and size > 0 and W["sizes"].get(name) == size:
                W["dl"].add(name)
                W["run"] = now + 6
                w_say(p, "Delivery! %s is done." % name[:30], 6)
                w_memory("delivering a box")
        W["sizes"] = files
    if now < W["run"]:
        p.goal, p.box_until = app.pointer(), W["run"]
    elif W["run"]:
        W["run"], p.goal = 0.0, None

    keys = app.pc.total_keys
    if keys != W["keys"]:
        if now - W["key_t"] > 300:                     # 5 quiet minutes count as a break
            W["start"] = now
        W["keys"], W["key_t"] = keys, now
        if now - W["start"] > 3600 and not W["lie"] and p.last_entry is not None:
            im = p.last_entry.img
            im = im.crop(im.getbbox()).resize((int(app.sw * 0.7), 220))
            W["lie"] = {"w": Holder(app), "e": Entry(im)}
            w_say(p, "Break time. I'm not moving.", 8)
    if W["lie"]:
        safe_draw(W["lie"]["w"], W["lie"]["e"], int(app.ox + app.sw * 0.15), int(app.oy + app.sh / 2 - 110), 245)
        if now - W["key_t"] > 60:
            w_end("lie")
            W["start"] = now
            w_say(p, "Good human.")

    if p.asleep and W["dreams"] and now > W["dream_t"]:
        W["dream_t"] = now + 15
        w_say(p, "(dreaming about %s...)" % random.choice(W["dreams"]))

    g = W["dig"]
    if g:
        px, py = app.pointer()
        p.goal = (g["x"] + 50, g["y"] - 20)
        if not g["w"] and math.hypot(p.x - g["x"], p.y - g["y"]) < 100:
            g["w"] = Holder(app)
            safe_draw(g["w"], y_pic(70, 30, lambda d: d.pieslice((0, 0, 70, 60), 180, 360, fill=(130, 90, 50, 255))),
                      g["x"] - 35, g["y"] - 15, 255)
        if app.env.click and now - g["t"] > 1:
            if math.hypot(px - g["x"], py - g["y"]) < 60:
                rare = random.random() < 0.1
                coins = 250 if rare else random.randint(10, 60)
                X["coins"] += coins
                x_save()
                w_say(p, "%s +%d coins!" % ("A RUBY!!" if rare else "Treasure!", coins))
                p.show_fx("confetti" if rare else "sparkle", 3)
                w_memory("digging up treasure")
                w_end("dig")
                p.goal = None
            else:
                w_say(p, "Not there! Try again.", 2)
        elif now - g["t"] > 60:
            w_end("dig")
            p.goal = None

_w_ztick = z_tick
def z_tick(app):
    _w_ztick(app)
    w_tick(app)

_w_petted = Pet.on_petted
def _w_petted_new(self):
    _w_petted(self)
    if time.time() > W.get("care_t", 0):              # counts at most once a minute
        W["care_t"] = time.time() + 60
        X["care"] = x_care() + 1
    w_memory("being petted")
Pet.on_petted = _w_petted_new

_w_bump = Pet.bump
def _w_bump_new(self, key, n=1):
    _w_bump(self, key, n)
    if key == "throws":
        w_memory("flying")
Pet.bump = _w_bump_new

_w_toy = App.drop_toy
def _w_toy_new(self, kind):
    _w_toy(self, kind)
    used = X.setdefault("toys", {})
    used[kind] = used.get(kind, 0) + 1
    fav = max(used, key=used.get)
    p = self.fun.pick_pet()
    if p:
        w_say(p, "YES, the %s!" % kind if kind == fav else "Hmm. I like the %s better." % fav)
    w_memory("chasing the " + kind)
App.drop_toy = _w_toy_new

_w_build = build_entry
def build_entry(frame, angle, shadow, zzz, fx=None, hat=None, mirror=False, acc=None):
    e = _w_build(frame, angle, shadow, zzz, fx, hat, mirror, acc)
    p = VOICE[0]
    box = p and time.time() < getattr(p, "box_until", 0)
    if not p or getattr(p, "gone", False) or not (box or W["weather"]):
        return e
    im = e.img.copy()
    d = ImageDraw.Draw(im)
    x, y = im.width / 2, im.height / 2
    s, top = frame.width / 4, y - frame.height / 2
    if W["weather"] == "Rainy":
        d.pieslice((x - 2 * s, top - s, x + 2 * s, top + s), 180, 360, fill=(70, 120, 220, 255))
        d.line((x, top, x, y), fill=(60, 60, 60, 255), width=3)
    elif W["weather"] == "Sunny":
        for k in (-1, 1):
            d.ellipse((x + k * s * 0.7 - s / 2, y - s, x + k * s * 0.7 + s / 2, y - s / 3), fill=(20, 20, 20, 255))
        d.line((x - s / 2, y - s * 0.7, x + s / 2, y - s * 0.7), fill=(20, 20, 20, 255), width=3)
    elif W["weather"] == "Cold":
        d.rounded_rectangle((x - 1.5 * s, y + s / 2, x + 1.5 * s, y + s), 5, fill=(210, 40, 50, 255))
        d.rectangle((x + s / 2, y + s, x + s, y + 2 * s), fill=(210, 40, 50, 255))
    if box:
        d.rectangle((x - s, y + s / 2, x + s, y + 2 * s), fill=(190, 140, 80, 255), outline=(90, 60, 30, 255))
    return Entry(im)

_w_ui = App.build_ui
def _w_ui_new(self):
    _w_ui(self)
    bar = self.root.nametowidget(self.root["menu"])
    more, snack, sky = (tk.Menu(bar, tearoff=0) for _ in range(3))
    more.add_command(label="Clipboard pocket", command=lambda: w_pocket(self))
    more.add_command(label="Dig for treasure", command=lambda: w_dig(self))
    for food in ("Apple", "Cheese", "Cake"):
        snack.add_command(label=food, command=lambda f=food: w_snack(self, f))
    for name in ("Sunny", "Rainy", "Cold", "None"):
        sky.add_command(label=name, command=lambda n=name: W.update(weather="" if n == "None" else n))
    more.add_cascade(label="Snacks", menu=snack)
    more.add_cascade(label="Weather", menu=sky)
    bar.add_cascade(label="More", menu=more)
App.build_ui = _w_ui_new


# ================= EXTRAS 5: reset everything (pets are kept) =================
# Pet settings that make a pet *that pet*. Everything else goes back to DEFAULTS.
R_KEEP = ("name", "sprites", "voice", "say_sound", "pack_src", "faces_right")

def r_write(path, data):
    with open(path + ".tmp", "w", encoding="utf-8") as f:
        json.dump(data, f, indent=2)
    os.replace(path + ".tmp", path)            # never leaves a half-written save

def reset_everything(app):
    if not messagebox.askyesno(
            "Reset everything?",
            "This resets all settings, coins, shop items, streaks, goals, stats, achievements, "
            "friendships, diary, fish and gift collections, reminders, notes and timers.\n\n"
            "You KEEP your pets and any images you added yourself.\n\n"
            "The app will restart. Continue?", icon="warning", default="no"):
        return
    try:
        # 1. back up the current save, just in case
        app.save_config()
        x_save()
        folder = os.path.join(APP_DIR, "backups", time.strftime("%Y%m%d-%H%M%S"))
        os.makedirs(folder, exist_ok=True)
        for path in (CONFIG_PATH, X_PATH):
            if os.path.exists(path):
                shutil.copy2(path, folder)

        # 2. build a fresh save that only contains what we keep
        pets = []
        for i, pet in enumerate(app.pets):
            cfg = copy.deepcopy(DEFAULTS)
            for k in R_KEEP:
                cfg[k] = copy.deepcopy(pet.cfg[k])
            cfg["off_x"] = min(400, cfg["off_x"] + 40 * i)     # so pets don't stack on each other
            pets.append(cfg)
        r_write(CONFIG_PATH, {
            "version": 2,
            "app": {"author": app.settings["author"], "shared": app.settings["shared"]},
            "pets": pets,
            "hats": default_hats() + [h for h in app.hats if h["kind"] == "file"],
            "wardrobe_v": WARDROBE_VERSION,
            "fun": {"custom": app.fun.data["custom"]},
        })
        r_write(X_PATH, {})
    except Exception as e:
        log("reset failed: " + traceback.format_exc())
        messagebox.showerror("Reset failed", str(e))
        return

    try:
        autostart_set(False)                   # "start with Windows" is off by default
    except Exception:
        log("reset autostart failed: " + traceback.format_exc())

    # 3. restart WITHOUT calling quit(), because quit() would save the old data again
    stop_sound()
    if app.tray:
        app.tray.stop()
    app.root.destroy()
    args = [sys.executable] if getattr(sys, "frozen", False) else [sys.executable, os.path.abspath(__file__)]
    subprocess.Popen(args)

_r_ui = App.build_ui
def _r_ui_new(self):
    _r_ui(self)
    ttk.Button(self.hide_btn.master, text="Reset everything\u2026",
               command=lambda: reset_everything(self)).pack(fill="x", pady=(10, 2))
App.build_ui = _r_ui_new


if __name__ == "__main__":
    App(minimized="--minimized" in sys.argv).run()
