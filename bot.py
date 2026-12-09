import asyncio
import collections
import copy
import gzip
import io
import json
import logging
import math
import os
import random
import re
import sys
import threading
import time
import urllib.request
from functools import lru_cache
from pathlib import Path
from typing import Any, Dict, List, Optional, Set, Tuple

from PIL import Image, ImageDraw
from fontTools.pens.recordingPen import DecomposingRecordingPen
from fontTools.ttLib import TTFont

from aiogram import BaseMiddleware, Bot, Dispatcher, F, Router
from aiogram.enums import ParseMode
from aiogram.exceptions import TelegramBadRequest, TelegramRetryAfter
from aiogram.filters import Command, CommandStart
from aiogram.fsm.context import FSMContext
from aiogram.fsm.state import State, StatesGroup
from aiogram.fsm.storage.memory import MemoryStorage
from aiogram.types import (
    BufferedInputFile,
    CallbackQuery,
    InlineKeyboardButton,
    InlineKeyboardMarkup,
    InputSticker,
    LinkPreviewOptions,
    Message,
)
from aiogram.utils.keyboard import InlineKeyboardBuilder

# =====================================================================
# НАСТРОЙКИ — ТОЛЬКО ЧЕРЕЗ ПЕРЕМЕННЫЕ ОКРУЖЕНИЯ (в коде секретов нет)
#
#   BOT_TOKEN         (обязательно) токен от @BotFather
#   DATA_DIR          (желательно)  папка для данных бота: шаблоны, шрифты, JSON-базы, сессия MTProto.
#                                   На хостинге укажи путь на постоянном разделе (например /data).
#                                   Если не задана — данные лежат рядом с bot.py.
#   ADMIN_ID          (желательно)  Telegram ID ГЛАВНОГО админа. Бот отвечает только админам и никому
#                                   больше. Если не задан — главным админом считается ID из DEFAULT_OWNER_ID ниже.
#   ADMIN_IDS         (по желанию)  Доп. админы через запятую (постоянные, переживают пересборку).
#                                   Выдавать админку на лету можно командой /addadmin (хранится в DATA_DIR).
#   LOG_LEVEL         (по желанию)  INFO по умолчанию; DEBUG для отладки.
# =====================================================================
logging.basicConfig(
    level=getattr(logging, os.getenv("LOG_LEVEL", "INFO").upper(), logging.INFO),
    format="%(asctime)s [%(levelname)s] %(message)s",
)

BOT_TOKEN = os.getenv("BOT_TOKEN", "").strip()


def _parse_id_list(raw: str) -> Set[int]:
    ids: Set[int] = set()
    for part in re.split(r"[,\s;]+", raw or ""):
        part = part.strip()
        if part.isdigit():
            ids.add(int(part))
    return ids


# Главный админ по умолчанию (если переменная окружения ADMIN_ID не задана).
# Менять не нужно: свой ID задавай переменной ADMIN_ID на хостинге.
DEFAULT_OWNER_ID = 5454721629


def _owner_from_env() -> int:
    raw = os.getenv("ADMIN_ID", "").strip()
    if raw.isdigit():
        return int(raw)
    if raw:
        logging.warning("ADMIN_ID=%r не похож на Telegram ID (нужны только цифры) — использую значение по умолчанию.", raw)
    return DEFAULT_OWNER_ID


OWNER_ID: int = _owner_from_env()                         # главный админ: неснимаемый, единственный, кто выдаёт админку
ENV_ADMIN_IDS: Set[int] = _parse_id_list(os.getenv("ADMIN_IDS", ""))

# Лимиты Telegram на размер набора и на вес одного .tgs
PACK_LIMITS: Dict[str, int] = {"regular": 120, "custom_emoji": 200}
TGS_MAX_BYTES = 64 * 1024

BASE_DIR = Path(__file__).resolve().parent
DATA_DIR = Path(os.getenv("DATA_DIR", "").strip() or str(BASE_DIR)).expanduser()
BUNDLED_FONTS_DIR = BASE_DIR / "fonts"  # шрифты, лежащие в репозитории рядом с bot.py (необязательно)
FONTS_DIR = DATA_DIR / "fonts"
USER_FONTS_DIR = DATA_DIR / "user_fonts"
TEMPLATES_DIR = DATA_DIR / "templates"
SIGNATURE_CACHE_FILE = DATA_DIR / "pack_signatures.json"
USER_PACKS_DB_FILE = DATA_DIR / "user_packs_db.json"
MTPROTO_CONFIG_FILE = DATA_DIR / "mtproto_config.json"
MTPROTO_SESSION_FILE = str(DATA_DIR / "clean_link_userbot")
ADMINS_FILE = DATA_DIR / "admins.json"

try:
    for _d in (DATA_DIR, FONTS_DIR, USER_FONTS_DIR, TEMPLATES_DIR):
        _d.mkdir(parents=True, exist_ok=True)
except OSError as _e:
    logging.error("Не удалось создать рабочую папку %s: %s. Проверь переменную DATA_DIR и права на запись.", DATA_DIR, _e)
    sys.exit(1)

# Один замок на все JSON-файлы: чтение-изменение-запись не должны пересекаться между потоками.
_DB_LOCK = threading.RLock()


def _atomic_write_text(path: Path, text: str) -> None:
    """Запись через временный файл + os.replace: при остановке контейнера файл не останется «обрезанным»."""
    tmp = path.with_name(path.name + ".tmp")
    with open(tmp, "w", encoding="utf-8") as f:
        f.write(text)
        f.flush()
        try:
            os.fsync(f.fileno())
        except OSError:
            pass
    os.replace(tmp, path)


def _read_json_file(path: Path, default: Any) -> Any:
    """Читает JSON. Если файл повреждён — откладывает его в *.corrupt-<время>, чтобы следующее сохранение его не затёрло."""
    if not path.exists():
        return default
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except json.JSONDecodeError as e:
        backup = path.with_name(f"{path.name}.corrupt-{int(time.time())}")
        try:
            os.replace(path, backup)
            logging.error("Файл %s повреждён (%s). Сохранил копию: %s", path.name, e, backup.name)
        except OSError:
            logging.error("Файл %s повреждён: %s", path.name, e)
        return default
    except OSError as e:
        logging.error("Не удалось прочитать %s: %s", path, e)
        return default


# ---------------------------------------------------------------------
# АДМИНЫ: главный (OWNER_ID) + из ADMIN_IDS + выданные командой /addadmin (admins.json)
# ---------------------------------------------------------------------
def _load_runtime_admins() -> Set[int]:
    with _DB_LOCK:
        data = _read_json_file(ADMINS_FILE, {})
    raw = data.get("admins", []) if isinstance(data, dict) else []
    return {int(x) for x in raw if isinstance(x, int) or (isinstance(x, str) and x.isdigit())}


RUNTIME_ADMIN_IDS: Set[int] = _load_runtime_admins()


def _save_runtime_admins() -> None:
    try:
        with _DB_LOCK:
            _atomic_write_text(ADMINS_FILE, json.dumps({"admins": sorted(RUNTIME_ADMIN_IDS)}, indent=2))
    except Exception as e:
        logging.error("Не удалось сохранить список админов: %s", e)


def is_owner(user_id: Optional[int]) -> bool:
    return user_id is not None and user_id == OWNER_ID


def is_admin(user_id: Optional[int]) -> bool:
    return user_id is not None and (user_id == OWNER_ID or user_id in ENV_ADMIN_IDS or user_id in RUNTIME_ADMIN_IDS)


def add_runtime_admin(user_id: int) -> bool:
    """True — добавлен; False — уже был админом."""
    with _DB_LOCK:
        if is_admin(user_id):
            return False
        RUNTIME_ADMIN_IDS.add(user_id)
        _save_runtime_admins()
        return True


def remove_runtime_admin(user_id: int) -> bool:
    with _DB_LOCK:
        if user_id not in RUNTIME_ADMIN_IDS:
            return False
        RUNTIME_ADMIN_IDS.discard(user_id)
        _save_runtime_admins()
        return True


# =====================================================================
# БАЗА ДАННЫХ ПАКОВ И НАСТРОЕК
# =====================================================================
def load_user_packs_db() -> Dict[str, Any]:
    with _DB_LOCK:
        data = _read_json_file(USER_PACKS_DB_FILE, {})
    return data if isinstance(data, dict) else {}


def save_user_packs_db(db: Dict[str, Any]):
    try:
        with _DB_LOCK:
            _atomic_write_text(USER_PACKS_DB_FILE, json.dumps(db, ensure_ascii=False, indent=2))
    except Exception as e:
        logging.error("Не удалось сохранить %s: %s", USER_PACKS_DB_FILE.name, e)


def register_user_pack(owner_id: int, sticker_type: str, pack_name: str, user_text: str = "", font_path: str = ""):
    with _DB_LOCK:
        db = load_user_packs_db()
        key = f"{owner_id}:{sticker_type}"
        packs = db.get(key, [])
        if pack_name not in packs:
            packs.insert(0, pack_name)
        db[key] = packs[:20]
        meta = db.get("_pack_meta", {})
        meta[pack_name] = {
            "owner_id": owner_id,
            "sticker_type": sticker_type,
            "user_text": user_text,
            "font_path": font_path,
        }
        db["_pack_meta"] = meta
        save_user_packs_db(db)


def get_saved_user_packs(owner_id: int, sticker_type: str) -> List[str]:
    db = load_user_packs_db()
    return db.get(f"{owner_id}:{sticker_type}", [])


def get_pack_meta(pack_name: str) -> Dict[str, Any]:
    db = load_user_packs_db()
    return db.get("_pack_meta", {}).get(pack_name, {})


# =====================================================================
# ШРИФТЫ (6 ПРЕСЕТОВ + АВТОЗАГРУЗКА)
# =====================================================================
PRESET_FONTS = [
    ("Caveat-Bold", "https://github.com/google/fonts/raw/main/ofl/caveat/static/Caveat-Bold.ttf"),
    ("EBGaramond-Bold", "https://github.com/google/fonts/raw/main/ofl/ebgaramond/static/EBGaramond-Bold.ttf"),
    ("JetBrainsMono-Bold", "https://github.com/google/fonts/raw/main/ofl/jetbrainsmono/static/JetBrainsMono-Bold.ttf"),
    ("Montserrat-Bold", "https://github.com/google/fonts/raw/main/ofl/montserrat/static/Montserrat-Bold.ttf"),
    ("NotoSans-Bold", "https://github.com/google/fonts/raw/main/ofl/notosans/NotoSans%5Bwdth%2Cwght%5D.ttf"),
    ("Oswald-Bold", "https://github.com/google/fonts/raw/main/ofl/oswald/static/Oswald-Bold.ttf"),
]

SYSTEM_FALLBACK_FONTS = [
    "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf",
    "/usr/share/fonts/truetype/liberation/LiberationSans-Bold.ttf",
    "/usr/share/fonts/truetype/freefont/FreeSansBold.ttf",
    "/usr/share/fonts/truetype/noto/NotoSans-Bold.ttf",
    "/system/fonts/Roboto-Bold.ttf",
    "/system/fonts/NotoSerif-Bold.ttf",
    "/system/fonts/DroidSansMono.ttf",
    "/system/fonts/Roboto-Regular.ttf",
    "C:/Windows/Fonts/arialbd.ttf",
]

_FONT_MAGIC = (b"\x00\x01\x00\x00", b"OTTO", b"true", b"ttcf")


def _looks_like_font(data: bytes) -> bool:
    return len(data) > 1000 and data[:4] in _FONT_MAGIC


def ensure_default_fonts():
    """
    Готовит 6 пресет-шрифтов в FONTS_DIR. Блокирующая функция — вызывать через asyncio.to_thread.
    Порядок: уже лежат в папке -> шрифты из репозитория (fonts/ рядом с bot.py) -> скачивание -> системный запасной.
    В slim-контейнере системных шрифтов нет, поэтому надёжнее положить .ttf в папку fonts/ репозитория.
    """
    try:
        if BUNDLED_FONTS_DIR.is_dir() and BUNDLED_FONTS_DIR.resolve() != FONTS_DIR.resolve():
            for src in BUNDLED_FONTS_DIR.iterdir():
                if src.suffix.lower() in (".ttf", ".otf"):
                    dst = FONTS_DIR / src.name
                    if not dst.exists():
                        dst.write_bytes(src.read_bytes())
    except OSError as e:
        logging.warning("Не удалось скопировать шрифты из репозитория: %s", e)

    fallback = next((p for p in SYSTEM_FALLBACK_FONTS if os.path.exists(p)), None)
    for name, url in PRESET_FONTS:
        target = FONTS_DIR / f"{name}.ttf"
        if target.exists() and target.stat().st_size > 1000:
            continue
        try:
            req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
            with urllib.request.urlopen(req, timeout=15) as resp:
                data = resp.read()
            if _looks_like_font(data):
                tmp = target.with_name(target.name + ".part")
                tmp.write_bytes(data)
                os.replace(tmp, target)
                continue
            logging.warning("Шрифт %s: скачан не шрифт (%d байт)", name, len(data))
        except Exception as e:
            logging.warning("Шрифт %s не скачался: %s", name, e)
        if fallback and not target.exists():
            try:
                target.write_bytes(Path(fallback).read_bytes())
                logging.warning("Шрифт %s заменён системным %s", name, fallback)
            except OSError:
                pass
        if not target.exists():
            logging.error("Нет шрифта %s. Положи .ttf в папку fonts/ рядом с bot.py.", name)


def get_font_path(font_key: str) -> str:
    if font_key and Path(font_key).is_file():
        return str(Path(font_key))
    for base in (FONTS_DIR, BUNDLED_FONTS_DIR):
        candidate = base / f"{font_key}.ttf"
        if candidate.is_file():
            return str(candidate)
    for base in (FONTS_DIR, BUNDLED_FONTS_DIR):
        if base.is_dir():
            any_font = next((p for p in sorted(base.iterdir()) if p.suffix.lower() in (".ttf", ".otf")), None)
            if any_font:
                return str(any_font)
    for fb in SYSTEM_FALLBACK_FONTS:
        if os.path.exists(fb):
            return fb
    raise FileNotFoundError("Шрифт не найден. Положи .ttf в папку fonts/ рядом с bot.py.")


# =====================================================================
# СТИЛИЗАЦИЯ ЗАГОЛОВКА ПАКА И ОЧИСТКА ССЫЛОК
# =====================================================================
def stylize_pack_title(text: str, style: str) -> str:
    if style == "gothic":
        res = []
        for ch in text:
            if "A" <= ch <= "Z":
                res.append(chr(0x1D56C + (ord(ch) - ord("A"))))
            elif "a" <= ch <= "z":
                res.append(chr(0x1D586 + (ord(ch) - ord("a"))))
            else:
                res.append(ch)
        return "".join(res)
    elif style == "bold":
        res = []
        for ch in text:
            if "A" <= ch <= "Z":
                res.append(chr(0x1D400 + (ord(ch) - ord("A"))))
            elif "a" <= ch <= "z":
                res.append(chr(0x1D41A + (ord(ch) - ord("a"))))
            elif "0" <= ch <= "9":
                res.append(chr(0x1D7CE + (ord(ch) - ord("0"))))
            else:
                res.append(ch)
        return "".join(res)
    elif style == "mono":
        res = []
        for ch in text:
            if "A" <= ch <= "Z":
                res.append(chr(0x1D670 + (ord(ch) - ord("A"))))
            elif "a" <= ch <= "z":
                res.append(chr(0x1D68A + (ord(ch) - ord("a"))))
            elif "0" <= ch <= "9":
                res.append(chr(0x1D7F6 + (ord(ch) - ord("0"))))
            else:
                res.append(ch)
        return "".join(res)
    return text


def clean_any_bot_mentions(title: str) -> str:
    cleaned = re.sub(r"https?://t\.me/\S+", "", str(title), flags=re.IGNORECASE)
    cleaned = re.sub(r"t\.me/\S+", "", cleaned, flags=re.IGNORECASE)
    cleaned = re.sub(r"@\w+", "", cleaned)
    cleaned = re.sub(r"\bby\s+\w+bot\b", "", cleaned, flags=re.IGNORECASE)
    cleaned = cleaned.strip(" -|:•·—_")
    return cleaned or "Custom Pack"


def sanitize_custom_link_slug(raw_slug: str) -> str:
    s = str(raw_slug).strip()
    m = re.search(r"t\.me/(?:addstickers|addemoji)/([A-Za-z0-9_]+)", s, flags=re.IGNORECASE)
    if m:
        s = m.group(1)
    s = re.sub(r"_by_[A-Za-z0-9_]+$", "", s, flags=re.IGNORECASE)
    ru_map = {
        "а": "a", "б": "b", "в": "v", "г": "g", "д": "d", "е": "e", "ё": "e",
        "ж": "zh", "з": "z", "и": "i", "й": "y", "к": "k", "л": "l", "м": "m",
        "н": "n", "о": "o", "п": "p", "р": "r", "с": "s", "т": "t", "у": "u",
        "ф": "f", "х": "kh", "ц": "ts", "ч": "ch", "ш": "sh", "щ": "shch",
        "ы": "y", "э": "e", "ю": "yu", "я": "ya",
    }
    out = []
    for ch in s.lower():
        if ch in ru_map:
            out.append(ru_map[ch])
        elif "a" <= ch <= "z" or "0" <= ch <= "9" or ch == "_":
            out.append(ch)
        elif ch in (" ", "-", "."):
            out.append("_")
    slug = re.sub(r"_+", "_", "".join(out)).strip("_")
    if not slug or not ("a" <= slug[0] <= "z"):
        slug = "pack_" + slug
    return slug[:45]


# =====================================================================
# КЭШИРУЕМЫЙ КОНВЕРТЕР ТЕКСТА (.TTF/.OTF) -> КРИВЫЕ БЕЗЬЕ LOTTIE
# =====================================================================
def _quad_to_cubic(p0: Tuple[float, float], q: Tuple[float, float], p2: Tuple[float, float]):
    c1 = (p0[0] + (2.0 / 3.0) * (q[0] - p0[0]), p0[1] + (2.0 / 3.0) * (q[1] - p0[1]))
    c2 = (p2[0] + (2.0 / 3.0) * (q[0] - p2[0]), p2[1] + (2.0 / 3.0) * (q[1] - p2[1]))
    return c1, c2


def _contour_signed_area(pts: List[List[float]]) -> float:
    area = 0.0
    n = len(pts)
    for i in range(n):
        x1, y1 = pts[i][0], pts[i][1]
        x2, y2 = pts[(i + 1) % n][0], pts[(i + 1) % n][1]
        area += (x1 * y2 - x2 * y1)
    return area * 0.5


def _reverse_lottie_contour(pts: List[List[float]]) -> List[List[float]]:
    return [[vx, vy, ox, oy, ix, iy] for vx, vy, ix, iy, ox, oy in reversed(pts)]


def _bbox_of_contour(pts: List[List[float]]) -> Tuple[float, float, float, float]:
    xs = [p[0] for p in pts]
    ys = [p[1] for p in pts]
    return min(xs), min(ys), max(xs), max(ys)


def _bbox_contains(outer: Tuple[float, float, float, float], inner: Tuple[float, float, float, float]) -> bool:
    return outer[0] <= inner[0] and outer[1] <= inner[1] and outer[2] >= inner[2] and outer[3] >= inner[3]


@lru_cache(maxsize=128)
def text_to_lottie_contours_cached(text: str, font_path: str) -> List[Tuple[List[List[float]], bool]]:
    tt = TTFont(font_path)
    cmap = tt.getBestCmap() or {}
    glyph_set = tt.getGlyphSet()
    hmtx = tt["hmtx"].metrics
    units_per_em = tt["head"].unitsPerEm

    result_contours: List[Tuple[List[List[float]], bool]] = []
    cursor_x = 0.0

    for ch in text:
        if ch == " ":
            space_w = hmtx.get("space", (units_per_em * 0.32, 0))[0]
            cursor_x += space_w
            continue

        glyph_name = cmap.get(ord(ch))
        if not glyph_name or glyph_name not in glyph_set:
            alt = ch.upper() if ch.islower() else ch.lower()
            glyph_name = cmap.get(ord(alt))

        if not glyph_name or glyph_name not in glyph_set:
            cursor_x += units_per_em * 0.45
            continue

        pen = DecomposingRecordingPen(glyph_set)
        glyph_set[glyph_name].draw(pen)
        adv_w = hmtx.get(glyph_name, (units_per_em * 0.6, 0))[0]

        glyph_contours: List[List[List[float]]] = []
        pts: List[List[float]] = []

        def finish_contour():
            nonlocal pts
            if len(pts) >= 2:
                if math.hypot(pts[-1][0] - pts[0][0], pts[-1][1] - pts[0][1]) < 1e-2:
                    pts[0][2] = pts[-1][2]
                    pts[0][3] = pts[-1][3]
                    pts.pop()
                if len(pts) >= 3:
                    glyph_contours.append(pts)
            pts = []

        for cmd, args in pen.value:
            if cmd == "moveTo":
                finish_contour()
                x, y = args[0][0] + cursor_x, -args[0][1]
                pts = [[x, y, 0.0, 0.0, 0.0, 0.0]]
            elif cmd == "lineTo":
                if not pts:
                    continue
                x, y = args[0][0] + cursor_x, -args[0][1]
                pts.append([x, y, 0.0, 0.0, 0.0, 0.0])
            elif cmd == "qCurveTo":
                if not args:
                    continue
                q_args = [(pt[0] + cursor_x, -pt[1]) if pt is not None else None for pt in args]
                if q_args[-1] is None:
                    off = [p for p in q_args[:-1] if p is not None]
                    if len(off) < 2:
                        continue
                    mid0 = ((off[-1][0] + off[0][0]) / 2.0, ((off[-1][1] + off[0][1]) / 2.0))
                    finish_contour()
                    pts = [[mid0[0], mid0[1], 0.0, 0.0, 0.0, 0.0]]
                    q_args = off + [mid0]
                if not pts:
                    continue
                if len(q_args) == 1:
                    x, y = q_args[0]
                    pts.append([x, y, 0.0, 0.0, 0.0, 0.0])
                else:
                    off_pts = q_args[:-1]
                    final_on = q_args[-1]
                    p0 = (pts[-1][0], pts[-1][1])
                    for idx, q in enumerate(off_pts):
                        if idx < len(off_pts) - 1:
                            qn = off_pts[idx + 1]
                            p_end = ((q[0] + qn[0]) / 2.0, (q[1] + qn[1]) / 2.0)
                        else:
                            p_end = final_on
                        c1, c2 = _quad_to_cubic(p0, q, p_end)
                        pts[-1][4] = c1[0] - p0[0]
                        pts[-1][5] = c1[1] - p0[1]
                        pts.append([p_end[0], p_end[1], c2[0] - p_end[0], c2[1] - p_end[1], 0.0, 0.0])
                        p0 = p_end
            elif cmd == "curveTo":
                if not pts or len(args) < 3:
                    continue
                p0 = (pts[-1][0], pts[-1][1])
                c1 = (args[0][0] + cursor_x, -args[0][1])
                c2 = (args[1][0] + cursor_x, -args[1][1])
                p_end = (args[2][0] + cursor_x, -args[2][1])
                pts[-1][4] = c1[0] - p0[0]
                pts[-1][5] = c1[1] - p0[1]
                pts.append([p_end[0], p_end[1], c2[0] - p_end[0], c2[1] - p_end[1], 0.0, 0.0])
            elif cmd in ("closePath", "endPath"):
                finish_contour()

        finish_contour()

        bboxes = [_bbox_of_contour(c) for c in glyph_contours]
        for i, c in enumerate(glyph_contours):
            nesting = 0
            for j, other_box in enumerate(bboxes):
                if i != j and _bbox_contains(other_box, bboxes[i]):
                    nesting += 1
            is_hole = (nesting % 2 == 1)
            area = _contour_signed_area(c)
            if not is_hole and area < 0:
                c = _reverse_lottie_contour(c)
            elif is_hole and area > 0:
                c = _reverse_lottie_contour(c)
            result_contours.append((c, is_hole))

        cursor_x += adv_w + (units_per_em * 0.025)

    tt.close()
    return result_contours


def build_lottie_glyph_shapes(
    text: str,
    font_path: str,
    cx: float,
    cy: float,
    box_w: float,
    box_h: float,
    angle_deg: float = 0.0,
) -> List[Dict]:
    contours = text_to_lottie_contours_cached(text, font_path)
    if not contours:
        contours = text_to_lottie_contours_cached("TEXT", font_path)

    all_x = [pt[0] for c, _ in contours for pt in c]
    all_y = [pt[1] for c, _ in contours for pt in c]
    min_x, max_x = min(all_x, default=0.0), max(all_x, default=100.0)
    min_y, max_y = min(all_y, default=0.0), max(all_y, default=40.0)

    act_w = max(max_x - min_x, 1.0)
    act_h = max(max_y - min_y, 1.0)
    scale = min(box_w / act_w, box_h / act_h)
    mid_x = (min_x + max_x) / 2.0
    mid_y = (min_y + max_y) / 2.0

    rad = math.radians(angle_deg)
    cos_a, sin_a = math.cos(rad), math.sin(rad)

    sh_items = []
    for c_idx, (c, is_hole) in enumerate(contours):
        v, i_tan, o_tan = [], [], []
        for vx, vy, ix, iy, ox, oy in c:
            sx = (vx - mid_x) * scale
            sy = (vy - mid_y) * scale
            rx = sx * cos_a - sy * sin_a + cx
            ry = sx * sin_a + sy * cos_a + cy

            six, siy = ix * scale, iy * scale
            rix = six * cos_a - siy * sin_a
            riy = six * sin_a + siy * cos_a

            sox, soy = ox * scale, oy * scale
            rox = sox * cos_a - soy * sin_a
            roy = sox * sin_a + soy * cos_a

            v.append([round(rx, 2), round(ry, 2)])
            i_tan.append([round(rix, 2), round(riy, 2)])
            o_tan.append([round(rox, 2), round(roy, 2)])

        sh_items.append(
            {
                "ind": c_idx,
                "ty": "sh",
                "nm": f"Glyph_{c_idx}",
                "d": 3 if is_hole else 1,
                "ks": {"a": 0, "k": {"i": i_tan, "o": o_tan, "v": v, "c": True}},
            }
        )
    return sh_items


def build_lottie_text_group(
    text: str,
    font_path: str,
    cx: float,
    cy: float,
    box_w: float,
    box_h: float,
    angle_deg: float = 0.0,
    color: List[float] = [1.0, 1.0, 1.0, 1.0],
    stroke_color: Optional[List[float]] = None,
    stroke_width: float = 0.0,
    keep_tr: Optional[Dict] = None,
    keep_fl: Optional[Dict] = None,
    keep_st: Optional[Dict] = None,
) -> Dict:
    items = build_lottie_glyph_shapes(text, font_path, cx, cy, box_w, box_h, angle_deg)

    if keep_st:
        items.append(copy.deepcopy(keep_st))
    elif stroke_color and stroke_width > 0:
        items.append(
            {
                "ty": "st",
                "nm": "Stroke",
                "c": {"a": 0, "k": stroke_color[:4]},
                "o": {"a": 0, "k": 100},
                "w": {"a": 0, "k": stroke_width},
                "lc": 2,
                "lj": 2,
            }
        )

    if keep_fl:
        fl_copy = copy.deepcopy(keep_fl)
        fl_copy["r"] = 2
        items.append(fl_copy)
    else:
        items.append(
            {
                "ty": "fl",
                "nm": "Fill",
                "c": {"a": 0, "k": color[:4]},
                "o": {"a": 0, "k": 100},
                "r": 2,
            }
        )

    if keep_tr:
        items.append(copy.deepcopy(keep_tr))
    else:
        items.append(
            {
                "ty": "tr",
                "p": {"a": 0, "k": [0, 0]},
                "a": {"a": 0, "k": [0, 0]},
                "s": {"a": 0, "k": [100, 100]},
                "r": {"a": 0, "k": 0},
                "o": {"a": 0, "k": 100},
                "sk": {"a": 0, "k": 0},
                "sa": {"a": 0, "k": 0},
            }
        )

    return {"ty": "gr", "nm": "USER_TEXT_GROUP", "it": items}




# =====================================================================
# ДЕТЕКТОР ЧУЖОГО НИКА v2
#   • «отпечаток» текста = набор контуров (число вершин + доли площадей): не зависит от
#     поворота/масштаба/сдвига и не зависит от названий слоёв и от шрифта;
#   • ник ищется как то, что ПОВТОРЯЕТСЯ во всех стикерах пака;
#   • заменяются ВСЕ копии текста (тень, обводка, второй круг, прекомпы);
#   • рисунок (руки, глаза, шапки) не трогается, fps/размер сохраняются;
#   • если текст не найден уверенно — стикер НЕ портится, а попадает в отчёт.
# =====================================================================
import contextvars

STRICT_TEXT_KEYWORDS = (
    "text", "txt", "nick", "nickname", "user_text", "label", "word",
    "caveat", "garamond", "jetbrains", "montserrat", "notosans", "oswald",
    "impact", "roboto", "arial", "font", "надпись", "текст", "ник",
)

# Слова из названий слоёв, которые ПОХОЖИ на рисунок. Только мягкий штраф и только по целому слову.
DRAWING_NAME_TOKENS = {
    "background", "bg", "фон", "body", "hand", "hands", "arm", "arms", "head", "hat", "crown",
    "rabbit", "bunny", "flag", "phone", "glass", "glasses", "eye", "eyes", "mouth", "knife",
    "duck", "circle", "chip", "lock", "timer", "watch", "shadow", "border", "frame", "arrow",
    "money", "card", "suit", "coat", "finger", "fingers", "smile", "face", "ear", "ears", "leg",
    "foot", "wing", "wings", "halo", "light",
}

# Служебные имена After Effects: ник из них не угадываем.
GENERIC_NAME_WORDS = {
    "shape", "group", "path", "fill", "stroke", "main", "comp", "precomp", "layer", "outlines",
    "null", "ellipse", "rectangle", "polystar", "transform", "contents", "vector", "solid",
    "text", "contour", "контуры", "слой", "группа",
}

MAX_TEXT_CONTOURS = 70

# ---------------------------------------------------------------------
# Свойства Lottie в «точке покоя» (с честной интерполяцией по кадру)
# ---------------------------------------------------------------------
_REST_FRAME: "contextvars.ContextVar[Optional[float]]" = contextvars.ContextVar("lottie_rest_frame", default=None)


def _rest_frame_for(lottie_obj: Dict) -> float:
    try:
        ip = float(lottie_obj.get("ip", 0) or 0)
        op = float(lottie_obj.get("op", 0) or 0)
    except Exception:
        return 0.0
    return ip + (op - ip) * 0.5 if op > ip else ip


def _interp(a: Any, b: Any, t: float) -> Any:
    if isinstance(a, (int, float)) and isinstance(b, (int, float)):
        return a + (b - a) * t
    if (
        isinstance(a, list) and isinstance(b, list) and len(a) == len(b) and a
        and all(isinstance(x, (int, float)) for x in a) and all(isinstance(x, (int, float)) for x in b)
    ):
        return [x + (y - x) * t for x, y in zip(a, b)]
    return a


def _eval_keyframed(k: List[Any], frame: float) -> Any:
    kfs = [kf for kf in k if isinstance(kf, dict) and "t" in kf]
    if not kfs:
        return None

    def sval(i: int):
        kf = kfs[i]
        if kf.get("s") is not None:
            return kf["s"]
        if i > 0 and kfs[i - 1].get("e") is not None:
            return kfs[i - 1]["e"]
        return None

    if frame <= kfs[0]["t"]:
        return sval(0)
    for i in range(len(kfs) - 1):
        t0, t1 = kfs[i]["t"], kfs[i + 1]["t"]
        if t0 <= frame < t1:
            v0 = sval(i)
            v1 = kfs[i].get("e") if kfs[i].get("e") is not None else sval(i + 1)
            if v0 is None:
                return v1
            if v1 is None or kfs[i].get("h") == 1:
                return v0
            return _interp(v0, v1, (frame - t0) / max(float(t1 - t0), 1e-6))
    last = sval(len(kfs) - 1)
    if last is None and len(kfs) >= 2:
        last = kfs[-2].get("e")
    return last


def _legacy_rest_value(k: List[Any], default: Any) -> Any:
    extracted_vals = []
    for kf in k:
        if not isinstance(kf, dict):
            continue
        if "s" in kf:
            extracted_vals.append(kf["s"])
        if "e" in kf:
            extracted_vals.append(kf["e"])
    if extracted_vals:
        mid_vals = extracted_vals[len(extracted_vals) // 2:] + extracted_vals
        for val in mid_vals:
            if (
                isinstance(val, list) and len(val) >= 2
                and all(isinstance(v, (int, float)) and abs(float(v)) < 1e-3 for v in val[:2])
            ):
                continue
            return val
        return extracted_vals[-1]
    return default


def _eval_prop_at_rest(prop: Optional[Dict], default: Any):
    """Значение свойства Lottie в средней точке анимации (интерполяция между ключами)."""
    if not isinstance(prop, dict):
        return default
    k = prop.get("k", default)
    if prop.get("a", 0) == 1 and isinstance(k, list) and k and isinstance(k[0], dict) and "t" in k[0]:
        fr = _REST_FRAME.get()
        if fr is not None:
            v = _eval_keyframed(k, fr)
            if v is not None:
                return v
        return _legacy_rest_value(k, default)
    return k


def _is_item_hidden(item: Dict) -> bool:
    if not isinstance(item, dict):
        return True
    if item.get("hd") is True:
        return True
    if item.get("ty") in ("fl", "st", "tr"):
        o = _eval_prop_at_rest(item.get("o"), 100)
        o_val = o[0] if isinstance(o, list) and o else (o if isinstance(o, (int, float)) else 100)
        if float(o_val) <= 0.01:
            return True
    return False


def _extract_group_tr_matrix(it_list: List[Dict]) -> Tuple[float, float, float, float, float, float, float]:
    px, py, ax, ay, sx, sy, rot = 0.0, 0.0, 0.0, 0.0, 1.0, 1.0, 0.0
    for item in it_list:
        if isinstance(item, dict) and item.get("ty") == "tr" and not item.get("hd"):
            p = _eval_prop_at_rest(item.get("p"), [0.0, 0.0])
            a = _eval_prop_at_rest(item.get("a"), [0.0, 0.0])
            s = _eval_prop_at_rest(item.get("s"), [100.0, 100.0])
            r = _eval_prop_at_rest(item.get("r"), 0.0)
            if isinstance(p, list) and len(p) >= 2 and isinstance(p[0], (int, float)):
                px, py = float(p[0]), float(p[1])
            if isinstance(a, list) and len(a) >= 2 and isinstance(a[0], (int, float)):
                ax, ay = float(a[0]), float(a[1])
            if isinstance(s, list) and len(s) >= 2 and isinstance(s[0], (int, float)):
                sx = float(s[0]) / 100.0 if abs(float(s[0])) > 1e-3 else 1.0
                sy = float(s[1]) / 100.0 if abs(float(s[1])) > 1e-3 else 1.0
            if isinstance(r, list) and r and isinstance(r[0], (int, float)):
                rot = float(r[0])
            elif isinstance(r, (int, float)):
                rot = float(r)
    return px, py, ax, ay, sx, sy, rot


def _apply_tr_point(x: float, y: float, px: float, py: float, ax: float, ay: float, sx: float, sy: float, rot_deg: float) -> Tuple[float, float]:
    dx = (x - ax) * sx
    dy = (y - ay) * sy
    if abs(rot_deg) > 1e-4:
        rad = math.radians(rot_deg)
        ca, sa = math.cos(rad), math.sin(rad)
        return dx * ca - dy * sa + px, dx * sa + dy * ca + py
    return dx + px, dy + py



def _compute_oriented_text_box(contours_pts: List[List[Tuple[float, float]]]) -> Tuple[float, float, float, float, float]:
    all_pts = [pt for c in contours_pts for pt in c]
    if not all_pts:
        return 256.0, 256.0, 200.0, 70.0, 0.0

    centroids = []
    for c in contours_pts:
        mx = sum(p[0] for p in c) / len(c)
        my = sum(p[1] for p in c) / len(c)
        centroids.append((mx, my))

    candidate_angles = [0.0]
    if len(centroids) >= 2:
        mean_x = sum(p[0] for p in centroids) / len(centroids)
        mean_y = sum(p[1] for p in centroids) / len(centroids)
        sxx = sum((p[0] - mean_x) ** 2 for p in centroids)
        syy = sum((p[1] - mean_y) ** 2 for p in centroids)
        sxy = sum((p[0] - mean_x) * (p[1] - mean_y) for p in centroids)
        if sxx + syy > 1e-3:
            pca_deg = math.degrees(0.5 * math.atan2(2 * sxy, sxx - syy))
            for delta in range(-6, 7):
                candidate_angles.append(pca_deg + delta)

    for deg in range(-88, 89, 2):
        candidate_angles.append(float(deg))

    best_angle = 0.0
    best_score = float("inf")
    best_bounds = (0.0, 100.0, 0.0, 40.0)

    for ang in candidate_angles:
        rad = math.radians(ang)
        ca, sa = math.cos(rad), math.sin(rad)
        us = [p[0] * ca + p[1] * sa for p in all_pts]
        ns = [-p[0] * sa + p[1] * ca for p in all_pts]
        u_min, u_max = min(us), max(us)
        n_min, n_max = min(ns), max(ns)
        w = max(u_max - u_min, 1e-2)
        h = max(n_max - n_min, 1e-2)
        if w < h * 1.2:
            continue
        c_ns = [-c[0] * sa + c[1] * ca for c in centroids]
        c_spread = (max(c_ns) - min(c_ns)) if len(c_ns) >= 2 else 0.0
        score = h * (1.0 + 0.85 * (c_spread / h))
        if abs(ang) < 1.5:
            score *= 0.92
        if score < best_score:
            best_score = score
            best_angle = ang
            best_bounds = (u_min, u_max, n_min, n_max)

    u_min, u_max, n_min, n_max = best_bounds
    w = max(u_max - u_min, 4.0)
    h = max(n_max - n_min, 2.0)
    uc = 0.5 * (u_min + u_max)
    nc = 0.5 * (n_min + n_max)

    rad = math.radians(best_angle)
    ca, sa = math.cos(rad), math.sin(rad)
    cx = uc * ca - nc * sa
    cy = uc * sa + nc * ca

    if best_angle > 85.0:
        best_angle -= 180.0
    elif best_angle < -85.0:
        best_angle += 180.0

    return cx, cy, w, h, round(best_angle, 2)


# ---------------------------------------------------------------------
# Сбор геометрии контейнера (группы / набора групп)
# ---------------------------------------------------------------------
def _col4(c: Any) -> Optional[List[float]]:
    if isinstance(c, list) and len(c) >= 3 and all(isinstance(x, (int, float)) for x in c[:3]):
        col = [float(c[0]), float(c[1]), float(c[2]), float(c[3]) if len(c) >= 4 and isinstance(c[3], (int, float)) else 1.0]
        if any(x > 1.05 for x in col[:3]):
            col = [col[0] / 255.0, col[1] / 255.0, col[2] / 255.0, 1.0]
        return col
    return None


def _gradient_first_color(gf: Dict) -> List[float]:
    try:
        g = gf.get("g", {})
        k = _eval_prop_at_rest(g.get("k"), [])
        if isinstance(k, list) and len(k) >= 4 and all(isinstance(x, (int, float)) for x in k[:4]):
            return [float(k[1]), float(k[2]), float(k[3]), 1.0]
    except Exception:
        pass
    return [1.0, 1.0, 1.0, 1.0]


def _obj_color(obj: Dict) -> List[float]:
    if obj.get("ty") == "gf":
        return _gradient_first_color(obj)
    return _col4(_eval_prop_at_rest(obj.get("c"), None)) or [1.0, 1.0, 1.0, 1.0]


def _poly_area_abs(pts: List[Tuple[float, float]]) -> float:
    a = 0.0
    n = len(pts)
    for i in range(n):
        x1, y1 = pts[i]
        x2, y2 = pts[(i + 1) % n]
        a += x1 * y2 - x2 * y1
    return abs(a) * 0.5


def _collect_info(it_list: List[Dict], apply_own_tr: bool = False) -> Dict[str, Any]:
    contours_pts: List[List[Tuple[float, float]]] = []
    has_primitives = False
    fills: List[List[float]] = []
    fill_objs: List[Dict] = []
    strokes: List[Tuple[List[float], float]] = []
    stroke_objs: List[Dict] = []

    def walk(items: List[Dict], is_root: bool, tf_stack: List[Tuple[float, ...]]):
        nonlocal has_primitives
        cur_tf = _extract_group_tr_matrix(items)
        active_stack = tf_stack if (is_root and not apply_own_tr) else (tf_stack + [cur_tf])
        for it in items:
            if not isinstance(it, dict) or _is_item_hidden(it):
                continue
            ty = it.get("ty")
            if ty in ("el", "rc", "sr"):
                has_primitives = True
            elif ty in ("fl", "gf"):
                fills.append(_obj_color(it))
                fill_objs.append(it)
            elif ty in ("st", "gs"):
                w = _eval_prop_at_rest(it.get("w"), 0.0)
                w_val = float(w[0]) if isinstance(w, list) and w and isinstance(w[0], (int, float)) else (float(w) if isinstance(w, (int, float)) else 0.0)
                if w_val > 0:
                    strokes.append((_obj_color(it), w_val))
                    stroke_objs.append(it)
            elif ty == "sh":
                ks_k = _eval_prop_at_rest(it.get("ks"), {})
                if isinstance(ks_k, list) and ks_k and isinstance(ks_k[0], dict):
                    ks_k = ks_k[0]
                if isinstance(ks_k, dict) and isinstance(ks_k.get("v"), list) and len(ks_k["v"]) >= 3:
                    pts = []
                    for pt in ks_k["v"]:
                        if isinstance(pt, list) and len(pt) >= 2 and isinstance(pt[0], (int, float)):
                            x, y = float(pt[0]), float(pt[1])
                            for px, py, ax, ay, sx, sy, rot in reversed(active_stack):
                                x, y = _apply_tr_point(x, y, px, py, ax, ay, sx, sy, rot)
                            pts.append((x, y))
                    if len(pts) >= 3:
                        contours_pts.append(pts)
            elif ty == "gr":
                walk(it.get("it", []), False, active_stack)

    walk(it_list, True, [])
    return {
        "vert_counts": tuple(len(c) for c in contours_pts),
        "contours_pts": contours_pts,
        "has_primitives": has_primitives,
        "fills": fills,
        "fill_objs": fill_objs,
        "strokes": strokes,
        "stroke_objs": stroke_objs,
    }


# ---------------------------------------------------------------------
# Отпечаток текста: инвариантен к повороту, масштабу, сдвигу, наклону
# ---------------------------------------------------------------------
def _fingerprint(info: Dict[str, Any]) -> Optional[Dict[str, Any]]:
    items = []
    for c in info["contours_pts"]:
        if len(c) >= 3:
            items.append([len(c), _poly_area_abs(c)])
    total = sum(a for _, a in items)
    if len(items) < 2 or total <= 1e-6:
        return None
    for it in items:
        it[1] = round(it[1] / total, 4)
    items.sort(key=lambda t: (t[0], t[1]))
    return {"counts": [t[0] for t in items], "ratios": [t[1] for t in items]}


def _fp_similar(a: Optional[Dict], b: Optional[Dict]) -> bool:
    if not a or not b or a["counts"] != b["counts"]:
        return False
    ra, rb = a.get("ratios"), b.get("ratios")
    if not ra or not rb:
        return True  # отпечаток из старого кэша: известны только числа вершин
    return all(abs(x - y) <= 0.02 + 0.12 * max(x, y) for x, y in zip(ra, rb))


# ---------------------------------------------------------------------
# Имена-буквы (After Effects называет группы после «Create Shapes from Text» буквами)
# ---------------------------------------------------------------------
_LETTER_NAME_RE = re.compile(r"^([A-Za-zА-Яа-яЁё0-9!?#$%&@])(?:\s+\d+)?$")


def _letter_of_name(nm: Any) -> Optional[str]:
    m = _LETTER_NAME_RE.match(str(nm).strip())
    return m.group(1) if m else None


def _extract_word_from_char_subgroups(subgroups: List[Dict]) -> Optional[str]:
    if len(subgroups) < 3:
        return None
    chars = [_letter_of_name(g.get("nm", "")) for g in subgroups]
    chars = [c for c in chars if c]
    if len(chars) >= max(3, int(len(subgroups) * 0.75)):
        return "".join(chars)
    return None


def _norm_name(s: Any) -> str:
    return re.sub(r"[^a-zа-яё0-9]+", "", str(s).lower())


# ---------------------------------------------------------------------
# Типографская проверка «это строка текста?» (теперь только как ДОПОЛНИТЕЛЬНЫЙ признак)
# ---------------------------------------------------------------------
def _strict_typographic_row_check(
    info: Dict[str, Any], min_contours: int = 4, max_contours: int = 45, inherited_fills: int = 0
) -> Tuple[bool, float]:
    verts = info["vert_counts"]
    contours = info["contours_pts"]
    if len(verts) < min_contours or len(verts) > max_contours or sum(verts) < 16:
        return False, -1000.0
    if info["has_primitives"]:
        return False, -1000.0

    unique_fills = {tuple(round(x, 2) for x in f[:3]) for f in info["fills"]}
    if len(unique_fills) == 0 and inherited_fills == 0:
        return False, -1000.0
    if len(unique_fills) > 2:
        return False, -1000.0
    if info["strokes"] and not info["fills"] and inherited_fills == 0:
        return False, -1000.0

    cx, cy, w, h, ang = _compute_oriented_text_box(contours)
    aspect = w / max(h, 1e-3)
    if not (1.6 <= aspect <= 16.0 and h >= 2.0 and w >= 6.0):
        return False, -1000.0

    rad = math.radians(ang)
    ca, sa = math.cos(rad), math.sin(rad)
    n_mins, n_maxs, u_centers, heights, widths = [], [], [], [], []
    for c in contours:
        us = [p[0] * ca + p[1] * sa for p in c]
        ns = [-p[0] * sa + p[1] * ca for p in c]
        ch_h = max(ns) - min(ns)
        ch_w = max(us) - min(us)
        if ch_h >= h * 0.42 and ch_w <= w * 0.65:
            n_mins.append(min(ns))
            n_maxs.append(max(ns))
            u_centers.append(0.5 * (min(us) + max(us)))
            heights.append(ch_h)
            widths.append(ch_w)

    if len(heights) < 3:
        return False, -500.0

    top_spread = (max(n_mins) - min(n_mins)) / max(h, 1e-3)
    bot_spread = (max(n_maxs) - min(n_maxs)) / max(h, 1e-3)
    u_span = (max(u_centers) - min(u_centers)) / max(w, 1e-3)
    if top_spread > 0.32 or bot_spread > 0.32 or u_span < 0.52:
        return False, -400.0

    score = 350.0 + (1.0 - top_spread) * 150.0 + (1.0 - bot_spread) * 150.0 + u_span * 120.0
    if len(unique_fills) <= 1 and not info["strokes"]:
        score += 120.0

    # Признаки именно БУКВ: у букв разная ширина и бывают «дырки» (e, a, o), у пальцев — нет.
    mean_w = sum(widths) / len(widths)
    cv_w = (sum((x - mean_w) ** 2 for x in widths) / len(widths)) ** 0.5 / max(mean_w, 1e-3)
    score += min(60.0, cv_w * 120.0)
    boxes = [_bbox_of_contour([[p[0], p[1]] for p in c]) for c in contours]
    if any(i != j and _bbox_contains(boxes[i], boxes[j]) for i in range(len(boxes)) for j in range(len(boxes))):
        score += 60.0
    if len(verts) >= 4 and len(set(verts)) == 1:
        score -= 250.0
    return True, score


# ---------------------------------------------------------------------
# Перечень всех мест, где может лежать текст
# ---------------------------------------------------------------------
def _layer_lists(lottie_obj: Dict) -> List[List[Dict]]:
    lists: List[List[Dict]] = [lottie_obj.get("layers", [])]
    for asset in lottie_obj.get("assets", []):
        if isinstance(asset, dict) and isinstance(asset.get("layers"), list):
            lists.append(asset["layers"])
    return lists


def _enumerate_containers(lottie_obj: Dict) -> List[Dict[str, Any]]:
    """
    kind 'A' — группа (или список shapes слоя) целиком состоит из текста;
    kind 'B' — набор групп-букв, лежащих рядом с чужим рисунком в одном списке.
    """
    out: List[Dict[str, Any]] = []

    def add(kind, items_list, parent_gr, members, layer, path, info, inh_fills, inh_strokes, spelled, depth):
        n = len(info["contours_pts"])
        if n < 2 or n > MAX_TEXT_CONTOURS or info["has_primitives"]:
            return
        fp = _fingerprint(info)
        if fp is None:
            return
        out.append(
            {
                "kind": kind, "items_list": items_list, "parent_gr": parent_gr, "members": members,
                "layer_ref": layer, "name": path, "info": info, "fp": fp,
                "inh_fill_objs": list(inh_fills), "inh_stroke_objs": list(inh_strokes),
                "spelled": spelled, "depth": depth,
            }
        )

    def visit(items, parent_gr, layer, path, inh_fills, inh_strokes, depth):
        if depth > 14 or not isinstance(items, list):
            return
        visible = [it for it in items if isinstance(it, dict) and not _is_item_hidden(it)]
        child_grs = [it for it in visible if it.get("ty") == "gr"]
        spelled = _extract_word_from_char_subgroups(child_grs)

        add("A", items, parent_gr, None, layer, path, _collect_info(items), inh_fills, inh_strokes, spelled, depth)

        letter_grs = [g for g in child_grs if _letter_of_name(g.get("nm", "")) is not None]
        letter_ids = {id(g) for g in letter_grs}
        many_letters = len(letter_grs) >= 3
        if many_letters and len(letter_grs) < len(child_grs):
            add("B", items, parent_gr, letter_grs, layer, path + "/<буквы>", _collect_info(letter_grs),
                inh_fills, inh_strokes, _extract_word_from_char_subgroups(letter_grs), depth)

        own_fills = [it for it in visible if it.get("ty") in ("fl", "gf")]
        own_strokes = [it for it in visible if it.get("ty") in ("st", "gs")]
        for g in child_grs:
            if many_letters and id(g) in letter_ids:
                continue
            visit(g.get("it", []), g, layer, f"{path}/{g.get('nm', '')}", own_fills + inh_fills,
                  own_strokes + inh_strokes, depth + 1)

    for layers in _layer_lists(lottie_obj):
        for layer in layers:
            if isinstance(layer, dict) and not _is_item_hidden(layer) and layer.get("ty") == 4 and isinstance(layer.get("shapes"), list):
                visit(layer["shapes"], None, layer, str(layer.get("nm", "Layer")), [], [], 0)
    return out


def _lists_inside(outer_items: List[Dict], inner_items: List[Dict]) -> bool:
    for it in outer_items:
        if isinstance(it, dict) and it.get("ty") == "gr":
            sub = it.get("it", [])
            if sub is inner_items or _lists_inside(sub, inner_items):
                return True
    return False


# ---------------------------------------------------------------------
# Определение старого ника и «отпечатков» текста для всего пака
# ---------------------------------------------------------------------
GLOBAL_PACK_SIGNATURES: List[Dict[str, Any]] = []
DETECTED_OLD_NICK: str = ""
NICK_TRUSTED: bool = False


def expected_contour_range_for_nick(nick: str) -> Tuple[int, int]:
    """Ожидаемый диапазон числа контуров для старого ника (напр. 'InterFacer' -> ~9..16)."""
    clean = re.sub(r"\s+", "", nick)
    if not clean:
        return (3, 70)
    try:
        fpath = get_font_path(PRESET_FONTS[3][0])
        cnt = len(text_to_lottie_contours_cached(clean, fpath))
        return (max(2, cnt - 3), cnt + 4)
    except Exception:
        n = len(clean)
        return (max(2, n - 1), n * 2 + 2)


def analyze_and_cache_pack_signatures(
    lottie_list: List[Dict], user_hint_old_nick: str = "", hint_trusted: bool = True
) -> Tuple[List[Dict[str, Any]], str]:
    """
    Ищет в паке то, что повторяется в большинстве стикеров и выглядит как строка букв.
    Это и есть чужой ник. Результат кэшируется на диск.
    """
    global GLOBAL_PACK_SIGNATURES, DETECTED_OLD_NICK, NICK_TRUSTED

    N = len(lottie_list)
    trusted = False
    if user_hint_old_nick.strip():
        DETECTED_OLD_NICK = user_hint_old_nick.strip()
        trusted = bool(hint_trusted)
        NICK_TRUSTED = trusted
    elif not DETECTED_OLD_NICK:
        NICK_TRUSTED = False

    clusters_by_key: Dict[Tuple[int, ...], List[Dict[str, Any]]] = {}
    for s_idx, data in enumerate(lottie_list):
        tok = _REST_FRAME.set(_rest_frame_for(data))
        try:
            for c in _enumerate_containers(data):
                fp = c["fp"]
                n = len(fp["counts"])
                key = tuple(fp["counts"])
                bucket = clusters_by_key.setdefault(key, [])
                cl = next((x for x in bucket if _fp_similar(x["fp"], fp)), None)
                if cl is None:
                    cl = {"fp": fp, "stickers": set(), "reps": [], "n": n}
                    bucket.append(cl)
                if s_idx not in cl["stickers"]:
                    cl["stickers"].add(s_idx)
                    if len(cl["reps"]) < 4:
                        cl["reps"].append(c)
        finally:
            _REST_FRAME.reset(tok)

    nick_weight = 1.0 if trusted else 0.4
    min_c, max_c = (3, 70)
    if DETECTED_OLD_NICK and (trusted or NICK_TRUSTED):
        min_c, max_c = expected_contour_range_for_nick(DETECTED_OLD_NICK)
    nick_known = bool(DETECTED_OLD_NICK and (trusted or NICK_TRUSTED))
    nick_norm = _norm_name(DETECTED_OLD_NICK)
    min_rec = 1 if N <= 3 else max(2, int(math.ceil(0.3 * N)))

    scored: List[Tuple[float, int, int, Dict[str, Any], bool]] = []
    for bucket in clusters_by_key.values():
        for cl in bucket:
            rec_n = len(cl["stickers"])
            n = cl["n"]
            if rec_n < min_rec or n < 2:
                continue
            rows, row_best = 0, 0.0
            for c in cl["reps"]:
                ok, sc = _strict_typographic_row_check(c["info"], 3, MAX_TEXT_CONTOURS, 1 if c["inh_fill_objs"] else 0)
                if ok:
                    rows += 1
                    row_best = max(row_best, sc)
            row_frac = rows / max(1, len(cl["reps"]))
            rec = rec_n / max(N, 1)
            nick_fit = nick_known and (min_c <= n <= max_c)
            spelled_hit = any(c.get("spelled") for c in cl["reps"])
            name_hit = bool(nick_norm) and any(nick_norm in _norm_name(c["name"]) for c in cl["reps"])
            eligible = (
                (n >= 3 and row_frac >= 0.5)
                or (n >= 4 and rec >= 0.6)
                or (nick_fit and rec >= 0.5)
                or spelled_hit
            )
            if not eligible:
                continue
            score = rec * 1000.0 + row_frac * 500.0 + row_best * 0.3
            uniform = n >= 4 and len(set(cl["fp"]["counts"])) == 1
            if uniform and not (spelled_hit or name_hit):
                score -= 1500.0  # ряд одинаковых контуров — это скорее пальцы/полоски, чем буквы
            if nick_fit:
                score += 500.0 * nick_weight
            elif nick_known and n >= 2:
                score -= 600.0  # число контуров не совпадает с известным ником
            if spelled_hit:
                score += 600.0
            if name_hit:
                score += 500.0 * nick_weight
            scored.append((score, rec_n, n, cl, uniform and not (spelled_hit or name_hit)))

    scored.sort(key=lambda t: t[0], reverse=True)
    chosen: List[Dict[str, Any]] = []
    if scored:
        best_score, best_rec, best_n, best_cl, _ = scored[0]
        chosen.append(best_cl)
        for sc, rec_n, n, cl, weak in scored[1:]:
            if len(chosen) >= 3:
                break
            # доп. отпечаток (напр. текст другой длины на части стикеров) — только если он почти так же хорош
            if not weak and rec_n >= 0.5 * best_rec and abs(n - best_n) <= 4 and sc >= best_score - 500.0:
                chosen.append(cl)

    GLOBAL_PACK_SIGNATURES = [{"counts": cl["fp"]["counts"], "ratios": cl["fp"]["ratios"]} for cl in chosen]

    # Ник угадываем только если пользователь его не задал
    if not user_hint_old_nick.strip() and chosen:
        names: collections.Counter = collections.Counter()
        spelled_seen = False
        for cl in chosen:
            for c in cl["reps"]:
                if c.get("spelled") and len(c["spelled"]) >= 3:
                    names[c["spelled"]] += 3
                    spelled_seen = True
                last = str(c["name"]).split("/")[-1]
                clean_nm = re.sub(r"\s*(outlines|контуры|layer|слой|group|группа|\d+)\s*", "", last, flags=re.I).strip(" -_.")
                if (
                    3 <= len(clean_nm) <= 18
                    and re.match(r"^[A-Za-zА-Яа-я0-9_!]+$", clean_nm)
                    and clean_nm.lower() not in GENERIC_NAME_WORDS
                ):
                    names[clean_nm] += 1
        if names:
            best_name, cnt = names.most_common(1)[0]
            if cnt >= 2:
                DETECTED_OLD_NICK = best_name
                NICK_TRUSTED = spelled_seen

    _save_signature_cache()
    return GLOBAL_PACK_SIGNATURES, DETECTED_OLD_NICK


def _save_signature_cache():
    try:
        with _DB_LOCK:
            _atomic_write_text(
                SIGNATURE_CACHE_FILE,
                json.dumps(
                    {
                        "version": 2,
                        "old_nick": DETECTED_OLD_NICK,
                        "nick_trusted": NICK_TRUSTED,
                        "signatures": GLOBAL_PACK_SIGNATURES,
                    },
                    ensure_ascii=False,
                ),
            )
    except Exception as e:
        logging.warning("Не удалось сохранить кэш отпечатков: %s", e)


def load_cached_pack_signatures() -> Tuple[List[Dict[str, Any]], str]:
    global GLOBAL_PACK_SIGNATURES, DETECTED_OLD_NICK, NICK_TRUSTED
    if GLOBAL_PACK_SIGNATURES:
        return GLOBAL_PACK_SIGNATURES, DETECTED_OLD_NICK
    if SIGNATURE_CACHE_FILE.exists():
        try:
            raw = json.loads(SIGNATURE_CACHE_FILE.read_text(encoding="utf-8"))
            sigs: List[Dict[str, Any]] = []
            if isinstance(raw, dict):
                DETECTED_OLD_NICK = raw.get("old_nick", "")
                NICK_TRUSTED = bool(raw.get("nick_trusted", False))
                for s in raw.get("signatures", []):
                    if isinstance(s, dict) and isinstance(s.get("counts"), list):
                        sigs.append({"counts": [int(x) for x in s["counts"]], "ratios": s.get("ratios")})
                    elif isinstance(s, list):  # старый формат кэша: порядок вершин
                        sigs.append({"counts": sorted(int(x) for x in s), "ratios": None})
            elif isinstance(raw, list):
                sigs = [{"counts": sorted(int(x) for x in s), "ratios": None} for s in raw if isinstance(s, list)]
            GLOBAL_PACK_SIGNATURES = sigs
        except Exception:
            pass
    return GLOBAL_PACK_SIGNATURES, DETECTED_OLD_NICK


def reset_signature_state():
    global GLOBAL_PACK_SIGNATURES, DETECTED_OLD_NICK, NICK_TRUSTED
    GLOBAL_PACK_SIGNATURES = []
    DETECTED_OLD_NICK = ""
    NICK_TRUSTED = False


# ---------------------------------------------------------------------
# Кандидаты на замену внутри ОДНОГО стикера
# ---------------------------------------------------------------------
def _pick_best_text_fill(info: Dict[str, Any], inherited_objs: List[Dict]) -> Tuple[List[float], Optional[Dict]]:
    if info["fill_objs"]:
        objs, colors = info["fill_objs"], info["fills"]
    else:
        objs, colors = list(inherited_objs), [_obj_color(o) for o in inherited_objs]
    if not objs:
        return [1.0, 1.0, 1.0, 1.0], None
    if len(objs) == 1:
        return colors[0], objs[0]
    for idx, f in enumerate(colors):
        if 0.299 * f[0] + 0.587 * f[1] + 0.114 * f[2] > 0.15:
            return f, objs[idx]
    return colors[0], objs[0]


def find_all_text_candidates_in_lottie(lottie_obj: Dict) -> List[Dict[str, Any]]:
    """
    Ранжированный список кандидатов. Кандидаты, совпавшие с отпечатком пака, идут первыми.
    Используется и автозаменой, и ручным редактором одного стикера.
    """
    sigs, old_nick = load_cached_pack_signatures()
    nick_norm = _norm_name(old_nick)
    nick_known = bool(old_nick and NICK_TRUSTED)
    min_c, max_c = expected_contour_range_for_nick(old_nick) if nick_known else (3, MAX_TEXT_CONTOURS)

    tok = _REST_FRAME.set(_rest_frame_for(lottie_obj))
    try:
        containers = _enumerate_containers(lottie_obj)
    finally:
        _REST_FRAME.reset(tok)

    cands: List[Dict[str, Any]] = []
    for c in containers:
        fp, info = c["fp"], c["info"]
        n = len(fp["counts"])
        sig_hit = any(_fp_similar(fp, s) for s in sigs)
        ok, row_score = _strict_typographic_row_check(info, 3, MAX_TEXT_CONTOURS, 1 if c["inh_fill_objs"] else 0)
        score = row_score
        name_low = str(c["name"]).lower()
        name_norm = _norm_name(c["name"])
        spelled = c.get("spelled")
        evidence = False

        if sig_hit:
            score += 6000.0
            evidence = True
        if nick_norm and (nick_norm in name_norm or (spelled and _norm_name(spelled) == nick_norm)):
            score += 7000.0 if spelled else 3000.0
            evidence = True
        elif spelled:
            score += 2500.0
            evidence = True
        elif any(tk in name_low for tk in STRICT_TEXT_KEYWORDS):
            score += 1500.0

        if not evidence and (set(re.split(r"[^a-zа-яё0-9]+", name_low)) & DRAWING_NAME_TOKENS):
            score -= 900.0
        if nick_known and not sig_hit and not (min_c - 1 <= n <= max_c + 2):
            score -= 2500.0
        if score < -700.0 and not evidence:
            continue

        c = dict(c)
        c.update(score=score, sig_hit=sig_hit, row_ok=ok, evidence=evidence)
        cands.append(c)

    cands.sort(key=lambda x: x["score"], reverse=True)
    cands = cands[:40]

    # обёртки с тем же отпечатком: оставляем самую внутреннюю группу (её tr/анимация сохраняются)
    keep: List[Dict[str, Any]] = []
    for c in cands:
        drop = False
        for d in cands:
            if d is c or not _fp_similar(c["fp"], d["fp"]):
                continue
            if c["kind"] == "A" and d["kind"] == "A" and c["items_list"] is not d["items_list"] \
                    and _lists_inside(c["items_list"], d["items_list"]):
                drop = True
                break
        if not drop:
            keep.append(c)
    return keep[:15]


def _select_auto_targets(cands: List[Dict[str, Any]]) -> Tuple[List[Dict[str, Any]], str]:
    """Что менять автоматически: все совпавшие с отпечатком пака, иначе — уверенный лучший + его копии."""
    hits = [c for c in cands if c["sig_hit"]]
    if hits:
        return hits, "signature"
    if cands and (cands[0]["row_ok"] or cands[0]["evidence"]):
        best = cands[0]
        targets = [best]
        for c in cands[1:]:
            if _fp_similar(best["fp"], c["fp"]) and c["items_list"] is not best["items_list"]:
                targets.append(c)
        return targets, "typographic"
    return [], "none"


def detect_mode_for_lottie(lottie_obj: Dict) -> Tuple[str, int, float]:
    cands = find_all_text_candidates_in_lottie(lottie_obj)
    targets, mode = _select_auto_targets(cands)
    return mode, len(targets), (cands[0]["score"] if cands else -9999.0)


# ---------------------------------------------------------------------
# Замена
# ---------------------------------------------------------------------
def _fit_box(info: Dict[str, Any], scale_mult: float) -> Tuple[float, float, float, float, float]:
    cx, cy, old_w, old_h, angle = _compute_oriented_text_box(info["contours_pts"])
    box_w = old_w * 0.96 * scale_mult
    box_h = max(old_h * 1.02, min(old_w * 0.34, old_h * 1.32)) * scale_mult
    return cx, cy, box_w, box_h, angle


def _identity_tr() -> Dict:
    return {
        "ty": "tr", "p": {"a": 0, "k": [0, 0]}, "a": {"a": 0, "k": [0, 0]}, "s": {"a": 0, "k": [100, 100]},
        "r": {"a": 0, "k": 0}, "o": {"a": 0, "k": 100}, "sk": {"a": 0, "k": 0}, "sa": {"a": 0, "k": 0},
    }


def _apply_text_to_target(
    target: Dict[str, Any], user_text: str, font_path: str, scale_mult: float,
    dx: float, dy: float, ang_off: float, override_color: Optional[List[float]],
):
    info = target["info"]
    cx, cy, bw, bh, ang = _fit_box(info, scale_mult)
    cx, cy, ang = cx + dx, cy + dy, ang + ang_off

    fill_color, fill_obj = _pick_best_text_fill(info, target["inh_fill_objs"])
    if override_color:
        fill_color, fill_obj = override_color, None
    if info["strokes"]:
        stroke_col, stroke_w = info["strokes"][0]
        stroke_obj = info["stroke_objs"][0]
    elif target["inh_stroke_objs"]:
        stroke_obj = target["inh_stroke_objs"][0]
        stroke_col, stroke_w = _obj_color(stroke_obj), 6.0
    else:
        stroke_col, stroke_w, stroke_obj = None, 0.0, None

    items = target["items_list"]

    # --- B: буквы-подгруппы рядом с чужим рисунком: убираем только их, рисунок остаётся
    if target["kind"] == "B":
        ids = {id(m) for m in target["members"]}
        grp = build_lottie_text_group(
            user_text, font_path, cx, cy, bw, bh, ang, color=fill_color, stroke_color=stroke_col,
            stroke_width=stroke_w, keep_tr=None, keep_fl=fill_obj, keep_st=stroke_obj,
        )
        new_items, placed = [], False
        for it in items:
            if id(it) in ids:
                if not placed:
                    new_items.append(grp)
                    placed = True
                continue
            new_items.append(it)
        items[:] = new_items
        return

    # --- A: контейнер целиком текстовый
    parent_gr = target["parent_gr"]
    if parent_gr is None:
        # список shapes слоя: сохраняем всё, что не относится к тексту, новую группу ставим на место старой
        grp = build_lottie_text_group(
            user_text, font_path, cx, cy, bw, bh, ang, color=fill_color, stroke_color=stroke_col,
            stroke_width=stroke_w, keep_tr=None, keep_fl=fill_obj, keep_st=stroke_obj,
        )
        new_items, placed = [], False
        for it in items:
            if isinstance(it, dict) and it.get("ty") in ("gr", "sh"):
                if not placed:
                    new_items.append(grp)
                    placed = True
                continue
            new_items.append(it)
        if not placed:
            new_items.append(grp)
        items[:] = new_items
        return

    glyphs = build_lottie_glyph_shapes(user_text, font_path, cx, cy, bw, bh, ang)
    kept: List[Dict] = []
    tr_item: Optional[Dict] = None
    for it in items:
        if not isinstance(it, dict):
            kept.append(it)
            continue
        ty = it.get("ty")
        if ty in ("sh", "gr"):
            continue
        if ty == "tr":
            tr_item = it
            continue
        kept.append(it)

    if override_color:
        kept = [it for it in kept if it.get("ty") not in ("fl", "gf")]
    has_fill = any(isinstance(it, dict) and it.get("ty") in ("fl", "gf") and not _is_item_hidden(it) for it in kept)
    has_stroke = any(isinstance(it, dict) and it.get("ty") in ("st", "gs") and not _is_item_hidden(it) for it in kept)

    for it in kept:
        if isinstance(it, dict) and it.get("ty") == "fl":
            it["r"] = 2  # even-odd: дырки в буквах (e, a, o) гарантированно прозрачные

    if not has_fill:
        if fill_obj is not None:
            f = copy.deepcopy(fill_obj)
            f["r"] = 2
        else:
            f = {"ty": "fl", "nm": "Fill", "c": {"a": 0, "k": list(fill_color[:4])}, "o": {"a": 0, "k": 100}, "r": 2}
        kept.append(f)
    if not has_stroke and stroke_obj is not None and not override_color:
        st = copy.deepcopy(stroke_obj)
        idx = next((i for i, it in enumerate(kept) if isinstance(it, dict) and it.get("ty") in ("fl", "gf")), len(kept))
        kept.insert(idx, st)

    items[:] = glyphs + kept + [tr_item if tr_item is not None else _identity_tr()]


def replace_text_in_lottie(
    lottie_obj: Dict,
    user_text: str,
    font_path: str,
    candidate_index: int = 0,
    scale_mult: float = 1.0,
    dx_offset: float = 0.0,
    dy_offset: float = 0.0,
    angle_offset: float = 0.0,
    override_color: Optional[List[float]] = None,
    report: Optional[Dict[str, Any]] = None,
) -> Dict:
    """
    candidate_index == 0 — автоматический режим: меняются ВСЕ копии старого ника (по отпечатку пака).
    candidate_index >= 1 — ручной режим (редактор одного стикера): меняется ровно кандидат №candidate_index.
    В report пишется, как именно найден текст: signature / typographic / manual / builtin / none.
    """
    data = copy.deepcopy(lottie_obj)
    data["nm"] = clean_any_bot_mentions(str(data.get("nm", "sticker")))
    if report is None:
        report = {}
    report.update(mode="none", targets=0, score=None)

    layer_lists = _layer_lists(data)

    # 1. Встроенные шаблоны с _text_boxes
    replaced_builtin = False
    for l_list in layer_lists:
        for layer in l_list:
            if isinstance(layer, dict) and "_text_boxes" in layer:
                boxes = layer.pop("_text_boxes")
                shapes = [s for s in layer.get("shapes", []) if s.get("nm") != "USER_TEXT_GROUP"]
                for b in boxes:
                    txt = user_text + b.get("suffix", "")
                    col = override_color if override_color else b.get("color", [1, 1, 1, 1])
                    shapes.append(
                        build_lottie_text_group(
                            txt, font_path, cx=b["cx"] + dx_offset, cy=b["cy"] + dy_offset,
                            box_w=b["w"] * scale_mult, box_h=b["h"] * scale_mult,
                            angle_deg=b.get("angle", 0.0) + angle_offset, color=col,
                        )
                    )
                layer["shapes"] = shapes
                replaced_builtin = True
    if replaced_builtin:
        data["tgs"] = 1
        data["w"] = 512
        data["h"] = 512
        data["fr"] = 60
        report.update(mode="builtin", targets=1)
        return data

    # 2. Динамические текстовые слои (ty == 5)
    converted = 0
    for l_list in layer_lists:
        for layer in l_list:
            if isinstance(layer, dict) and not _is_item_hidden(layer) and layer.get("ty") == 5:
                t_doc = layer.get("t", {}).get("d", {}).get("k", [{}])[0].get("s", {})
                fc = t_doc.get("fc", [1.0, 1.0, 1.0])
                col = override_color if override_color else (
                    [float(fc[0]), float(fc[1]), float(fc[2]), 1.0] if isinstance(fc, list) and len(fc) >= 3 else [1, 1, 1, 1])
                sz = t_doc.get("sz", [220.0, 75.0])
                ps = t_doc.get("ps", [-110.0, -37.5])
                cx = (float(ps[0]) + float(sz[0]) * 0.5 if isinstance(ps, list) and isinstance(sz, list) else 0.0) + dx_offset
                cy = (float(ps[1]) + float(sz[1]) * 0.5 if isinstance(ps, list) and isinstance(sz, list) else 0.0) + dy_offset
                bw = (float(sz[0]) if isinstance(sz, list) else 220.0) * scale_mult
                bh = (float(sz[1]) if isinstance(sz, list) else 75.0) * scale_mult
                layer["ty"] = 4
                layer.pop("t", None)
                layer["shapes"] = [
                    build_lottie_text_group(user_text, font_path, cx=cx, cy=cy, box_w=bw, box_h=bh, angle_deg=angle_offset, color=col)
                ]
                converted += 1
    if converted:
        data["tgs"] = 1
        report.update(mode="text-layer", targets=converted)
        return data

    # 3. Векторный текст (контуры букв)
    tok = _REST_FRAME.set(_rest_frame_for(data))
    try:
        candidates = find_all_text_candidates_in_lottie(data)
        if candidate_index <= 0:
            targets, mode = _select_auto_targets(candidates)
        elif candidate_index <= len(candidates):
            targets, mode = [candidates[candidate_index - 1]], "manual"
        else:
            targets, mode = [], "none"
        for t in targets:
            _apply_text_to_target(t, user_text, font_path, scale_mult, dx_offset, dy_offset, angle_offset, override_color)
    finally:
        _REST_FRAME.reset(tok)

    report.update(mode=mode, targets=len(targets), score=(candidates[0]["score"] if candidates else None))
    data["tgs"] = 1  # размер и частоту кадров исходного стикера НЕ трогаем
    return data


def analyze_templates_coverage(templates_lottie: List[Dict]) -> Tuple[int, List[int], List[int]]:
    """Сколько шаблонов бот умеет переделывать. Возвращает (всего, номера_без_текста, номера_слабая_уверенность) (с 1)."""
    missing, weak = [], []
    for i, tpl in enumerate(templates_lottie):
        rep: Dict[str, Any] = {}
        try:
            replace_text_in_lottie(tpl, "X", get_font_path(PRESET_FONTS[3][0]), report=rep)
        except Exception:
            rep = {"mode": "none"}
        if rep.get("mode") == "none":
            missing.append(i + 1)
        elif rep.get("mode") == "typographic":
            weak.append(i + 1)
    return len(templates_lottie), missing, weak


def lottie_to_tgs_bytes(lottie_obj: Dict) -> bytes:
    raw_str = json.dumps(lottie_obj, separators=(",", ":"), ensure_ascii=False)
    buf = io.BytesIO()
    with gzip.GzipFile(filename="sticker.json", mode="wb", fileobj=buf, compresslevel=9) as gz:
        gz.write(raw_str.encode("utf-8"))
    return buf.getvalue()


# =====================================================================
# 12 ВСТРОЕННЫХ ШАБЛОНОВ (ПО УМОЛЧАНИЮ)
# =====================================================================
def _tr(px=0.0, py=0.0, r=0.0, sx=100.0, sy=100.0):
    return {
        "ty": "tr",
        "p": {"a": 0, "k": [px, py]},
        "a": {"a": 0, "k": [0, 0]},
        "s": {"a": 0, "k": [sx, sy]},
        "r": {"a": 0, "k": r},
        "o": {"a": 0, "k": 100},
        "sk": {"a": 0, "k": 0},
        "sa": {"a": 0, "k": 0},
    }


def _fl(color):
    return {"ty": "fl", "c": {"a": 0, "k": color}, "o": {"a": 0, "k": 100}, "r": 1}


def _st(color, width=10):
    return {"ty": "st", "c": {"a": 0, "k": color}, "o": {"a": 0, "k": 100}, "w": {"a": 0, "k": width}, "lc": 2, "lj": 2}


def _circle(cx, cy, diam, fill=None, stroke=None, sw=10):
    it = [{"ty": "el", "p": {"a": 0, "k": [cx, cy]}, "s": {"a": 0, "k": [diam, diam]}}]
    if fill:
        it.append(_fl(fill))
    if stroke:
        it.append(_st(stroke, sw))
    it.append(_tr())
    return {"ty": "gr", "nm": "circle", "it": it}


def _rect(cx, cy, w, h, roundness=20, fill=None, stroke=None, sw=10, r=0.0):
    it = [{"ty": "rc", "p": {"a": 0, "k": [0, 0]}, "s": {"a": 0, "k": [w, h]}, "r": {"a": 0, "k": roundness}}]
    if fill:
        it.append(_fl(fill))
    if stroke:
        it.append(_st(stroke, sw))
    it.append(_tr(px=cx, py=cy, r=r))
    return {"ty": "gr", "nm": "rect", "it": it}


def _poly(pts, closed=True, fill=None, stroke=None, sw=10):
    z = [[0, 0] for _ in pts]
    it = [{"ty": "sh", "ks": {"a": 0, "k": {"i": z, "o": z, "v": pts, "c": closed}}}]
    if fill:
        it.append(_fl(fill))
    if stroke:
        it.append(_st(stroke, sw))
    it.append(_tr())
    return {"ty": "gr", "nm": "poly", "it": it}


def _anim_kf(v1, v2, frames=120):
    mid = frames // 2
    return {
        "a": 1,
        "k": [
            {"i": {"x": [0.42], "y": [1]}, "o": {"x": [0.58], "y": [0]}, "t": 0, "s": v1, "e": v2},
            {"i": {"x": [0.42], "y": [1]}, "o": {"x": [0.58], "y": [0]}, "t": mid, "s": v2, "e": v1},
            {"t": frames, "s": v1},
        ],
    }


def _make_base_tgs(name: str, shapes: List[Dict], text_boxes: List[Dict], anim_type: str = "pulse") -> Dict:
    ks = {
        "o": {"a": 0, "k": 100},
        "r": {"a": 0, "k": 0},
        "p": {"a": 0, "k": [256, 256, 0]},
        "a": {"a": 0, "k": [256, 256, 0]},
        "s": {"a": 0, "k": [100, 100, 100]},
    }
    if anim_type == "shake":
        ks["p"] = _anim_kf([256, 244, 0], [256, 268, 0])
        ks["r"] = _anim_kf([-6], [6])
    elif anim_type == "spin_rock":
        ks["r"] = _anim_kf([-18], [18])
        ks["s"] = _anim_kf([94, 94, 100], [104, 104, 100])
    elif anim_type == "pulse":
        ks["s"] = _anim_kf([92, 92, 100], [104, 104, 100])
    elif anim_type == "bounce":
        ks["p"] = _anim_kf([256, 266, 0], [256, 238, 0])

    layer = {
        "ddd": 0,
        "ind": 1,
        "ty": 4,
        "nm": "TEXT_TEMPLATE_MAIN",
        "sr": 1,
        "ks": ks,
        "ao": 0,
        "shapes": shapes,
        "ip": 0,
        "op": 120,
        "st": 0,
        "bm": 0,
        "_text_boxes": text_boxes,
    }
    return {
        "tgs": 1,
        "v": "5.5.2",
        "fr": 60,
        "ip": 0,
        "op": 120,
        "w": 512,
        "h": 512,
        "nm": name,
        "ddd": 0,
        "assets": [],
        "layers": [layer],
    }


def get_builtin_templates() -> List[Tuple[str, str, Dict]]:
    W = [1, 1, 1, 1]
    B = [0.04, 0.04, 0.05, 1]
    GRAY = [0.65, 0.68, 0.72, 1]
    PEACH = [0.97, 0.84, 0.72, 1]
    ORANGE = [0.96, 0.36, 0.08, 1]
    RED = [0.88, 0.12, 0.12, 1]

    templates = []
    t1_shapes = [
        _poly([[70, 210], [150, 145], [260, 140], [390, 220], [350, 340], [220, 370], [110, 290]], True, B, W, 12),
        _poly([[440, 200], [355, 135], [240, 145], [160, 210], [275, 295], [395, 290]], True, B, W, 12),
        _rect(175, 330, 65, 32, 14, B, W, 10, -35),
        _rect(215, 350, 65, 32, 14, B, W, 10, -35),
        _rect(255, 365, 60, 30, 14, B, W, 10, -35),
    ]
    templates.append(("01_handshake", "🤝", _make_base_tgs("01_handshake", t1_shapes, [{"cx": 230, "cy": 245, "w": 150, "h": 55, "angle": 32, "color": W}], "shake")))

    t2_shapes = [
        _circle(256, 256, 420, B, W, 12),
        _rect(256, 62, 55, 28, 6, W),
        _rect(256, 450, 55, 28, 6, W),
        _rect(62, 256, 28, 55, 6, W),
        _rect(450, 256, 28, 55, 6, W),
        _circle(256, 256, 290, B, GRAY, 10),
    ]
    templates.append(("02_chip", "🎰", _make_base_tgs("02_chip", t2_shapes, [{"cx": 256, "cy": 256, "w": 220, "h": 85, "angle": -22, "color": W}], "spin_rock")))

    t3_shapes = [
        _rect(256, 256, 240, 440, 44, B, GRAY, 12),
        _rect(256, 256, 214, 414, 34, PEACH, B, 6),
        _rect(256, 68, 64, 16, 8, B),
    ]
    templates.append(("03_iphone", "📱", _make_base_tgs("03_iphone", t3_shapes, [{"cx": 256, "cy": 256, "w": 175, "h": 80, "angle": 0, "color": B}], "pulse")))

    t4_shapes = [
        _circle(165, 245, 160, B, W, 10),
        _circle(240, 165, 175, B, W, 10),
        _circle(340, 205, 165, B, W, 10),
        _circle(345, 305, 160, B, W, 10),
        _circle(235, 335, 165, B, W, 10),
        _circle(256, 256, 225, B, W, 10),
    ]
    templates.append(("04_cloud", "💭", _make_base_tgs("04_cloud", t4_shapes, [{"cx": 256, "cy": 256, "w": 155, "h": 65, "angle": -90, "color": W}], "pulse")))

    t5_shapes = [
        _rect(290, 155, 140, 160, 65, None, W, 22, r=8),
        _rect(256, 315, 250, 220, 36, B, W, 12, r=6),
    ]
    templates.append(("05_lock", "🔒", _make_base_tgs("05_lock", t5_shapes, [{"cx": 256, "cy": 315, "w": 195, "h": 75, "angle": 6, "color": W, "suffix": "!"}], "shake")))

    t6_shapes = [
        _circle(140, 120, 86, B, W, 8),
        _poly([[130, 160], [150, 270], [210, 290], [190, 195]], True, W, B, 8),
        _circle(285, 225, 130, W, B, 10),
        _poly([[200, 445], [225, 285], [345, 295], [375, 445]], True, W, B, 10),
    ]
    templates.append(("06_liberty", "🗽", _make_base_tgs("06_liberty", t6_shapes, [{"cx": 285, "cy": 225, "w": 105, "h": 48, "angle": 20, "color": B}], "bounce")))

    t7_shapes = [
        _poly([[95, 230], [65, 340], [155, 420], [355, 420], [445, 340], [415, 230]], True, W, B, 10),
        _circle(256, 315, 165, W, B, 10),
        _rect(256, 338, 86, 36, 16, ORANGE, B, 6),
        _poly([[246, 385], [266, 385], [262, 440], [250, 440]], True, RED, B, 4),
        _rect(256, 145, 370, 130, 12, W, B, 12),
    ]
    templates.append(("07_duck", "🦆", _make_base_tgs("07_duck", t7_shapes, [{"cx": 256, "cy": 145, "w": 330, "h": 95, "angle": 0, "color": B}], "bounce")))

    t8_shapes = [_circle(135, 256, 220, B, W, 10), _circle(385, 256, 220, B, W, 10)]
    t8_boxes = [{"cx": 140, "cy": 240, "w": 125, "h": 50, "angle": 0, "color": W}, {"cx": 380, "cy": 265, "w": 125, "h": 50, "angle": 0, "color": W}]
    templates.append(("08_twins", "⚫", _make_base_tgs("08_twins", t8_shapes, t8_boxes, "pulse")))

    t9_shapes = [_poly([[95, 450], [75, 290], [135, 140], [235, 85], [340, 155], [385, 310], [395, 450]], True, B, W, 10)]
    templates.append(("09_hood", "🥷", _make_base_tgs("09_hood", t9_shapes, [{"cx": 245, "cy": 215, "w": 165, "h": 65, "angle": 28, "color": W}], "shake")))

    t10_shapes = [_circle(256, 280, 340, W, B, 14), _circle(256, 280, 265, W, B, 12)]
    templates.append(("10_timer", "⏱️", _make_base_tgs("10_timer", t10_shapes, [{"cx": 256, "cy": 345, "w": 150, "h": 55, "angle": -6, "color": B}], "spin_rock")))

    t11_shapes = [
        _poly([[105, 295], [100, 145], [140, 65], [155, 295]], True, W, GRAY, 8),
        _rect(128, 365, 58, 120, 22, B, W, 10),
        _circle(310, 265, 310, B, W, 10),
    ]
    templates.append(("11_knife", "🔪", _make_base_tgs("11_knife", t11_shapes, [{"cx": 310, "cy": 265, "w": 215, "h": 75, "angle": 0, "color": W}], "shake")))

    t12_shapes = [
        _poly([[140, 460], [160, 270], [220, 240], [300, 240], [360, 270], [380, 460]], True, B, W, 10),
        _circle(256, 145, 155, B, W, 10),
    ]
    templates.append(("12_agent", "🕶️", _make_base_tgs("12_agent", t12_shapes, [{"cx": 256, "cy": 145, "w": 110, "h": 45, "angle": 0, "color": W}], "bounce")))

    return templates


_TEMPLATES_RAM_CACHE: List[Tuple[str, str, Dict]] = []


def load_all_templates(force_reload: bool = False, hint_old_nick: str = "", hint_trusted: bool = True) -> List[Tuple[str, str, Dict]]:
    global _TEMPLATES_RAM_CACHE
    if _TEMPLATES_RAM_CACHE and not force_reload and not hint_old_nick:
        return _TEMPLATES_RAM_CACHE

    result = []
    files = sorted(list(TEMPLATES_DIR.glob("*.json")) + list(TEMPLATES_DIR.glob("*.tgs")))
    lottie_objs = []
    for fpath in files:
        try:
            raw = fpath.read_bytes()
            if fpath.suffix.lower() == ".tgs" or raw[:2] == b"\x1f\x8b":
                raw = gzip.decompress(raw)
            obj = json.loads(raw.decode("utf-8"))
            result.append((fpath.stem, "🔥", obj))
            lottie_objs.append(obj)
        except Exception as e:
            logging.warning(f"Ошибка чтения шаблона {fpath}: {e}")

    if result:
        analyze_and_cache_pack_signatures(lottie_objs, user_hint_old_nick=hint_old_nick, hint_trusted=hint_trusted)
        _TEMPLATES_RAM_CACHE = result
        return result

    _TEMPLATES_RAM_CACHE = get_builtin_templates()
    return _TEMPLATES_RAM_CACHE


# =====================================================================
# РЕНДЕР ПРЕВЬЮ-КОЛЛАЖЕЙ И ОДИНОЧНЫХ СТИКЕРОВ НА PILLOW
# =====================================================================
def _eval_cubic(p0, c1, c2, p3, steps=5):
    pts = []
    for s in range(1, steps + 1):
        t = s / steps
        mt = 1.0 - t
        x = (mt**3) * p0[0] + 3 * (mt**2) * t * c1[0] + 3 * mt * (t**2) * c2[0] + (t**3) * p3[0]
        y = (mt**3) * p0[1] + 3 * (mt**2) * t * c1[1] + 3 * mt * (t**2) * c2[1] + (t**3) * p3[1]
        pts.append((x, y))
    return pts


def render_lottie_preview(lottie_obj: Dict, size: int = 250) -> Image.Image:
    canvas = Image.new("RGBA", (512, 512), (24, 18, 43, 255))
    draw = ImageDraw.Draw(canvas)

    def to_rgba(c_arr):
        if not isinstance(c_arr, list) or len(c_arr) < 3:
            return (255, 255, 255, 255)
        vals = [float(x) for x in c_arr[:4]]
        if any(x > 1.05 for x in vals[:3]):
            vals[:3] = [x / 255.0 for x in vals[:3]]
        r = int(max(0, min(1, vals[0])) * 255)
        g = int(max(0, min(1, vals[1])) * 255)
        b = int(max(0, min(1, vals[2])) * 255)
        a = int(max(0, min(1, vals[3])) * 255) if len(vals) >= 4 else 255
        return (r, g, b, a)

    def render_group(items: List[Dict], tf_stack: List[Tuple[float, float, float, float, float, float, float]]):
        cur_tf = _extract_group_tr_matrix(items)
        stack = tf_stack + [cur_tf]

        fill_col, stroke_col, stroke_w = None, None, 0
        for it in items:
            if not isinstance(it, dict) or _is_item_hidden(it):
                continue
            ty = it.get("ty")
            if ty == "fl":
                fill_col = to_rgba(_eval_prop_at_rest(it.get("c"), [1, 1, 1, 1]))
            elif ty == "st":
                stroke_col = to_rgba(_eval_prop_at_rest(it.get("c"), [1, 1, 1, 1]))
                w_val = _eval_prop_at_rest(it.get("w"), 4)
                stroke_w = int(w_val[0] if isinstance(w_val, list) and w_val else (w_val if isinstance(w_val, (int, float)) else 4))

        def tf(x, y):
            for px, py, ax, ay, sx, sy, rot in reversed(stack):
                x, y = _apply_tr_point(x, y, px, py, ax, ay, sx, sy, rot)
            return (x, y)

        for it in items:
            if not isinstance(it, dict) or _is_item_hidden(it):
                continue
            ty = it.get("ty")
            if ty == "gr":
                render_group(it.get("it", []), stack)
            elif ty == "el":
                p = _eval_prop_at_rest(it.get("p"), [0, 0])
                s = _eval_prop_at_rest(it.get("s"), [100, 100])
                cx, cy = tf(p[0], p[1])
                rx, ry = s[0] / 2.0, s[1] / 2.0
                bbox = [cx - rx, cy - ry, cx + rx, cy + ry]
                if fill_col:
                    draw.ellipse(bbox, fill=fill_col)
                if stroke_col and stroke_w > 0:
                    draw.ellipse(bbox, outline=stroke_col, width=stroke_w)
            elif ty == "rc":
                p = _eval_prop_at_rest(it.get("p"), [0, 0])
                s = _eval_prop_at_rest(it.get("s"), [100, 100])
                hw, hh = s[0] / 2.0, s[1] / 2.0
                corners = [tf(p[0] - hw, p[1] - hh), tf(p[0] + hw, p[1] - hh), tf(p[0] + hw, p[1] + hh), tf(p[0] - hw, p[1] + hh)]
                if fill_col:
                    draw.polygon(corners, fill=fill_col)
                if stroke_col and stroke_w > 0:
                    draw.line(corners + [corners[0]], fill=stroke_col, width=stroke_w)
            elif ty == "sh":
                ks = _eval_prop_at_rest(it.get("ks"), {})
                if isinstance(ks, list) and ks and isinstance(ks[0], dict):
                    ks = ks[0]
                if isinstance(ks, dict) and isinstance(ks.get("v"), list):
                    v = ks["v"]
                    i_t = ks.get("i", [[0, 0]] * len(v))
                    o_t = ks.get("o", [[0, 0]] * len(v))
                    closed = ks.get("c", True)
                    if len(v) < 2:
                        continue
                    poly_pts = [tf(v[0][0], v[0][1])]
                    cnt = len(v) if closed else len(v) - 1
                    for idx in range(cnt):
                        p0 = v[idx]
                        p3 = v[(idx + 1) % len(v)]
                        o = o_t[idx] if idx < len(o_t) else [0, 0]
                        i_n = i_t[(idx + 1) % len(v)] if (idx + 1) % len(v) < len(i_t) else [0, 0]
                        c1 = (p0[0] + o[0], p0[1] + o[1])
                        c2 = (p3[0] + i_n[0], p3[1] + i_n[1])
                        for bx, by in _eval_cubic(p0, c1, c2, p3, steps=5):
                            poly_pts.append(tf(bx, by))
                    if len(poly_pts) >= 3 and fill_col:
                        if it.get("d") == 3:
                            draw.polygon(poly_pts, fill=(18, 18, 26, 255))
                        else:
                            draw.polygon(poly_pts, fill=fill_col)
                    if stroke_col and stroke_w > 0:
                        draw.line(poly_pts + ([poly_pts[0]] if closed else []), fill=stroke_col, width=stroke_w)

    asset_map = {a.get("id"): a.get("layers", []) for a in lottie_obj.get("assets", []) if isinstance(a, dict) and "id" in a}

    def render_layer_list(layers: List[Dict], base_stack: List[Tuple[float, float, float, float, float, float, float]]):
        for layer in reversed(layers):
            if not isinstance(layer, dict) or _is_item_hidden(layer):
                continue
            ks = layer.get("ks", {})
            l_tf = _extract_group_tr_matrix([{"ty": "tr", **ks}])
            stack = base_stack + [l_tf]
            if layer.get("ty") == 4:
                render_group(layer.get("shapes", []), stack)
            elif layer.get("ty") == 0 and layer.get("refId") in asset_map:
                render_layer_list(asset_map[layer["refId"]], stack)

    render_layer_list(lottie_obj.get("layers", []), [])
    return canvas.resize((size, size), Image.Resampling.LANCZOS)


def make_single_sticker_preview_png(lottie_obj: Dict) -> bytes:
    img = render_lottie_preview(lottie_obj, size=420)
    buf = io.BytesIO()
    img.save(buf, format="PNG")
    return buf.getvalue()


def make_font_selection_collage(user_text: str) -> bytes:
    all_tpls = load_all_templates()
    base_tpl = all_tpls[0][2] if all_tpls else get_builtin_templates()[0][2]
    cols, rows = 3, 2
    cell_w, cell_h = 280, 290
    img = Image.new("RGB", (cols * cell_w, rows * cell_h), (18, 12, 34))
    draw = ImageDraw.Draw(img)

    for idx, (fname, _) in enumerate(PRESET_FONTS[:6]):
        fpath = get_font_path(fname)
        mod_lottie = replace_text_in_lottie(base_tpl, user_text, fpath)
        preview = render_lottie_preview(mod_lottie, size=230)
        c = idx % cols
        r = idx // cols
        x0 = c * cell_w + (cell_w - 230) // 2
        y0 = r * cell_h + 10
        img.paste(preview, (x0, y0), preview)
        draw.text((c * cell_w + 45, r * cell_h + 248), f"{idx + 1}. {fname}", fill=(220, 220, 235))

    buf = io.BytesIO()
    img.save(buf, format="PNG")
    return buf.getvalue()


def make_6_templates_preview_collage(user_text: str, font_path: str, scale_mult: float = 1.0) -> bytes:
    all_tpls = load_all_templates()
    sample_tpls = all_tpls[:6] if len(all_tpls) <= 6 else random.sample(all_tpls, 6)
    cols, rows = 3, 2
    cell_w, cell_h = 280, 290
    img = Image.new("RGB", (cols * cell_w, rows * cell_h), (18, 12, 34))
    draw = ImageDraw.Draw(img)

    for idx, (t_name, _, tpl_obj) in enumerate(sample_tpls):
        mod_lottie = replace_text_in_lottie(tpl_obj, user_text, font_path, scale_mult=scale_mult)
        preview = render_lottie_preview(mod_lottie, size=235)
        c = idx % cols
        r = idx // cols
        x0 = c * cell_w + (cell_w - 235) // 2
        y0 = r * cell_h + 10
        img.paste(preview, (x0, y0), preview)
        draw.text((c * cell_w + 85, r * cell_h + 252), f"{t_name}.json", fill=(180, 180, 200))

    buf = io.BytesIO()
    img.save(buf, format="PNG")
    return buf.getvalue()


# =====================================================================
# МОДУЛЬ TELETHON (ДЛЯ СОЗДАНИЯ ССЫЛОК БЕЗ _by_bot И СМЕНЫ ВЛАДЕЛЬЦА)
# =====================================================================
def load_mtproto_config() -> Dict[str, Any]:
    with _DB_LOCK:
        data = _read_json_file(MTPROTO_CONFIG_FILE, {})
    return data if isinstance(data, dict) else {}


def save_mtproto_config(cfg: Dict[str, Any]):
    try:
        with _DB_LOCK:
            _atomic_write_text(MTPROTO_CONFIG_FILE, json.dumps(cfg, indent=2))
        try:
            os.chmod(MTPROTO_CONFIG_FILE, 0o600)  # внутри api_hash — не должен читаться другими
        except OSError:
            pass
    except Exception as e:
        logging.error("Не удалось сохранить настройки MTProto: %s", e)


async def is_mtproto_authorized() -> bool:
    cfg = load_mtproto_config()
    if not cfg.get("api_id") or not cfg.get("api_hash"):
        return False
    try:
        from telethon import TelegramClient
        client = TelegramClient(MTPROTO_SESSION_FILE, int(cfg["api_id"]), cfg["api_hash"])
        await client.connect()
        auth = await client.is_user_authorized()
        await client.disconnect()
        return auth
    except Exception:
        return False


async def create_pack_via_mtproto_clean_link(
    short_name: str,
    pack_title: str,
    rendered_items: List[Tuple[str, bytes]],
    sticker_type: str,
    status_msg: Message,
) -> str:
    """
    Создает стикер-пак или эмодзи-пак напрямую через MTProto User API (CreateStickerSetRequest)
    со 100% ЧИСТОЙ ССЫЛКОЙ БЕЗ '_by_bot' (например https://t.me/addstickers/baced_new_stckers)!
    """
    from telethon import TelegramClient, functions, types

    cfg = load_mtproto_config()
    client = TelegramClient(MTPROTO_SESSION_FILE, int(cfg["api_id"]), cfg["api_hash"])
    await client.connect()
    if not await client.is_user_authorized():
        await client.disconnect()
        raise RuntimeError("MTProto-сессия не авторизована.")

    try:
        sticker_inputs = []
        total = len(rendered_items)
        for idx, (emj, tgs_bytes) in enumerate(rendered_items):
            up_file = await client.upload_file(tgs_bytes, file_name=f"st_{idx}.tgs")
            media = await client(
                functions.messages.UploadMediaRequest(
                    peer=types.InputPeerSelf(),
                    media=types.InputMediaUploadedDocument(
                        file=up_file,
                        mime_type="application/x-tgsticker",
                        attributes=[types.DocumentAttributeFilename(file_name=f"st_{idx}.tgs")],
                    ),
                )
            )
            doc = media.document
            inp_doc = types.InputDocument(
                id=doc.id,
                access_hash=doc.access_hash,
                file_reference=doc.file_reference,
            )
            sticker_inputs.append(types.InputStickerSetItem(document=inp_doc, emoji=emj or "🔥"))
            if (idx + 1) % 5 == 0 or idx == total - 1:
                try:
                    await status_msg.edit_text(
                        f"🔗 <b>Выгрузка через MTProto (чистая ссылка без _by_bot):</b> {idx + 1} из {total}..."
                    )
                except Exception:
                    pass

        slug_candidate = sanitize_custom_link_slug(short_name)
        for _ in range(5):
            try:
                await client(
                    functions.stickers.CreateStickerSetRequest(
                        user_id=types.InputUserSelf(),
                        title=clean_any_bot_mentions(pack_title),
                        short_name=slug_candidate,  # БЕЗ _by_bot!
                        stickers=sticker_inputs,
                        emojis=(sticker_type == "custom_emoji"),
                    )
                )
                break
            except Exception as e:
                if "SHORT_NAME_OCCUPIED" in str(e):
                    slug_candidate = f"{slug_candidate}_{random.randint(10, 999)}"
                else:
                    raise

        url_type = "addemoji" if sticker_type == "custom_emoji" else "addstickers"
        return f"https://t.me/{url_type}/{slug_candidate}"
    finally:
        await client.disconnect()


# =====================================================================
# ВЫГРУЗКА ПАКА И ТОЧЕЧНАЯ ЗАМЕНА 1 СТИКЕРА В ПАКЕ
# =====================================================================
def make_input_sticker(tgs_bytes: bytes, emoji: str = "🔥") -> InputSticker:
    file = BufferedInputFile(tgs_bytes, filename="sticker.tgs")
    fields = getattr(InputSticker, "model_fields", {})
    if "format" in fields:
        return InputSticker(sticker=file, emoji_list=[emoji], format="animated")
    return InputSticker(sticker=file, emoji_list=[emoji])


async def replace_single_sticker_in_telegram_pack(
    bot: Bot,
    owner_id: int,
    pack_name: str,
    sticker_index: int,
    old_file_id: str,
    new_tgs_bytes: bytes,
    emoji: str = "🔥",
):
    """Заменяет 1 конкретный стикер в существующем паке на его же позиции."""
    inp = make_input_sticker(new_tgs_bytes, emoji)
    # 1. Добавляем новый исправленный стикер в набор
    await bot.add_sticker_to_set(user_id=owner_id, name=pack_name, sticker=inp)
    # 2. Получаем обновленный список стикеров и ставим новый стикер на место старого
    updated_set = await bot.get_sticker_set(name=pack_name)
    new_sticker_id = updated_set.stickers[-1].file_id
    try:
        await bot.set_sticker_position_in_set(sticker=new_sticker_id, position=sticker_index)
    except Exception:
        pass
    # 3. Удаляем старый плохо получившийся стикер
    try:
        await bot.delete_sticker_from_set(sticker=old_file_id)
    except Exception:
        pass


async def overwrite_existing_pack(
    bot: Bot,
    owner_id: int,
    pack_name: str,
    pack_title: str,
    rendered_items: List[Tuple[str, bytes]],
    sticker_type: str,
    status_msg: Message,
    user_text: str = "",
    font_path: str = "",
) -> str:
    existing_set = await bot.get_sticker_set(name=pack_name)
    old_file_ids = [st.file_id for st in existing_set.stickers]

    clean_title = clean_any_bot_mentions(pack_title)
    try:
        await bot.set_sticker_set_title(name=pack_name, title=clean_title)
    except Exception:
        pass

    total = len(rendered_items)
    first_emj, first_tgs = rendered_items[0]
    while True:
        try:
            await bot.add_sticker_to_set(
                user_id=owner_id, name=pack_name, sticker=make_input_sticker(first_tgs, first_emj)
            )
            break
        except TelegramRetryAfter as e:
            await asyncio.sleep(e.retry_after + 1)

    for old_id in old_file_ids:
        try:
            await bot.delete_sticker_from_set(sticker=old_id)
        except Exception:
            pass

    failed: List[Tuple[int, str]] = []
    for idx in range(1, total):
        emj, tgs_bytes = rendered_items[idx]
        for _ in range(5):
            try:
                await bot.add_sticker_to_set(
                    user_id=owner_id,
                    name=pack_name,
                    sticker=make_input_sticker(tgs_bytes, emj),
                )
                break
            except TelegramRetryAfter as e:
                await asyncio.sleep(e.retry_after + 0.5)
            except Exception as ex:
                logging.warning(f"Пропуск стикера {idx + 1}: {ex}")
                failed.append((idx + 1, str(ex)))
                break
        else:
            failed.append((idx + 1, "лимит запросов Telegram (flood control)"))
        if (idx + 1) % 5 == 0 or idx == total - 1:
            try:
                await status_msg.edit_text(
                    f"🔄 <b>Обновление пака:</b> {idx + 1} из {total}..."
                )
            except Exception:
                pass

    register_user_pack(owner_id, sticker_type, pack_name, user_text, font_path)
    if failed:
        await _report_failed_stickers(status_msg, failed, total)
    url_type = "addemoji" if sticker_type == "custom_emoji" else "addstickers"
    return f"https://t.me/{url_type}/{pack_name}"


async def _report_failed_stickers(status_msg: Message, failed: List[Tuple[int, str]], total: int):
    """Раньше такие ошибки терялись в логе, а бот писал «Готово». Теперь пользователь видит, что и почему не добавилось."""
    nums = ", ".join(f"№{n}" for n, _ in failed[:25]) + (" …" if len(failed) > 25 else "")
    reason = failed[0][1][:200]
    try:
        await status_msg.answer(
            f"⚠️ Не добавлено стикеров: <b>{len(failed)}</b> из {total} ({nums}).\n"
            f"Первая причина: <code>{reason}</code>"
        )
    except Exception:
        pass


async def wait_flood_with_countdown(status_msg: Message, wait_seconds: int):
    rem = wait_seconds + 2
    while rem > 0:
        try:
            await status_msg.edit_text(
                f"⏳ <b>Ожидание лимита Telegram на создание новой ссылки: осталось {rem} сек.</b>\n"
                f"🤖 Бот автоматически продолжит сборку, как только таймер истечет."
            )
        except Exception:
            pass
        step = min(10, rem)
        await asyncio.sleep(step)
        rem -= step


async def build_and_upload_pack_safe(
    bot: Bot,
    owner_id: int,
    fallback_user_id: int,
    user_text: str,
    font_path: str,
    pack_title: str,
    custom_slug: str,
    sticker_type: str,
    status_msg: Message,
    scale_mult: float = 1.0,
    force_overwrite_pack: Optional[str] = None,
    use_mtproto_clean_link: bool = False,
) -> Tuple[str, int]:
    """Возвращает (url_ссылка_на_пак, фактический_owner_id)."""
    clean_title = clean_any_bot_mentions(pack_title)
    templates = await asyncio.to_thread(load_all_templates)
    pack_limit = PACK_LIMITS.get(sticker_type, 120)
    pack_kind_ru = "эмодзи-пак" if sticker_type == "custom_emoji" else "стикер-пак"
    if len(templates) > pack_limit:
        # рендерим только то, что поместится: лишнее Telegram всё равно не примет
        try:
            await status_msg.answer(
                f"ℹ️ В {pack_kind_ru} помещается максимум <b>{pack_limit}</b>, а шаблонов <b>{len(templates)}</b> — "
                f"беру первые {pack_limit}."
            )
        except Exception:
            pass
        templates = templates[:pack_limit]
    total = len(templates)

    not_found_idx: List[int] = []

    def render_all_sync() -> List[Tuple[str, bytes]]:
        out = []
        for i, (_, emj, tpl) in enumerate(templates):
            rep_info: Dict[str, Any] = {}
            mod = replace_text_in_lottie(tpl, user_text, font_path, scale_mult=scale_mult, report=rep_info)
            if rep_info.get("mode") == "none":
                not_found_idx.append(i + 1)
            tgs = lottie_to_tgs_bytes(mod)
            out.append((emj, tgs))
        return out

    rendered_items = await asyncio.to_thread(render_all_sync)
    oversize_idx = [i + 1 for i, (_, b) in enumerate(rendered_items) if len(b) > TGS_MAX_BYTES]
    if oversize_idx:
        try:
            await status_msg.answer(
                "⚠️ Стикеры №" + ", ".join(map(str, oversize_idx[:30])) +
                f" весят больше {TGS_MAX_BYTES // 1024} КБ — Telegram их отклонит. Попробуй более короткий ник или другой шрифт."
            )
        except Exception:
            pass
    if not_found_idx:
        try:
            await status_msg.answer(
                "⚠️ В стикерах №" + ", ".join(map(str, not_found_idx[:30])) +
                " не удалось найти старый ник — они добавлены без замены. "
                "Исправь их через «Редактор 1 стикера»."
            )
        except Exception:
            pass

    # 1. Если включен MTProto-режим чистой ссылки БЕЗ _by_bot
    if use_mtproto_clean_link and await is_mtproto_authorized():
        url = await create_pack_via_mtproto_clean_link(
            custom_slug, clean_title, rendered_items, sticker_type, status_msg
        )
        return url, owner_id

    # 2. Если выбран режим перезаписи существующего пака
    if force_overwrite_pack:
        url = await overwrite_existing_pack(
            bot, owner_id, force_overwrite_pack, clean_title, rendered_items, sticker_type, status_msg, user_text, font_path
        )
        return url, owner_id

    me = await bot.get_me()
    bot_username = me.username
    clean_slug = sanitize_custom_link_slug(custom_slug)
    pack_name = f"{clean_slug}_by_{bot_username}"

    for _ in range(5):
        try:
            await bot.get_sticker_set(name=pack_name)
            pack_name = f"{clean_slug}_{random.randint(10, 999)}_by_{bot_username}"
        except Exception:
            break

    first_emj, first_tgs = rendered_items[0]
    first_inp = [make_input_sticker(first_tgs, first_emj)]
    active_owner_id = owner_id

    while True:
        kwargs = {
            "user_id": active_owner_id,
            "name": pack_name,
            "title": clean_title,
            "stickers": first_inp,
            "sticker_type": sticker_type,
        }
        try:
            try:
                await bot.create_new_sticker_set(**kwargs)
            except TypeError:
                kwargs["sticker_format"] = "animated"
                await bot.create_new_sticker_set(**kwargs)
            break
        except TelegramRetryAfter as e:
            saved_packs = get_saved_user_packs(active_owner_id, sticker_type)
            if saved_packs:
                url = await overwrite_existing_pack(
                    bot, active_owner_id, saved_packs[0], clean_title, rendered_items, sticker_type, status_msg, user_text, font_path
                )
                return url, active_owner_id
            await wait_flood_with_countdown(status_msg, e.retry_after)
        except TelegramBadRequest as e:
            err = str(e).lower()
            if "sticker_format" in err:
                kwargs["sticker_format"] = "animated"
                await bot.create_new_sticker_set(**kwargs)
                break
            elif "occupied" in err:
                pack_name = f"{clean_slug}_{random.randint(100, 9999)}_by_{bot_username}"
            elif ("peer_id_invalid" in err or "user not found" in err) and active_owner_id != fallback_user_id:
                # Если указанный по TG ID владелец ни разу не запускал бота — переключаем на создателя с уведомлением
                active_owner_id = fallback_user_id
            else:
                raise

    register_user_pack(active_owner_id, sticker_type, pack_name, user_text, font_path)

    failed: List[Tuple[int, str]] = []
    for idx in range(1, total):
        emj, tgs_bytes = rendered_items[idx]
        full = False
        for _ in range(5):
            try:
                await bot.add_sticker_to_set(
                    user_id=active_owner_id,
                    name=pack_name,
                    sticker=make_input_sticker(tgs_bytes, emj),
                )
                break
            except TelegramRetryAfter as e:
                await asyncio.sleep(e.retry_after + 0.5)
            except Exception as ex:
                logging.warning(f"Пропуск стикера {idx + 1}: {ex}")
                failed.append((idx + 1, str(ex)))
                full = "too_much" in str(ex).lower() or "too many" in str(ex).lower()
                break
        else:
            failed.append((idx + 1, "лимит запросов Telegram (flood control)"))
        if full:  # набор заполнен — остальные попытки бессмысленны
            failed.extend((j + 1, "набор заполнен") for j in range(idx + 1, total))
            break

        if (idx + 1) % 4 == 0 or idx == total - 1:
            try:
                await status_msg.edit_text(
                    f"⚡ <b>Выгрузка в Telegram:</b> {idx + 1} из {total}..."
                )
            except Exception:
                pass
        await asyncio.sleep(0.12)

    if failed:
        await _report_failed_stickers(status_msg, failed, total)

    url_type = "addemoji" if sticker_type == "custom_emoji" else "addstickers"
    return f"https://t.me/{url_type}/{pack_name}", active_owner_id


# =====================================================================
# СОСТОЯНИЯ FSM И КЛАВИАТУРЫ
# =====================================================================
class PackStates(StatesGroup):
    waiting_text = State()
    waiting_font = State()
    confirming_preview = State()
    choosing_options = State()
    entering_custom_title = State()
    entering_custom_link = State()
    entering_owner_id = State()
    entering_old_nick = State()
    entering_overwrite_pack = State()
    importing_templates = State()
    cloning_clean_pack = State()
    renaming_existing_pack = State()
    # Интерактивное исправление 1 плохого стикера из пака
    waiting_bad_sticker = State()
    editing_single_sticker = State()
    entering_single_sticker_text = State()
    # Авторизация MTProto для ссылок без _by_bot
    mtproto_api_id = State()
    mtproto_api_hash = State()
    mtproto_phone = State()
    mtproto_code = State()


def kb_main_menu() -> InlineKeyboardMarkup:
    cnt = len(load_all_templates())
    _, old_nick = load_cached_pack_signatures()
    nick_label = f" ({old_nick})" if old_nick else ""
    b = InlineKeyboardBuilder()
    b.row(InlineKeyboardButton(text=f"✨ 1. Создать пак со СВОИМ ником ({cnt} шабл.)", callback_data="start_create"))
    b.row(InlineKeyboardButton(text="🛠 2. Переделать 1 плохой стикер в паке", callback_data="fix_single_sticker"))
    b.row(InlineKeyboardButton(text=f"🔍 3. Определить / Задать старый ник{nick_label}", callback_data="set_old_nick_menu"))
    b.row(InlineKeyboardButton(text="📥 4. Импорт шаблонов из чужого пака", callback_data="import_tpl"))
    b.row(InlineKeyboardButton(text="👤 5. Привязать владельца пака по TG ID", callback_data="bind_owner_menu"))
    b.row(InlineKeyboardButton(text="🔗 6. Ссылки БЕЗ _by_bot (Настройка MTProto)", callback_data="mtproto_menu"))
    b.row(InlineKeyboardButton(text="✏️ 7. Переименовать готовый пак", callback_data="rename_existing"))
    if list(TEMPLATES_DIR.glob("*")):
        b.row(InlineKeyboardButton(text="🗑 Сбросить шаблоны к 12 стандартным", callback_data="reset_templates"))
    return b.as_markup()


def kb_fonts() -> InlineKeyboardMarkup:
    b = InlineKeyboardBuilder()
    for idx, (fname, _) in enumerate(PRESET_FONTS[:6]):
        b.button(text=f"{idx + 1}. {fname}", callback_data=f"font:{fname}")
    b.adjust(2)
    b.row(InlineKeyboardButton(text="🔙 В главное меню", callback_data="back_home"))
    return b.as_markup()


def kb_confirm_font(scale_mult: float = 1.0) -> InlineKeyboardMarkup:
    pct = int(round(scale_mult * 100))
    b = InlineKeyboardBuilder()
    b.row(InlineKeyboardButton(text="✅ Подтвердить шрифт и размер", callback_data="confirm_font"))
    b.row(
        InlineKeyboardButton(text="➖ Размер -10%", callback_data="preview_scale:down"),
        InlineKeyboardButton(text=f"📏 {pct}%", callback_data="preview_scale:reset"),
        InlineKeyboardButton(text="➕ Размер +10%", callback_data="preview_scale:up"),
    )
    b.row(InlineKeyboardButton(text="🎲 Показать еще 6 шаблонов", callback_data="reroll_preview"))
    b.row(InlineKeyboardButton(text="🔄 Выбрать другой шрифт", callback_data="change_font"))
    return b.as_markup()


def kb_pack_options(data: Dict[str, Any], default_user_id: int, mtproto_ready: bool = False) -> InlineKeyboardMarkup:
    user_text = data.get("user_text", "TEXT")
    title_style = data.get("title_style", "gothic")
    custom_title = data.get("custom_title")
    custom_slug = data.get("custom_slug") or sanitize_custom_link_slug(user_text)
    overwrite_pack = data.get("overwrite_pack")
    owner_id = data.get("owner_id") or default_user_id
    use_mtproto = data.get("use_mtproto", False) and mtproto_ready

    display_title = custom_title if custom_title else stylize_pack_title(user_text, title_style)

    b = InlineKeyboardBuilder()
    b.row(InlineKeyboardButton(text=f"🎨 Стиль заголовка: {display_title}", callback_data="cycle_title_style"))
    b.row(
        InlineKeyboardButton(text="✏️ Свое название пака", callback_data="set_custom_title"),
        InlineKeyboardButton(text=f"🔗 Своя ссылка ({custom_slug})", callback_data="set_custom_link"),
    )
    b.row(
        InlineKeyboardButton(
            text=f"👤 Владелец пака (TG ID): {owner_id}",
            callback_data="set_owner_id",
        )
    )
    if mtproto_ready:
        mode_lbl = "✅ Ссылка БЕЗ _by_bot (MTProto ВКЛ)" if use_mtproto else "🔗 Ссылка с _by_bot (Нажми для чистой)"
        b.row(InlineKeyboardButton(text=mode_lbl, callback_data="toggle_mtproto_mode"))

    if overwrite_pack:
        b.row(
            InlineKeyboardButton(
                text=f"✅ Перезапись: {overwrite_pack[:18]}... (Отключить)",
                callback_data="clear_overwrite_pack",
            )
        )
    else:
        b.row(
            InlineKeyboardButton(
                text="🔄 Перезаписать прошлый пак (Обход лимита 300с)",
                callback_data="set_overwrite_pack",
            )
        )
    b.row(InlineKeyboardButton(text="💎 Сгенерировать Эмодзи-пак", callback_data="gen:custom_emoji"))
    b.row(InlineKeyboardButton(text="🎭 Сгенерировать Стикер-пак", callback_data="gen:regular"))
    b.row(InlineKeyboardButton(text="🔥 Сгенерировать ОБА сразу", callback_data="gen:both"))
    b.row(InlineKeyboardButton(text="🔙 В меню", callback_data="back_home"))
    return b.as_markup()


def kb_single_sticker_editor(data: Dict[str, Any]) -> InlineKeyboardMarkup:
    cand_idx = data.get("fix_cand_idx", 0)
    cand_total = max(1, data.get("fix_cand_total", 1))
    scale_pct = int(round(data.get("fix_scale", 1.0) * 100))

    b = InlineKeyboardBuilder()
    b.row(
        InlineKeyboardButton(
            text=f"🎯 Слой для замены: #{cand_idx + 1} из {cand_total} (Переключить)",
            callback_data="sfix:next_cand",
        )
    )
    b.row(
        InlineKeyboardButton(text="➖ Меньше", callback_data="sfix:scale_down"),
        InlineKeyboardButton(text=f"📏 {scale_pct}%", callback_data="sfix:reset"),
        InlineKeyboardButton(text="➕ Больше", callback_data="sfix:scale_up"),
    )
    b.row(
        InlineKeyboardButton(text="⬅️", callback_data="sfix:left"),
        InlineKeyboardButton(text="⬆️", callback_data="sfix:up"),
        InlineKeyboardButton(text="⬇️", callback_data="sfix:down"),
        InlineKeyboardButton(text="➡️", callback_data="sfix:right"),
    )
    b.row(
        InlineKeyboardButton(text="↺ -10°", callback_data="sfix:rot_l"),
        InlineKeyboardButton(text="🎨 Цвет текста", callback_data="sfix:color"),
        InlineKeyboardButton(text="↻ +10°", callback_data="sfix:rot_r"),
    )
    b.row(
        InlineKeyboardButton(text="📝 Изменить текст/шрифт", callback_data="sfix:change_text"),
    )
    b.row(
        InlineKeyboardButton(text="✅ Заменить этот стикер в паке!", callback_data="sfix:apply_to_pack"),
    )
    b.row(InlineKeyboardButton(text="🔙 В главное меню", callback_data="back_home"))
    return b.as_markup()


# =====================================================================
# ОБРАБОТЧИКИ БОТА
# =====================================================================
router = Router()


_UPDATE_USER_SOURCES = (
    "message", "edited_message", "callback_query", "inline_query", "chosen_inline_result",
    "my_chat_member", "chat_member", "chat_join_request", "pre_checkout_query", "shipping_query",
)
_IGNORED_LOGGED: Set[int] = set()


def _extract_event_user(event: Any, data: Dict[str, Any]):
    user = data.get("event_from_user")
    if user is not None:
        return user
    for attr in _UPDATE_USER_SOURCES:
        obj = getattr(event, attr, None)
        u = getattr(obj, "from_user", None) if obj is not None else None
        if u is not None:
            return u
    return getattr(event, "from_user", None)


class AdminOnlyMiddleware(BaseMiddleware):
    """
    Пропускает апдейты только от админов. Всем остальным бот НЕ отвечает вообще (тихо игнорирует).
    Стоит на уровне Update, поэтому закрывает сообщения, кнопки, inline и любые другие события.
    """

    async def __call__(self, handler, event, data):
        user = _extract_event_user(event, data)
        if user is not None and is_admin(user.id):
            return await handler(event, data)
        uid = getattr(user, "id", None)
        if uid not in _IGNORED_LOGGED:  # один раз на пользователя, чтобы не засорять лог
            _IGNORED_LOGGED.add(uid)
            logging.info("Игнорирую не-админа: id=%s username=%s", uid, getattr(user, "username", None))
        return None


GLOBAL_DEFAULT_OWNER_ID: Dict[int, int] = {}


# =====================================================================
# УПРАВЛЕНИЕ АДМИНАМИ (ТОЛЬКО ГЛАВНЫЙ АДМИН). Регистрируются первыми, чтобы работать в любом состоянии диалога.
# =====================================================================
def _parse_admin_id_arg(message: Message) -> Optional[int]:
    parts = (message.text or "").split()
    if len(parts) >= 2 and parts[1].isdigit() and 0 < int(parts[1]) < 2 ** 53:
        return int(parts[1])
    return None


def _admins_report() -> str:
    lines = [f"👑 Главный админ: <code>{OWNER_ID}</code>"]
    if ENV_ADMIN_IDS:
        lines.append("🔒 Из переменной ADMIN_IDS: " + ", ".join(f"<code>{i}</code>" for i in sorted(ENV_ADMIN_IDS)))
    if RUNTIME_ADMIN_IDS:
        lines.append("👤 Выданы командой: " + ", ".join(f"<code>{i}</code>" for i in sorted(RUNTIME_ADMIN_IDS)))
    if len(lines) == 1:
        lines.append("Других админов нет.")
    lines.append("\n➕ <code>/addadmin 123456789</code> — выдать админку\n➖ <code>/deladmin 123456789</code> — забрать\n"
                 "ℹ️ Свой числовой ID человек может узнать у бота @userinfobot.")
    return "\n".join(lines)


@router.message(Command("admins"))
async def cmd_admins(message: Message):
    if not is_owner(message.from_user.id):
        return await message.answer("⛔ Список админов и выдача прав доступны только главному админу.")
    await message.answer(_admins_report())


@router.message(Command("addadmin"))
async def cmd_add_admin(message: Message, bot: Bot):
    if not is_owner(message.from_user.id):
        return await message.answer("⛔ Выдавать админку может только главный админ.")
    new_id = _parse_admin_id_arg(message)
    if new_id is None:
        return await message.answer("Укажи числовой Telegram ID: <code>/addadmin 123456789</code>")
    if not add_runtime_admin(new_id):
        return await message.answer(f"ℹ️ <code>{new_id}</code> уже админ.")
    note = ""
    try:
        await bot.send_message(new_id, "✅ Тебе выдан доступ к боту. Нажми /start")
    except Exception:
        note = "\n(Уведомить не получилось — он ещё не запускал бота. Пусть откроет бота и нажмёт /start.)"
    await message.answer(f"✅ Админка выдана: <code>{new_id}</code>{note}")


@router.message(Command("deladmin"))
async def cmd_del_admin(message: Message):
    if not is_owner(message.from_user.id):
        return await message.answer("⛔ Забирать админку может только главный админ.")
    target = _parse_admin_id_arg(message)
    if target is None:
        return await message.answer("Укажи числовой Telegram ID: <code>/deladmin 123456789</code>")
    if is_owner(target):
        return await message.answer("⛔ Главного админа убрать нельзя.")
    if target in ENV_ADMIN_IDS and target not in RUNTIME_ADMIN_IDS:
        return await message.answer("ℹ️ Этот админ задан переменной ADMIN_IDS — убери его оттуда в настройках хостинга.")
    if not remove_runtime_admin(target):
        return await message.answer(f"ℹ️ <code>{target}</code> не был админом.")
    await message.answer(f"✅ Админка отозвана: <code>{target}</code>")


@router.message(CommandStart())
async def cmd_start(message: Message, state: FSMContext):
    await state.clear()
    cnt = len(load_all_templates())
    sigs, old_nick = load_cached_pack_signatures()
    nick_info = f"<code>{old_nick}</code>" if old_nick else "Авто-поиск"
    owner_bound = GLOBAL_DEFAULT_OWNER_ID.get(message.from_user.id, message.from_user.id)
    text = (
        "⚡ <b>Профессиональный генератор и редактор Эмодзи / Стикеров (.TGS)</b>\n\n"
        f"📦 Шаблонов в базе: <b>{cnt} шт.</b>\n"
        f"🔍 Старый ник в шаблонах: <b>{nick_info}</b> (сигнатур: {len(sigs)})\n"
        f"👤 ID владельца создаваемых паков: <code>{owner_bound}</code>\n\n"
        "✅ <b>Точечная замена только старого ника</b> (глаза, руки, шляпы и полоски больше не затрагиваются!)\n"
        "✅ <b>Редактор 1 плохого стикера</b> (можно прислать любой стикер из пака и переделать именно его)\n"
        "✅ <b>Привязка пака по Telegram ID</b> + кастомные названия и ссылки\n\n"
        "Выбери нужное действие ниже или просто отправь стикер в чат:"
    )
    if is_owner(message.from_user.id):
        text += "\n\n👑 <i>Ты главный админ: /admins — управление доступом</i>"
    await message.answer(text, reply_markup=kb_main_menu())


@router.callback_query(F.data == "back_home")
async def cb_back_home(call: CallbackQuery, state: FSMContext):
    await state.clear()
    cnt = len(load_all_templates())
    _, old_nick = load_cached_pack_signatures()
    await call.message.answer(
        f"🏠 <b>Главное меню</b> (шаблонов: {cnt} шт. | старый ник: <code>{old_nick or 'Авто'}</code>)",
        reply_markup=kb_main_menu(),
    )
    await call.answer()


# =====================================================================
# ОПРЕДЕЛЕНИЕ И РУЧНОЙ ВВОД СТАРОГО НИКА В ПАКЕ
# =====================================================================
@router.callback_query(F.data == "set_old_nick_menu")
async def cb_set_old_nick_menu(call: CallbackQuery, state: FSMContext):
    await state.set_state(PackStates.entering_old_nick)
    sigs, old_nick = load_cached_pack_signatures()
    min_c, max_c = expected_contour_range_for_nick(old_nick) if old_nick else (4, 45)
    await call.message.answer(
        "🔍 <b>Определение чужого ника в стикер-паке</b>\n\n"
        f"Сейчас бот ищет старый ник: <b><code>{old_nick or 'Авто-сигнатура'}</code></b> "
        f"(ожидаемо контуров: {min_c}–{max_c}, сигнатур в кэше: {len(sigs)}).\n\n"
        "📝 <b>Напиши сюда старый никнейм, который сейчас написан в исходном стикер-паке</b> "
        "(например: <code>InterFacer</code> или <code>TEXT</code>):\n"
        "<i>Бот мгновенно пересчитает точное число букв и контуров под этот ник и никогда не перепутает его с руками, глазами или полосками!</i>"
    )
    await call.answer()


@router.message(PackStates.entering_old_nick, F.text)
async def on_old_nick_entered(message: Message, state: FSMContext):
    old_nick = message.text.strip()[:25]
    wait = await message.answer(f"⏳ Пересканирую все шаблоны под старый ник <code>{old_nick}</code>...")
    await asyncio.to_thread(load_all_templates, True, old_nick)
    sigs, det_nick = load_cached_pack_signatures()
    min_c, max_c = expected_contour_range_for_nick(det_nick)
    await state.clear()
    await wait.edit_text(
        f"✅ <b>Старый ник успешно зафиксирован:</b> <code>{det_nick}</code>!\n"
        f"📐 Ожидаемый диапазон контуров: <b>{min_c}–{max_c}</b> (точных сигнатур: {len(sigs)}).\n\n"
        "Теперь мелкие детали рисунка (глаза, пальцы, шляпы) гарантированно игнорируются!",
        reply_markup=kb_main_menu(),
    )


# =====================================================================
# ПРИВЯЗКА ВЛАДЕЛЬЦА ПАКА ПО TELEGRAM ID
# =====================================================================
@router.callback_query(F.data == "bind_owner_menu")
async def cb_bind_owner_menu(call: CallbackQuery, state: FSMContext):
    await state.update_data(return_to_options=False)
    await state.set_state(PackStates.entering_owner_id)
    cur_owner = GLOBAL_DEFAULT_OWNER_ID.get(call.from_user.id, call.from_user.id)
    await call.message.answer(
        "👤 <b>Привязка стикер-пака по Telegram ID владельца</b>\n\n"
        f"Твой собственный ID: <code>{call.from_user.id}</code>\n"
        f"Текущий привязанный ID владельца: <code>{cur_owner}</code>\n\n"
        "👉 <b>Отправь числовой Telegram ID пользователя</b> (например: <code>123456789</code>) ИЛИ "
        "<b>перешли сюда любое сообщение от этого человека</b>, чтобы создаваемые паки привязывались к нему как к владельцу!\n"
        "<i>(Важно: этот пользователь должен хотя бы 1 раз нажать /start в этом боте, чтобы Telegram API разрешил передать ему владение паком).</i>"
    )
    await call.answer()


@router.callback_query(PackStates.choosing_options, F.data == "set_owner_id")
async def cb_set_owner_id_from_options(call: CallbackQuery, state: FSMContext):
    await state.update_data(return_to_options=True)
    await state.set_state(PackStates.entering_owner_id)
    await call.message.answer(
        "👤 <b>Введите Telegram ID будущего владельца этого пака</b> (числом) или перешлите сообщение от него:"
    )
    await call.answer()


@router.message(PackStates.entering_owner_id)
async def on_owner_id_entered(message: Message, state: FSMContext):
    target_id = None
    if message.forward_from:
        target_id = message.forward_from.id
    elif message.text and message.text.strip().isdigit():
        target_id = int(message.text.strip())

    if not target_id:
        return await message.answer("⚠️ Введи корректный числовой Telegram ID (например: <code>987654321</code>) или перешли сообщение.")

    GLOBAL_DEFAULT_OWNER_ID[message.from_user.id] = target_id
    await state.update_data(owner_id=target_id)
    data = await state.get_data()

    if data.get("return_to_options"):
        await state.set_state(PackStates.choosing_options)
        await show_pack_options_message(message, state, message.from_user.id)
    else:
        await state.clear()
        await message.answer(
            f"✅ <b>Владелец паков успешно привязан!</b>\n"
            f"Теперь все новые паки будут создаваться на владельца с TG ID: <code>{target_id}</code>.",
            reply_markup=kb_main_menu(),
        )


# =====================================================================
# ИНТЕРАКТИВНЫЙ РЕДАКТОР 1 ПЛОХО ПОЛУЧИВШЕГОСЯ СТИКЕРА ИЗ ПАКА
# =====================================================================
@router.callback_query(F.data == "fix_single_sticker")
async def cb_fix_single_sticker(call: CallbackQuery, state: FSMContext):
    await state.set_state(PackStates.waiting_bad_sticker)
    await call.message.answer(
        "🛠 <b>Точечная переделка 1 плохого стикера из пака</b>\n\n"
        "Просто <b>отправь мне сюда тот стикер из твоего пака, который плохо получился</b>!\n\n"
        "Бот найдет его исходный шаблон, покажет все слои внутри него и позволит кнопками выбрать нужный слой, "
        "подвинуть ник, изменить размер/угол и заменить именно этот стикер в твоем паке!"
    )
    await call.answer()


async def start_single_sticker_editor(message: Message, state: FSMContext, bot: Bot, sticker_obj):
    set_name = sticker_obj.set_name
    if not set_name:
        return await message.answer("⚠️ У этого стикера нет привязки к стикер-паку.")

    wait = await message.answer("🔍 Ищу этот стикер в наборе и загружаю исходный шаблон...")
    st_set = await bot.get_sticker_set(name=set_name)

    # Находим точный индекс этого стикера в наборе
    sticker_idx = 0
    old_file_id = sticker_obj.file_id
    for idx, st in enumerate(st_set.stickers):
        if st.file_unique_id == sticker_obj.file_unique_id or st.file_id == sticker_obj.file_id:
            sticker_idx = idx
            old_file_id = st.file_id
            break

    # Берем чистый исходный шаблон этого стикера по индексу (если есть в базе) или скачиваем сам стикер
    all_tpls = await asyncio.to_thread(load_all_templates)
    if sticker_idx < len(all_tpls):
        base_lottie = copy.deepcopy(all_tpls[sticker_idx][2])
    else:
        buf = io.BytesIO()
        await bot.download(sticker_obj.file_id, destination=buf)
        raw = buf.getvalue()
        if raw[:2] == b"\x1f\x8b":
            raw = gzip.decompress(raw)
        base_lottie = json.loads(raw.decode("utf-8"))

    meta = get_pack_meta(set_name)
    data = await state.get_data()
    user_text = data.get("user_text") or meta.get("user_text") or clean_any_bot_mentions(st_set.title) or "BACED"
    font_path = data.get("font_path") or meta.get("font_path") or get_font_path(PRESET_FONTS[3][0])
    owner_id = meta.get("owner_id") or GLOBAL_DEFAULT_OWNER_ID.get(message.from_user.id, message.from_user.id)

    cands = await asyncio.to_thread(find_all_text_candidates_in_lottie, base_lottie)

    await state.update_data(
        fix_pack_name=set_name,
        fix_sticker_idx=sticker_idx,
        fix_old_file_id=old_file_id,
        fix_emoji=sticker_obj.emoji or "🔥",
        fix_base_lottie=base_lottie,
        fix_user_text=user_text,
        fix_font_path=font_path,
        fix_owner_id=owner_id,
        fix_cand_idx=0,
        fix_cand_total=len(cands) + 1,
        fix_scale=1.0,
        fix_dx=0.0,
        fix_dy=0.0,
        fix_angle=0.0,
        fix_color_idx=0,
    )
    await state.set_state(PackStates.editing_single_sticker)
    await wait.delete()
    await render_and_send_single_editor(message, state, is_new_msg=True)


COLOR_PRESETS = [
    ("Авто (как в шаблоне)", None),
    ("⚪ Белый", [1.0, 1.0, 1.0, 1.0]),
    ("⚫ Черный", [0.05, 0.05, 0.06, 1.0]),
    ("🟡 Золотой", [1.0, 0.84, 0.15, 1.0]),
    ("🔴 Красный", [0.95, 0.18, 0.18, 1.0]),
]


async def render_and_send_single_editor(target_msg: Message, state: FSMContext, is_new_msg: bool = False):
    data = await state.get_data()
    base_lottie = data["fix_base_lottie"]
    user_text = data["fix_user_text"]
    font_path = data["fix_font_path"]
    cand_idx = data.get("fix_cand_idx", 0)
    cand_total = data.get("fix_cand_total", 1)
    scale = data.get("fix_scale", 1.0)
    dx = data.get("fix_dx", 0.0)
    dy = data.get("fix_dy", 0.0)
    ang = data.get("fix_angle", 0.0)
    col_idx = data.get("fix_color_idx", 0)
    col_name, col_val = COLOR_PRESETS[col_idx % len(COLOR_PRESETS)]

    mod_lottie = await asyncio.to_thread(
        replace_text_in_lottie,
        base_lottie,
        user_text,
        font_path,
        cand_idx,
        scale,
        dx,
        dy,
        ang,
        col_val,
    )
    png_bytes = await asyncio.to_thread(make_single_sticker_preview_png, mod_lottie)

    caption = (
        f"🛠 <b>Редактор стикера #{data['fix_sticker_idx'] + 1}</b> (Пак: <code>{data['fix_pack_name']}</code>)\n\n"
        f"✨ Текст: <code>{user_text}</code>\n"
        f"🎯 Слой для замены: <b>{'авто (все копии ника)' if cand_idx == 0 else f'вручную #{cand_idx} из {cand_total - 1}'}</b>\n"
        f"📏 Масштаб: <b>{int(round(scale * 100))}%</b> | Сдвиг: <b>({int(dx)}, {int(dy)})</b> | Угол: <b>{int(ang)}°</b>\n"
        f"🎨 Цвет: <b>{col_name}</b>\n\n"
        "💡 <i>Если ник встал не туда — нажми <b>«🎯 Слой для замены»</b>! Когда превью выглядит идеально — жми <b>«✅ Заменить этот стикер в паке!»</b></i>"
    )
    kb = kb_single_sticker_editor(data)
    photo_file = BufferedInputFile(png_bytes, filename="single_preview.png")

    if is_new_msg:
        await target_msg.answer_photo(photo_file, caption=caption, reply_markup=kb)
    else:
        try:
            from aiogram.types import InputMediaPhoto
            await target_msg.edit_media(
                media=InputMediaPhoto(media=photo_file, caption=caption, parse_mode=ParseMode.HTML),
                reply_markup=kb,
            )
        except Exception:
            await target_msg.answer_photo(photo_file, caption=caption, reply_markup=kb)


@router.message(PackStates.waiting_bad_sticker, F.sticker)
async def on_bad_sticker_received(message: Message, state: FSMContext, bot: Bot):
    await start_single_sticker_editor(message, state, bot, message.sticker)


@router.callback_query(PackStates.editing_single_sticker, F.data.startswith("sfix:"))
async def on_single_sticker_action(call: CallbackQuery, state: FSMContext, bot: Bot):
    act = call.data.split(":", 1)[1]
    data = await state.get_data()

    if act == "next_cand":
        tot = max(1, data.get("fix_cand_total", 1))
        await state.update_data(fix_cand_idx=(data.get("fix_cand_idx", 0) + 1) % tot)
    elif act == "scale_down":
        await state.update_data(fix_scale=max(0.35, round(data.get("fix_scale", 1.0) - 0.12, 2)))
    elif act == "scale_up":
        await state.update_data(fix_scale=min(2.5, round(data.get("fix_scale", 1.0) + 0.12, 2)))
    elif act == "reset":
        await state.update_data(fix_scale=1.0, fix_dx=0.0, fix_dy=0.0, fix_angle=0.0, fix_color_idx=0)
    elif act == "left":
        await state.update_data(fix_dx=data.get("fix_dx", 0.0) - 14.0)
    elif act == "right":
        await state.update_data(fix_dx=data.get("fix_dx", 0.0) + 14.0)
    elif act == "up":
        await state.update_data(fix_dy=data.get("fix_dy", 0.0) - 14.0)
    elif act == "down":
        await state.update_data(fix_dy=data.get("fix_dy", 0.0) + 14.0)
    elif act == "rot_l":
        await state.update_data(fix_angle=data.get("fix_angle", 0.0) - 10.0)
    elif act == "rot_r":
        await state.update_data(fix_angle=data.get("fix_angle", 0.0) + 10.0)
    elif act == "color":
        await state.update_data(fix_color_idx=(data.get("fix_color_idx", 0) + 1) % len(COLOR_PRESETS))
    elif act == "change_text":
        await state.set_state(PackStates.entering_single_sticker_text)
        await call.message.answer("📝 <b>Введите новый текст для этого стикера:</b>")
        return await call.answer()
    elif act == "apply_to_pack":
        await call.answer("Обновляю стикер в паке...")
        _, col_val = COLOR_PRESETS[data.get("fix_color_idx", 0) % len(COLOR_PRESETS)]
        mod_lottie = await asyncio.to_thread(
            replace_text_in_lottie,
            data["fix_base_lottie"],
            data["fix_user_text"],
            data["fix_font_path"],
            data.get("fix_cand_idx", 0),
            data.get("fix_scale", 1.0),
            data.get("fix_dx", 0.0),
            data.get("fix_dy", 0.0),
            data.get("fix_angle", 0.0),
            col_val,
        )
        tgs_bytes = await asyncio.to_thread(lottie_to_tgs_bytes, mod_lottie)
        try:
            await replace_single_sticker_in_telegram_pack(
                bot=bot,
                owner_id=data["fix_owner_id"],
                pack_name=data["fix_pack_name"],
                sticker_index=data["fix_sticker_idx"],
                old_file_id=data["fix_old_file_id"],
                new_tgs_bytes=tgs_bytes,
                emoji=data.get("fix_emoji", "🔥"),
            )
            link = f"https://t.me/addstickers/{data['fix_pack_name']}"
            await call.message.answer(
                f"✅ <b>Стикер #{data['fix_sticker_idx'] + 1} успешно заменен в паке!</b>\n\n"
                f"👉 <a href='{link}'>Открыть обновленный пак</a>\n"
                f"<i>(Если в клиенте видна старая картинка — перезапусти Telegram или передобавь пак, чтобы сбросился кэш).</i>\n"
                "Можешь сразу скинуть следующий стикер для исправления!",
                reply_markup=kb_main_menu(),
                link_preview_options=LinkPreviewOptions(is_disabled=True),
            )
            await state.set_state(PackStates.waiting_bad_sticker)
        except Exception as e:
            await call.message.answer(
                f"❌ Не удалось заменить стикер в паке (убедись, что этот пак был создан этим ботом): <code>{e}</code>"
            )
        return

    await call.answer()
    await render_and_send_single_editor(call.message, state, is_new_msg=False)


@router.message(PackStates.entering_single_sticker_text, F.text)
async def on_single_sticker_new_text(message: Message, state: FSMContext):
    await state.update_data(fix_user_text=message.text.strip()[:24])
    await state.set_state(PackStates.editing_single_sticker)
    await render_and_send_single_editor(message, state, is_new_msg=True)


# =====================================================================
# НАСТРОЙКА MTPROTO ДЛЯ ССЫЛОК БЕЗ _by_bot
# =====================================================================
@router.callback_query(F.data == "mtproto_menu")
async def cb_mtproto_menu(call: CallbackQuery, state: FSMContext):
    auth = await is_mtproto_authorized()
    status_str = "✅ <b>АКТИВЕН (Ссылки создаются БЕЗ _by_bot!)</b>" if auth else "⚪ <b>Не подключен (Используется стандартный Bot API)</b>"
    b = InlineKeyboardBuilder()
    b.row(InlineKeyboardButton(text="🔑 Подключить аккаунт (api_id / api_hash)", callback_data="mtproto_start_auth"))
    b.row(InlineKeyboardButton(text="🔙 В главное меню", callback_data="back_home"))

    await call.message.answer(
        "🔗 <b>Режим полностью кастомных ссылок без <code>_by_bot</code></b>\n"
        f"Статус: {status_str}\n\n"
        "ℹ️ <b>Почему в обычном режиме добавляется <code>_by_bot</code>:</b>\n"
        "Серверы Telegram технически запрещают ботам (`@BotFather`) создавать ссылки без суффикса `_by_ИмяБота`. "
        "Создавать ссылки вида <code>https://t.me/addstickers/baced_new_stckers</code> без приписок Telegram разрешает "
        "только от имени пользовательского аккаунта по протоколу MTProto.\n\n"
        "Нажми кнопку ниже, если хочешь подключить `api_id` и `api_hash` (с сайта my.telegram.org) и делать ссылки без `_by_bot`!",
        reply_markup=b.as_markup(),
    )
    await call.answer()


@router.callback_query(F.data == "mtproto_start_auth")
async def cb_mtproto_start_auth(call: CallbackQuery, state: FSMContext):
    await state.set_state(PackStates.mtproto_api_id)
    await call.message.answer("1️⃣ Введи свой числовой <b>api_id</b> (с сайта my.telegram.org):")
    await call.answer()


@router.message(PackStates.mtproto_api_id, F.text)
async def on_mtproto_api_id(message: Message, state: FSMContext):
    if not message.text.strip().isdigit():
        return await message.answer("⚠️ api_id должен состоять только из цифр.")
    await state.update_data(api_id=int(message.text.strip()))
    await state.set_state(PackStates.mtproto_api_hash)
    await message.answer("2️⃣ Теперь введи свой <b>api_hash</b>:")


@router.message(PackStates.mtproto_api_hash, F.text)
async def on_mtproto_api_hash(message: Message, state: FSMContext):
    await state.update_data(api_hash=message.text.strip())
    await state.set_state(PackStates.mtproto_phone)
    await message.answer("3️⃣ Введи номер телефона аккаунта в международном формате (например <code>+79991234567</code>):")


_MTPROTO_TEMP_CLIENT = None


@router.message(PackStates.mtproto_phone, F.text)
async def on_mtproto_phone(message: Message, state: FSMContext):
    global _MTPROTO_TEMP_CLIENT
    from telethon import TelegramClient

    phone = message.text.strip()
    data = await state.get_data()
    try:
        _MTPROTO_TEMP_CLIENT = TelegramClient(MTPROTO_SESSION_FILE, data["api_id"], data["api_hash"])
        await _MTPROTO_TEMP_CLIENT.connect()
        sent = await _MTPROTO_TEMP_CLIENT.send_code_request(phone)
        await state.update_data(phone=phone, phone_code_hash=sent.phone_code_hash)
        await state.set_state(PackStates.mtproto_code)
        await message.answer(
            "4️⃣ Введи код подтверждения, который пришел в Telegram, <b>через пробел или точку</b> "
            "(например: <code>1 2 3 4 5</code>, чтобы Telegram не заблокировал передачу кода):"
        )
    except Exception as e:
        await message.answer(f"❌ Ошибка отправки кода: <code>{e}</code>", reply_markup=kb_main_menu())


@router.message(PackStates.mtproto_code, F.text)
async def on_mtproto_code(message: Message, state: FSMContext):
    global _MTPROTO_TEMP_CLIENT
    code = re.sub(r"\D+", "", message.text.strip())
    data = await state.get_data()
    try:
        await _MTPROTO_TEMP_CLIENT.sign_in(
            phone=data["phone"],
            code=code,
            phone_code_hash=data["phone_code_hash"],
        )
        await _MTPROTO_TEMP_CLIENT.disconnect()
        save_mtproto_config({"api_id": data["api_id"], "api_hash": data["api_hash"]})
        await state.clear()
        await message.answer(
            "🎉 <b>MTProto успешно подключен!</b>\n"
            "Теперь при создании паков ты можешь делать ссылки вида <code>https://t.me/addstickers/baced_new_stckers</code> "
            "вообще без <code>_by_bot</code>!",
            reply_markup=kb_main_menu(),
        )
    except Exception as e:
        await message.answer(f"❌ Ошибка входа: <code>{e}</code>", reply_markup=kb_main_menu())


# =====================================================================
# ОСНОВНОЙ ЦИКЛ СОЗДАНИЯ ПАКА СО СВОИМ НИКОМ
# =====================================================================
@router.callback_query(F.data == "reset_templates")
async def cb_reset_templates(call: CallbackQuery, state: FSMContext):
    for f in TEMPLATES_DIR.glob("*"):
        try:
            f.unlink()
        except Exception:
            pass
    if SIGNATURE_CACHE_FILE.exists():
        SIGNATURE_CACHE_FILE.unlink()
    reset_signature_state()
    await asyncio.to_thread(load_all_templates, True)
    await call.answer("Шаблоны сброшены к 12 встроенным!", show_alert=True)
    await cb_back_home(call, state)


@router.callback_query(F.data == "start_create")
async def cb_start_create(call: CallbackQuery, state: FSMContext):
    await state.set_state(PackStates.waiting_text)
    _, old_nick = load_cached_pack_signatures()
    hint = f"\n🔍 <i>Заменяемый старый ник в шаблонах: <code>{old_nick}</code></i>" if old_nick else ""
    await call.message.answer(
        "📝 <b>Введите ваш никнейм / текст, который будет написан НА САМИХ стикерах и эмодзи</b> "
        f"(например: <code>BACED</code>):{hint}"
    )
    await call.answer()


@router.message(PackStates.waiting_text, F.text)
async def on_user_text(message: Message, state: FSMContext):
    user_text = message.text.strip()[:24]
    if not user_text:
        return await message.answer("⚠️ Введите непустой текст.")

    default_owner = GLOBAL_DEFAULT_OWNER_ID.get(message.from_user.id, message.from_user.id)
    mt_ready = await is_mtproto_authorized()
    await state.update_data(
        user_text=user_text,
        title_style="gothic",
        custom_title=None,
        custom_slug=sanitize_custom_link_slug(user_text),
        overwrite_pack=None,
        owner_id=default_owner,
        scale_mult=1.0,
        use_mtproto=mt_ready,
    )
    await state.set_state(PackStates.waiting_font)

    wait_msg = await message.answer("⚡ Рендерю таблицу шрифтов...")
    collage_bytes = await asyncio.to_thread(make_font_selection_collage, user_text)

    caption = (
        "<b>Выберите шрифт</b>\n"
        f"Текст на стикерах: <code>{user_text}</code>\n\n"
        "⬆️ <b>Также можно отправить свой файл шрифта .ttf / .otf прямо в чат!</b>"
    )
    await message.answer_photo(
        BufferedInputFile(collage_bytes, filename="fonts.png"),
        caption=caption,
        reply_markup=kb_fonts(),
    )
    await wait_msg.delete()


@router.callback_query(PackStates.waiting_font, F.data.startswith("font:"))
async def on_font_selected(call: CallbackQuery, state: FSMContext):
    font_name = call.data.split(":", 1)[1]
    font_path = get_font_path(font_name)
    data = await state.get_data()
    user_text = data.get("user_text", "TEXT")
    scale_mult = data.get("scale_mult", 1.0)

    await state.update_data(font_path=font_path, font_name=font_name)
    await state.set_state(PackStates.confirming_preview)
    await call.answer("Готовлю предпросмотр...")

    preview_bytes = await asyncio.to_thread(make_6_templates_preview_collage, user_text, font_path, scale_mult)
    caption = (
        "🔤 <b>Предпросмотр замены ника</b>\n"
        f"Шрифт: <b>{font_name}</b> | Текст: <code>{user_text}</code>\n\n"
        "Подтвердите шрифт, отрегулируйте размер текста кнопками ➖/➕ или посмотрите еще 6 шаблонов."
    )
    await call.message.answer_photo(
        BufferedInputFile(preview_bytes, filename="preview.png"),
        caption=caption,
        reply_markup=kb_confirm_font(scale_mult),
    )


@router.callback_query(PackStates.confirming_preview, F.data.startswith("preview_scale:"))
async def on_preview_scale_change(call: CallbackQuery, state: FSMContext):
    dir_cmd = call.data.split(":", 1)[1]
    data = await state.get_data()
    cur = data.get("scale_mult", 1.0)
    if dir_cmd == "down":
        cur = max(0.5, round(cur - 0.1, 2))
    elif dir_cmd == "up":
        cur = min(1.8, round(cur + 0.1, 2))
    else:
        cur = 1.0
    await state.update_data(scale_mult=cur)
    user_text = data.get("user_text", "TEXT")
    font_path = data.get("font_path", get_font_path(PRESET_FONTS[0][0]))
    await call.answer(f"Масштаб текста: {int(cur * 100)}%")
    preview_bytes = await asyncio.to_thread(make_6_templates_preview_collage, user_text, font_path, cur)
    await call.message.answer_photo(
        BufferedInputFile(preview_bytes, filename="preview.png"),
        caption=f"📏 <b>Масштаб текста: {int(cur * 100)}%</b> | Текст: <code>{user_text}</code>",
        reply_markup=kb_confirm_font(cur),
    )


@router.callback_query(PackStates.confirming_preview, F.data == "reroll_preview")
async def on_reroll_preview(call: CallbackQuery, state: FSMContext):
    data = await state.get_data()
    user_text = data.get("user_text", "TEXT")
    font_path = data.get("font_path", get_font_path(PRESET_FONTS[0][0]))
    font_name = data.get("font_name", PRESET_FONTS[0][0])
    scale_mult = data.get("scale_mult", 1.0)
    await call.answer("Рендерю еще 6 шаблонов...")
    preview_bytes = await asyncio.to_thread(make_6_templates_preview_collage, user_text, font_path, scale_mult)
    await call.message.answer_photo(
        BufferedInputFile(preview_bytes, filename="preview.png"),
        caption=f"🎲 <b>Еще 6 шаблонов</b> | Шрифт: <b>{font_name}</b> | Текст: <code>{user_text}</code>",
        reply_markup=kb_confirm_font(scale_mult),
    )


@router.message(PackStates.waiting_font, F.document)
async def on_custom_font_uploaded(message: Message, state: FSMContext, bot: Bot):
    doc = message.document
    if not doc.file_name or not doc.file_name.lower().endswith((".ttf", ".otf")):
        return await message.answer("⚠️ Отправьте файл шрифта с расширением <b>.ttf</b> или <b>.otf</b>.")

    if doc.file_size and doc.file_size > 15 * 1024 * 1024:
        return await message.answer("⚠️ Файл шрифта слишком большой (максимум 15 МБ).")

    safe_name = re.sub(r"[^A-Za-z0-9._-]+", "_", Path(doc.file_name).name)[-80:] or "font.ttf"
    save_path = USER_FONTS_DIR / f"{message.from_user.id}_{safe_name}"
    await bot.download(doc, destination=save_path)

    def _font_is_valid(p: Path) -> bool:
        try:
            with open(p, "rb") as fh:
                if not _looks_like_font(fh.read(2048) + b"\x00" * 1000):
                    return False
            TTFont(str(p), lazy=True).close()
            return True
        except Exception:
            return False

    if not await asyncio.to_thread(_font_is_valid, save_path):
        try:
            save_path.unlink()
        except OSError:
            pass
        return await message.answer("⚠️ Не удалось прочитать этот файл как шрифт. Пришли другой .ttf или .otf.")

    data = await state.get_data()
    user_text = data.get("user_text", "TEXT")
    scale_mult = data.get("scale_mult", 1.0)
    await state.update_data(font_path=str(save_path), font_name=safe_name)
    await state.set_state(PackStates.confirming_preview)

    preview_bytes = await asyncio.to_thread(make_6_templates_preview_collage, user_text, str(save_path), scale_mult)
    await message.answer_photo(
        BufferedInputFile(preview_bytes, filename="preview.png"),
        caption=f"🔤 <b>Предпросмотр вашего шрифта ({doc.file_name})</b>",
        reply_markup=kb_confirm_font(scale_mult),
    )


@router.callback_query(PackStates.confirming_preview, F.data == "change_font")
async def on_change_font(call: CallbackQuery, state: FSMContext):
    data = await state.get_data()
    user_text = data.get("user_text", "TEXT")
    await state.set_state(PackStates.waiting_font)
    collage_bytes = await asyncio.to_thread(make_font_selection_collage, user_text)
    await call.message.answer_photo(
        BufferedInputFile(collage_bytes, filename="fonts.png"),
        caption="Выберите другой шрифт или отправьте свой <b>.ttf / .otf</b> файл:",
        reply_markup=kb_fonts(),
    )
    await call.answer()


async def show_pack_options_message(target_msg: Message, state: FSMContext, user_id: int):
    data = await state.get_data()
    user_text = data.get("user_text", "TEXT")
    title_style = data.get("title_style", "gothic")
    custom_title = data.get("custom_title")
    custom_slug = data.get("custom_slug") or sanitize_custom_link_slug(user_text)
    overwrite_pack = data.get("overwrite_pack")
    owner_id = data.get("owner_id") or GLOBAL_DEFAULT_OWNER_ID.get(user_id, user_id)
    mt_ready = await is_mtproto_authorized()
    use_mt = data.get("use_mtproto", False) and mt_ready

    final_title = custom_title if custom_title else stylize_pack_title(user_text, title_style)
    link_preview = f"https://t.me/addstickers/{custom_slug}" if use_mt else f"https://t.me/addstickers/{custom_slug}_by_..."
    text = (
        "⚙️ <b>Настройка пака, ссылки и владельца</b>\n\n"
        f"🔹 Текст на стикерах: <code>{user_text}</code>\n"
        f"🏷 Название пака: <b>{final_title}</b>\n"
        f"🔗 Формат ссылки: <code>{link_preview}</code>\n"
        f"👤 TG ID владельца пака: <code>{owner_id}</code>\n"
        f"{f'🔄 Перезапись пака: <code>{overwrite_pack}</code>' if overwrite_pack else ''}\n\n"
        "Настрой нужные параметры кнопками ниже и запусти генерацию:"
    )
    await target_msg.answer(text, reply_markup=kb_pack_options(data, user_id, mt_ready))


@router.callback_query(PackStates.confirming_preview, F.data == "confirm_font")
async def on_confirm_font(call: CallbackQuery, state: FSMContext):
    await state.set_state(PackStates.choosing_options)
    await show_pack_options_message(call.message, state, call.from_user.id)
    await call.answer()


@router.callback_query(PackStates.choosing_options, F.data == "toggle_mtproto_mode")
async def cb_toggle_mtproto_mode(call: CallbackQuery, state: FSMContext):
    data = await state.get_data()
    cur = data.get("use_mtproto", False)
    await state.update_data(use_mtproto=not cur)
    new_data = await state.get_data()
    mt_ready = await is_mtproto_authorized()
    await call.message.edit_reply_markup(reply_markup=kb_pack_options(new_data, call.from_user.id, mt_ready))
    await call.answer("Режим ссылки переключен!")


@router.callback_query(PackStates.choosing_options, F.data == "cycle_title_style")
async def on_cycle_title_style(call: CallbackQuery, state: FSMContext):
    styles = ["gothic", "normal", "bold", "mono"]
    data = await state.get_data()
    cur = data.get("title_style", "gothic")
    nxt = styles[(styles.index(cur) + 1) % len(styles)]
    base_title = data.get("custom_title_raw") or data.get("user_text", "TEXT")
    styled = stylize_pack_title(base_title, nxt)
    await state.update_data(title_style=nxt, custom_title=styled)
    new_data = await state.get_data()
    mt_ready = await is_mtproto_authorized()
    await call.message.edit_reply_markup(reply_markup=kb_pack_options(new_data, call.from_user.id, mt_ready))
    await call.answer(f"Заголовок: {styled}")


@router.callback_query(PackStates.choosing_options, F.data == "set_custom_title")
async def cb_set_custom_title(call: CallbackQuery, state: FSMContext):
    await state.set_state(PackStates.entering_custom_title)
    await call.message.answer("✏️ <b>Введите желаемое название для пака:</b>")
    await call.answer()


@router.message(PackStates.entering_custom_title, F.text)
async def on_custom_title_entered(message: Message, state: FSMContext):
    raw_title = clean_any_bot_mentions(message.text.strip())[:60]
    await state.update_data(custom_title=raw_title, custom_title_raw=raw_title)
    await state.set_state(PackStates.choosing_options)
    await show_pack_options_message(message, state, message.from_user.id)


@router.callback_query(PackStates.choosing_options, F.data == "set_custom_link")
async def cb_set_custom_link(call: CallbackQuery, state: FSMContext):
    await state.set_state(PackStates.entering_custom_link)
    await call.message.answer(
        "🔗 <b>Введите желаемое имя для ссылки пака</b> (например: <code>baced_new_stckers</code>):"
    )
    await call.answer()


@router.message(PackStates.entering_custom_link, F.text)
async def on_custom_link_entered(message: Message, state: FSMContext):
    slug = sanitize_custom_link_slug(message.text)
    await state.update_data(custom_slug=slug)
    await state.set_state(PackStates.choosing_options)
    await show_pack_options_message(message, state, message.from_user.id)


@router.callback_query(PackStates.choosing_options, F.data == "clear_overwrite_pack")
async def cb_clear_overwrite_pack(call: CallbackQuery, state: FSMContext):
    await state.update_data(overwrite_pack=None)
    new_data = await state.get_data()
    mt_ready = await is_mtproto_authorized()
    await call.message.edit_reply_markup(reply_markup=kb_pack_options(new_data, call.from_user.id, mt_ready))
    await call.answer("Режим перезаписи отключен")


@router.callback_query(PackStates.choosing_options, F.data == "set_overwrite_pack")
async def cb_set_overwrite_pack(call: CallbackQuery, state: FSMContext):
    data = await state.get_data()
    owner_id = data.get("owner_id") or call.from_user.id
    saved_s = get_saved_user_packs(owner_id, "regular")
    saved_e = get_saved_user_packs(owner_id, "custom_emoji")
    all_saved = saved_s + saved_e
    if all_saved:
        await state.update_data(overwrite_pack=all_saved[0])
        new_data = await state.get_data()
        mt_ready = await is_mtproto_authorized()
        await call.message.edit_reply_markup(reply_markup=kb_pack_options(new_data, call.from_user.id, mt_ready))
        return await call.answer(f"Выбран пак: {all_saved[0]}")

    await state.set_state(PackStates.entering_overwrite_pack)
    await call.message.answer(
        "🔄 <b>Отправь мне любой стикер из твоего прошлого пака</b> (созданного этим ботом) или ссылку на него:"
    )
    await call.answer()


@router.message(PackStates.entering_overwrite_pack)
async def on_overwrite_pack_entered(message: Message, state: FSMContext, bot: Bot):
    set_name = await extract_set_name_from_message(message, bot)
    if not set_name:
        return await message.answer("⚠️ Пришли стикер из своего прошлого пака или ссылку на него.")
    await state.update_data(overwrite_pack=set_name)
    await state.set_state(PackStates.choosing_options)
    await show_pack_options_message(message, state, message.from_user.id)


@router.callback_query(PackStates.choosing_options, F.data.startswith("gen:"))
async def on_generate_pack(call: CallbackQuery, state: FSMContext, bot: Bot):
    mode = call.data.split(":", 1)[1]
    data = await state.get_data()
    user_text = data.get("user_text", "TEXT")
    font_path = data.get("font_path", get_font_path(PRESET_FONTS[0][0]))
    title_style = data.get("title_style", "gothic")
    custom_title = data.get("custom_title")
    pack_title = clean_any_bot_mentions(custom_title if custom_title else stylize_pack_title(user_text, title_style))
    custom_slug = data.get("custom_slug") or sanitize_custom_link_slug(user_text)
    overwrite_pack = data.get("overwrite_pack")
    owner_id = data.get("owner_id") or GLOBAL_DEFAULT_OWNER_ID.get(call.from_user.id, call.from_user.id)
    scale_mult = data.get("scale_mult", 1.0)
    use_mtproto = data.get("use_mtproto", False)

    await call.answer("Сборка запущена!")
    status_msg = await call.message.answer("⚡ <b>Точечно заменяю старый ник и выгружаю пак в Telegram...</b>")

    links = []
    actual_owner = owner_id
    try:
        if mode in ("custom_emoji", "both"):
            slug_e = f"{custom_slug}_e" if mode == "both" else custom_slug
            link_e, actual_owner = await build_and_upload_pack_safe(
                bot, owner_id, call.from_user.id, user_text, font_path, pack_title, slug_e,
                "custom_emoji", status_msg, scale_mult, overwrite_pack, use_mtproto
            )
            links.append(("💎 Открыть Эмодзи-пак", link_e))

        if mode in ("regular", "both"):
            slug_s = f"{custom_slug}_s" if mode == "both" else custom_slug
            link_s, actual_owner = await build_and_upload_pack_safe(
                bot, owner_id, call.from_user.id, user_text, font_path, pack_title, slug_s,
                "regular", status_msg, scale_mult, overwrite_pack, use_mtproto
            )
            links.append(("🎭 Открыть Стикер-пак", link_s))

        kb = InlineKeyboardBuilder()
        for btn_text, url in links:
            kb.row(InlineKeyboardButton(text=btn_text, url=url))
        kb.row(InlineKeyboardButton(text="🛠 Переделать 1 плохой стикер из пака", callback_data="fix_single_sticker"))
        kb.row(InlineKeyboardButton(text="✏️ Переименовать этот пак", callback_data="rename_existing"))
        kb.row(InlineKeyboardButton(text="🔄 Создать ещё один пак", callback_data="start_create"))

        res_lines = "\n".join([f"👉 <a href='{u}'>{t}</a>\n🔗 <code>{u}</code>" for t, u in links])
        owner_note = (
            f"\n⚠️ <i>(ID {owner_id} еще не нажимал /start в боте, поэтому пак записан на ваш ID {actual_owner})</i>"
            if actual_owner != owner_id
            else f"\n👤 Владелец пака (TG ID): <code>{actual_owner}</code>"
        )
        await status_msg.edit_text(
            f"🎉 <b>Готово! Пак успешно собран!</b>\n\n"
            f"🏷 Название пака: <b>{pack_title}</b>\n"
            f"✨ Текст на стикерах: <code>{user_text}</code>"
            f"{owner_note}\n\n"
            f"{res_lines}\n\n"
            f"💡 <i>Если какой-то 1 стикер нужно подправить вручную — нажми <b>«🛠 Переделать 1 плохой стикер из пака»</b> и скинь его мне!</i>",
            reply_markup=kb.as_markup(),
            link_preview_options=LinkPreviewOptions(is_disabled=True),
        )
    except Exception as e:
        logging.exception("Ошибка при создании пака")
        await status_msg.edit_text(f"❌ Ошибка при выгрузке в Telegram: <code>{e}</code>")


# =====================================================================
# ИМПОРТ ШАБЛОНОВ С АВТО-ОПРЕДЕЛЕНИЕМ ЧУЖОГО НИКА
# =====================================================================
async def extract_set_name_from_message(message: Message, bot: Bot) -> Optional[str]:
    if message.sticker and message.sticker.set_name:
        return message.sticker.set_name
    if message.entities:
        for ent in message.entities:
            if ent.type == "custom_emoji" and ent.custom_emoji_id:
                st_list = await bot.get_custom_emoji_stickers(custom_emoji_ids=[ent.custom_emoji_id])
                if st_list and st_list[0].set_name:
                    return st_list[0].set_name
    if message.text:
        m = re.search(r"t\.me/(?:addstickers|addemoji)/([A-Za-z0-9_]+)", message.text)
        if m:
            return m.group(1)
    return None


async def perform_template_import(target_msg: Message, state: FSMContext, bot: Bot, set_name: str):
    status = await target_msg.answer(f"⚡ Скачиваю шаблоны из <code>{set_name}</code> и определяю старый ник...")
    try:
        for f in TEMPLATES_DIR.glob("*"):
            try:
                f.unlink()
            except Exception:
                pass

        st_set = await bot.get_sticker_set(name=set_name)
        anim_stickers = [st for st in st_set.stickers if st.is_animated]
        if not anim_stickers:
            return await status.edit_text("⚠️ В этом наборе нет анимированных .tgs стикеров.")

        # Пробуем также угадать старый ник из заголовка чужого пака (например "InterFacer @bot" -> "InterFacer")
        title_guess = clean_any_bot_mentions(st_set.title)
        title_word = title_guess.split()[0] if title_guess else ""
        hint_nick = title_word if (3 <= len(title_word) <= 16 and re.match(r"^[A-Za-zА-Яа-я0-9_]+$", title_word)) else ""

        sem = asyncio.Semaphore(10)

        async def dl_one(idx: int, file_id: str):
            async with sem:
                buf = io.BytesIO()
                await bot.download(file_id, destination=buf)
                tgs_path = TEMPLATES_DIR / f"tpl_{idx + 1:03d}.tgs"
                tgs_path.write_bytes(buf.getvalue())

        await asyncio.gather(*(dl_one(i, st.file_id) for i, st in enumerate(anim_stickers)))

        reset_signature_state()  # ник/отпечатки прошлого пака не должны влиять на новый
        loaded = await asyncio.to_thread(load_all_templates, True, hint_nick, False)
        sigs, detected_nick = load_cached_pack_signatures()
        total_tpl, missing_tpl, weak_tpl = await asyncio.to_thread(
            analyze_templates_coverage, [t[2] for t in loaded]
        )
        coverage = f"🧪 Текст найден в <b>{total_tpl - len(missing_tpl)} из {total_tpl}</b> стикеров"
        if missing_tpl:
            coverage += f"\n⚠️ Не нашёл ник в стикерах №: <b>{', '.join(map(str, missing_tpl[:20]))}</b> — они останутся как были"
        if weak_tpl:
            coverage += f"\n🔎 Нашёл менее уверенно (по виду): <b>{', '.join(map(str, weak_tpl[:20]))}</b>"

        b = InlineKeyboardBuilder()
        b.row(InlineKeyboardButton(text="✨ Создать пак с МОИМ ником", callback_data="start_create"))
        b.row(InlineKeyboardButton(text="🔍 Уточнить / Изменить старый ник вручную", callback_data="set_old_nick_menu"))

        await state.set_state(PackStates.waiting_text)
        await status.edit_text(
            f"✅ <b>Импорт шаблонов завершен!</b>\n\n"
            f"📦 Загружено шаблонов: <b>{len(loaded)} шт.</b>\n"
            f"🔍 Авто-определенный старый ник: <b><code>{detected_nick or 'По сигнатуре'}</code></b>\n"
            f"🎯 Текстовых отпечатков: <b>{len(sigs)}</b> (руки, глаза и шляпы не трогаются)\n"
            f"{coverage}\n\n"
            "📝 <b>Напиши свой никнейм прямо сейчас в чат</b> (например: <code>BACED</code>), "
            "или нажми <b>«🔍 Уточнить старый ник»</b>, если в исходном паке было другое слово!",
            reply_markup=b.as_markup(),
        )
    except Exception as e:
        await status.edit_text(f"❌ Ошибка при импорте набора: <code>{e}</code>")


@router.callback_query(F.data == "import_tpl")
async def cb_import_tpl(call: CallbackQuery, state: FSMContext):
    await state.set_state(PackStates.importing_templates)
    await call.message.answer(
        "📥 <b>Импорт шаблонов из любого пака</b>\n\n"
        "Отправь мне <b>любой стикер или эмодзи</b> из набора (например с ником <code>InterFacer</code> или <code>TEXT</code>) "
        "ИЛИ ссылку на него:"
    )
    await call.answer()


@router.message(PackStates.importing_templates)
async def on_import_templates_msg(message: Message, state: FSMContext, bot: Bot):
    set_name = await extract_set_name_from_message(message, bot)
    if not set_name:
        return await message.answer("⚠️ Пришли стикер, кастомный эмодзи или ссылку <code>t.me/addstickers/...</code>")
    await perform_template_import(message, state, bot, set_name)


# =====================================================================
# ПЕРЕИМЕНОВАНИЕ ГОТОВОГО ПАКА
# =====================================================================
@router.callback_query(F.data == "rename_existing")
async def cb_rename_existing(call: CallbackQuery, state: FSMContext):
    await state.set_state(PackStates.renaming_existing_pack)
    await call.message.answer(
        "✏️ <b>Изменение названия существующего пака</b>\n\n"
        "Отправь ссылку на пак (созданный этим ботом) и через пробел — <b>новое название</b>.\n"
        "Пример:\n<code>https://t.me/addstickers/baced_by_bot Новое Название</code>"
    )
    await call.answer()


@router.message(PackStates.renaming_existing_pack, F.text)
async def on_rename_existing_msg(message: Message, state: FSMContext, bot: Bot):
    parts = message.text.strip().split(maxsplit=1)
    if len(parts) < 2:
        return await message.answer("⚠️ Укажи сначала ссылку на пак, а через пробел — новое название.")

    m = re.search(r"t\.me/(?:addstickers|addemoji)/([A-Za-z0-9_]+)", parts[0])
    pack_name = m.group(1) if m else parts[0].strip()
    new_title = clean_any_bot_mentions(parts[1])

    try:
        await bot.set_sticker_set_title(name=pack_name, title=new_title)
        await state.clear()
        await message.answer(
            f"✅ <b>Название пака успешно изменено на:</b> <b>{new_title}</b>!",
            reply_markup=kb_main_menu(),
        )
    except Exception as e:
        await message.answer(f"❌ Не удалось переименовать пак: <code>{e}</code>")


# =====================================================================
# УМНЫЙ ПРИЕМ ЛЮБОГО СТИКЕРА В ЧАТЕ (С КНОПКОЙ ТОЧЕЧНОЙ ПЕРЕДЕЛКИ!)
# =====================================================================
@router.message(F.sticker)
async def on_any_sticker_sent(message: Message, state: FSMContext, bot: Bot):
    set_name = message.sticker.set_name
    if not set_name:
        return await message.answer("⚠️ У этого стикера нет привязки к набору.")

    # Сохраним последний присланный стикер в state на случай если пользователь выберет "Переделать ИМЕННО ЭТОТ стикер"
    await state.update_data(last_sent_sticker=message.sticker)

    b = InlineKeyboardBuilder()
    b.row(
        InlineKeyboardButton(
            text="🛠 Переделать ИМЕННО ЭТОТ 1 стикер в паке",
            callback_data="quick_fix_one",
        )
    )
    b.row(
        InlineKeyboardButton(
            text="🎯 Импортировать весь пак как шаблоны для своего ника",
            callback_data=f"quick_imp:{set_name}",
        )
    )
    b.row(
        InlineKeyboardButton(
            text="🔄 Перезаписать весь этот пак заново",
            callback_data=f"quick_ow:{set_name}",
        )
    )
    await message.answer(
        f"📦 <b>Получен стикер из набора:</b> <code>{set_name}</code>\n\n"
        "Выбери, что нужно сделать:",
        reply_markup=b.as_markup(),
    )


@router.callback_query(F.data == "quick_fix_one")
async def cb_quick_fix_one(call: CallbackQuery, state: FSMContext, bot: Bot):
    data = await state.get_data()
    st_obj = data.get("last_sent_sticker")
    if not st_obj:
        await state.set_state(PackStates.waiting_bad_sticker)
        await call.message.answer("Пришли стикер, который нужно переделать:")
        return await call.answer()
    await call.answer("Открываю редактор этого стикера...")
    await start_single_sticker_editor(call.message, state, bot, st_obj)


@router.callback_query(F.data.startswith("quick_imp:"))
async def cb_quick_import(call: CallbackQuery, state: FSMContext, bot: Bot):
    set_name = call.data.split(":", 1)[1]
    await call.answer("Импортирую шаблоны...")
    await perform_template_import(call.message, state, bot, set_name)


@router.callback_query(F.data.startswith("quick_ow:"))
async def cb_quick_overwrite(call: CallbackQuery, state: FSMContext):
    set_name = call.data.split(":", 1)[1]
    owner_id = GLOBAL_DEFAULT_OWNER_ID.get(call.from_user.id, call.from_user.id)
    register_user_pack(owner_id, "regular", set_name)
    await state.update_data(overwrite_pack=set_name)
    await state.set_state(PackStates.waiting_text)
    await call.message.answer(
        f"✅ Пак <code>{set_name}</code> выбран для полной перезаписи!\n\n"
        "📝 <b>Введи никнейм / текст для стикеров</b> (например: <code>BACED</code>):"
    )
    await call.answer()


# =====================================================================
# ТОЧКА ВХОДА
# =====================================================================
async def main() -> int:
    if not BOT_TOKEN or ":" not in BOT_TOKEN:
        logging.error(
            "Не задана переменная окружения BOT_TOKEN (или в ней неверный токен). "
            "Укажи токен от @BotFather в настройках хостинга и перезапусти бота."
        )
        return 1

    # Тяжёлая подготовка — в потоке, чтобы не блокировать event loop
    await asyncio.to_thread(ensure_default_fonts)
    await asyncio.to_thread(load_all_templates, True)

    try:
        from aiogram.client.default import DefaultBotProperties
        bot = Bot(token=BOT_TOKEN, default=DefaultBotProperties(parse_mode=ParseMode.HTML))
    except ImportError:
        bot = Bot(token=BOT_TOKEN, parse_mode=ParseMode.HTML)

    dp = Dispatcher(storage=MemoryStorage())
    # Бот отвечает только админам; middleware на уровне Update закрывает все типы событий
    dp.update.outer_middleware(AdminOnlyMiddleware())
    logging.info("Главный админ: %s | доп. админов: %d", OWNER_ID, len(ENV_ADMIN_IDS | RUNTIME_ADMIN_IDS))
    dp.include_router(router)

    try:
        await bot.delete_webhook(drop_pending_updates=True)
        me = await bot.get_me()
        logging.info("Бот @%s запущен (данные: %s)", me.username, DATA_DIR)
        # aiogram сам ловит SIGINT/SIGTERM: останавливает приём апдейтов и дожидается текущих обработчиков
        await dp.start_polling(bot)
    finally:
        logging.info("Останавливаюсь: закрываю соединения...")
        tmp_client = globals().get("_MTPROTO_TEMP_CLIENT")
        if tmp_client is not None:
            try:
                await tmp_client.disconnect()
            except Exception:
                pass
        try:
            await bot.session.close()
        except Exception:
            pass
        logging.info("Остановлен.")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(asyncio.run(main()))
    except KeyboardInterrupt:
        pass
