#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Zorko: ищет заведения, которым нужен сайт, по открытым данным OpenStreetMap.

Запуск: python zorko.py  (или двойной щелчок по start_zorko.bat)
Окно программы откроется в браузере по адресу http://127.0.0.1:8765
Нужен только Python 3.8 и новее, сторонние пакеты не используются.

Как Zorko решает, есть ли у заведения сайт:
  1. смотрит адрес сайта в карте (его там часто нет, даже если сайт существует);
  2. ищет сайт сам: по домену из почты, по такому же заведению рядом,
     по Wikidata и подбором домена из названия;
  3. найденный сайт проверяет и показывает его проблемы.
"""
import base64
import concurrent.futures
import csv
import datetime
import difflib
import hashlib
import hmac
import html as html_lib
import io
import ipaddress
import json
import math
import os
import queue
import re
import secrets
import socket
import sqlite3
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import webbrowser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

HOST = "127.0.0.1"
# На сервере (ZORKO_AUTH=1) вход по логину и паролю: у каждого свои статусы, заметки и подпись,
# а найденные заведения общие. На своём компьютере вход не нужен.
AUTH = os.environ.get("ZORKO_AUTH") == "1"
SESSION_DAYS = 60
LOGIN_FAILS = {}  # адрес -> время неудачных попыток входа
PORT = int(os.environ.get("ZORKO_PORT", "8765"))
BASE = os.path.dirname(os.path.abspath(__file__))
DB_PATH = os.environ.get("ZORKO_DB", os.path.join(BASE, "zorko.db"))
UA = "Zorko/0.3 (desktop lead finder; data from OpenStreetMap)"
NOMINATIM = "https://nominatim.openstreetmap.org/search"
WIKIDATA = "https://www.wikidata.org/wiki/Special:EntityData/%s.json"
# Только зеркала с данными по всему миру. Региональные (например overpass.osm.ch,
# где есть одна Швейцария) сюда добавлять нельзя: по другим странам они молча вернут пусто.
OVERPASS = [
    "https://overpass-api.de/api/interpreter",
    "https://lz4.overpass-api.de/api/interpreter",   # соседние серверы overpass-api.de со своей очередью
    "https://z.overpass-api.de/api/interpreter",
    "https://overpass.kumi.systems/api/interpreter",
    "https://overpass.private.coffee/api/interpreter",
]
# Свой сервер карт (VPS) — только данные Украины, обновляются каждый час.
# Для городов Украины спрашиваем его первым; если молчит — обычные зеркала.
OWN_OVERPASS = os.environ.get("ZORKO_OWN_OVERPASS", "https://77-216-151-204.sslip.io/api/interpreter")
OWN_COUNTRIES = ("ua",)
BUSY_CODES = (429, 502, 503, 504)  # «очередь полна»: сервер жив, спросим его же через несколько секунд
OVERPASS_NEXT = [0]        # зеркало, которое ответило в прошлый раз: с него и начинаем
MAX_CELLS = 400            # больше квадратов за один поиск не делаем
MAX_SIDE_KM = 150          # защита от поиска по целой области или стране
MAX_CITIES = 20            # городов за один поиск
MAX_SPLITS = 3             # на сколько уровней можно делить город, если запрос не прошёл
# Проверка сайтов почти всё время ждёт ответа сети, а не считает, поэтому потоков может быть много.
WORKERS = max(1, min(64, int(os.environ.get("ZORKO_WORKERS", "32"))))  # сколько сайтов проверяем разом
PAGE_TIMEOUT = 7           # секунд ждём страницу проверяемого сайта
GUESS_TIMEOUT = 4          # секунд ждём подобранный домен: живые сайты отвечают быстрее
INSTAGRAM_PAUSE = 1.3      # секунд между обращениями к Instagram, чтобы он нас не закрыл
INSTAGRAM_LIMIT = 300      # для скольких заведений за раз ищем аккаунт в Instagram
BROWSER_UA = ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
              "(KHTML, like Gecko) Chrome/140.0.0.0 Safari/537.36")
# Украинские города в латинице пишут и так, и так: для подбора имени аккаунта нужны оба варианта.
CITY_ALIASES = {"kyev": "kyiv", "kiev": "kyiv", "lvov": "lviv", "kharkov": "kharkiv",
                "kharkyv": "kharkiv", "odessa": "odesa", "odesa": "odessa", "dnepr": "dnipro",
                "nykolaev": "mykolaiv", "nikolaev": "mykolaiv", "chernyhov": "chernihiv",
                "vynnytsa": "vinnytsia", "vinnitsa": "vinnytsia", "zaporozhe": "zaporizhzhia",
                "rovno": "rivne", "ternopol": "ternopil", "lutsk": "lutsk", "uzhhorod": "uzhgorod"}
PAUSE_BETWEEN_CELLS = 1.0  # секунд, чтобы не перегружать бесплатный сервер карт
HEDGE_SECONDS = 15         # сколько ждём молчащее зеркало, прежде чем спросить соседнее
NO_MAP = ("Серверы карт не отвечают. Чаще всего это значит, что после большого поиска "
          "они на время ограничили ваш адрес, либо мешает VPN. Подождите 10–15 минут, "
          "выключите VPN и попробуйте снова. Кнопка «Проверить связь» покажет, какие серверы живы.")
DUPLICATE_METERS = 60      # одно и то же название ближе этого расстояния считаем дублем

CATEGORIES = [
    ("food", "Кафе, рестораны, пекарни", [
        '["amenity"~"^(cafe|restaurant|fast_food|bar|pub|ice_cream|food_court|biergarten)$"]',
        '["shop"~"^(bakery|pastry|confectionery|coffee|tea|deli|butcher|greengrocer|alcohol|beverages|seafood|cheese|chocolate)$"]']),
    ("beauty", "Красота и барбершопы", [
        '["shop"~"^(hairdresser|beauty|cosmetics|massage|tattoo|nails|perfumery)$"]',
        '["leisure"="sauna"]', '["amenity"="spa"]']),
    ("auto", "Авто: сервис, мойка, шины", [
        '["shop"~"^(car_repair|tyres|car_parts|car|motorcycle|bicycle)$"]',
        '["amenity"~"^(car_wash|driving_school)$"]']),
    ("med", "Медицина и ветеринары", [
        '["amenity"~"^(dentist|clinic|doctors|veterinary|pharmacy)$"]',
        '["healthcare"~"^(dentist|clinic|doctor|physiotherapist|laboratory|optometrist)$"]',
        '["shop"~"^(optician|hearing_aids|medical_supply)$"]']),
    ("stay", "Гостиницы и аренда", [
        '["tourism"~"^(hotel|guest_house|hostel|motel|apartment|chalet)$"]']),
    ("sport", "Спорт и фитнес", [
        '["leisure"~"^(fitness_centre|sports_centre|dance|horse_riding|bowling_alley|climbing)$"]',
        '["shop"~"^(sports|bicycle|fishing|outdoor)$"]']),
    ("edu", "Курсы, школы, садики", [
        '["amenity"~"^(language_school|music_school|prep_school|kindergarten|college|childcare)$"]',
        '["office"="educational_institution"]']),
    ("service", "Услуги и ремонт", [
        '["shop"~"^(laundry|dry_cleaning|shoe_repair|locksmith|photo|travel_agency|florist|funeral_directors|tailor|jewelry|watches|copyshop|printing|pet_grooming|storage_rental|rental)$"]',
        '["craft"]', '["amenity"="veterinary_pharmacy"]']),
    ("office", "Офисы и агентства", [
        '["office"~"^(estate_agent|lawyer|accountant|insurance|advertising_agency|it|architect|company|employment_agency|travel_agent|notary|financial)$"]']),
    ("fun", "Досуг и развлечения", [
        '["amenity"~"^(nightclub|cinema|karaoke_box|hookah_lounge|events_venue|internet_cafe|coworking_space)$"]',
        '["leisure"~"^(escape_game|amusement_arcade|trampoline_park|water_park|miniature_golf|adult_gaming_centre|hackerspace)$"]',
        '["shop"~"^(games|toys|music|musical_instrument|video_games|party|hobby|art|craft)$"]']),
    ("shops", "Магазины (всё остальное)", ['["shop"]']),
]
KIND_RU = {
    "cafe": "кафе", "restaurant": "ресторан", "fast_food": "фастфуд", "bar": "бар", "pub": "паб",
    "biergarten": "пивная", "ice_cream": "мороженое", "food_court": "фуд-корт", "bakery": "пекарня",
    "pastry": "кондитерская", "confectionery": "кондитерская", "coffee": "кофе", "tea": "чай",
    "deli": "деликатесы", "butcher": "мясная лавка", "greengrocer": "овощи и фрукты",
    "alcohol": "алкоголь", "beverages": "напитки", "seafood": "рыба и морепродукты", "cheese": "сыры",
    "chocolate": "шоколад", "hairdresser": "парикмахерская", "beauty": "салон красоты",
    "cosmetics": "косметика", "massage": "массаж", "tattoo": "тату-салон", "nails": "ногтевая студия",
    "perfumery": "парфюмерия", "sauna": "сауна", "spa": "спа", "car_repair": "автосервис",
    "tyres": "шиномонтаж", "car_parts": "автозапчасти", "car": "автосалон", "motorcycle": "мотосалон",
    "bicycle": "велосипеды", "car_wash": "автомойка", "driving_school": "автошкола",
    "dentist": "стоматология", "clinic": "клиника", "doctors": "врач", "veterinary": "ветклиника",
    "pharmacy": "аптека", "physiotherapist": "физиотерапия", "laboratory": "лаборатория",
    "optometrist": "оптометрист", "optician": "оптика", "hearing_aids": "слуховые аппараты",
    "medical_supply": "медтехника", "hotel": "гостиница", "guest_house": "гостевой дом",
    "hostel": "хостел", "motel": "мотель", "apartment": "апартаменты", "chalet": "домик",
    "fitness_centre": "фитнес", "sports_centre": "спорткомплекс", "dance": "танцы",
    "horse_riding": "конный клуб", "bowling_alley": "боулинг", "climbing": "скалодром",
    "sports": "спорттовары", "fishing": "рыбалка", "outdoor": "туризм",
    "language_school": "языковая школа", "music_school": "музыкальная школа",
    "prep_school": "курсы", "kindergarten": "детский сад", "college": "колледж",
    "childcare": "детский центр", "educational_institution": "учебный центр",
    "laundry": "прачечная", "dry_cleaning": "химчистка", "shoe_repair": "ремонт обуви",
    "locksmith": "ключи и замки", "photo": "фотостудия", "travel_agency": "турагентство",
    "florist": "цветы", "funeral_directors": "ритуальные услуги", "tailor": "ателье",
    "jewelry": "ювелирный", "watches": "часы", "copyshop": "копицентр", "printing": "типография",
    "pet_grooming": "груминг", "storage_rental": "склады", "rental": "прокат",
    "estate_agent": "недвижимость", "lawyer": "юрист", "accountant": "бухгалтер",
    "insurance": "страхование", "advertising_agency": "реклама", "it": "IT-компания",
    "architect": "архитектор", "company": "компания", "employment_agency": "кадровое агентство",
    "travel_agent": "турагент", "notary": "нотариус", "financial": "финансы",
    "nightclub": "ночной клуб", "cinema": "кинотеатр", "karaoke_box": "караоке",
    "hookah_lounge": "кальянная", "events_venue": "зал для мероприятий", "internet_cafe": "компьютерный клуб",
    "coworking_space": "коворкинг", "escape_game": "квест-комната", "amusement_arcade": "игровые автоматы",
    "trampoline_park": "батутный парк", "water_park": "аквапарк", "miniature_golf": "мини-гольф",
    "adult_gaming_centre": "игровой зал", "hackerspace": "хакерспейс", "games": "настольные игры",
    "toys": "игрушки", "music": "музыкальный магазин", "musical_instrument": "музыкальные инструменты",
    "video_games": "видеоигры", "party": "товары для праздника", "hobby": "товары для хобби",
    "art": "художественный салон", "craft": "товары для рукоделия",
}
STATUSES = [("new", "Новый"), ("base", "В базе"), ("written", "Написал"), ("replied", "Ответил"), ("refused", "Отказ")]
SITE_STATES = {"none": "нет сайта", "social": "только соцсеть", "found": "сайт нашёлся", "site": "есть сайт"}
SOCIAL_HOSTS = ("instagram.com", "facebook.com", "fb.com", "fb.me", "t.me", "telegram.me", "vk.com",
                "tiktok.com", "linktr.ee", "taplink.cc", "youtube.com", "wa.me", "ok.ru", "pinterest.com",
                "x.com", "twitter.com", "linkedin.com")
FREE_MAIL = ("gmail.com", "googlemail.com", "ukr.net", "meta.ua", "i.ua", "mail.ru", "inbox.ru",
             "list.ru", "bk.ru", "yandex.ru", "yandex.ua", "ya.ru", "outlook.com", "hotmail.com",
             "live.com", "yahoo.com", "icloud.com", "me.com", "proton.me", "protonmail.com",
             "bigmir.net", "rambler.ru", "qip.ru", "email.ua", "3g.ua")
BUILDERS = {
    "Tilda": ("tildacdn", "tilda.ws", "tilda.cc"),
    "Wix": ("wixstatic.com", "wix.com", "_wixcssimports"),
    "uCoz": ("ucoz.",),
    "Weebly": ("weebly.com",),
    "Squarespace": ("squarespace",),
    "Google Sites": ("sites.google.com",),
    "Nethouse": ("nethouse.",),
    "WordPress": ("/wp-content/", "wp-includes"),
    "Joomla": ("/media/jui/", "joomla"),
}
PARKED = ("domain is for sale", "this domain", "купить домен", "домен продается", "домен продається",
          "parked", "buy this domain", "domain for sale", "срок регистрации домена",
          "website coming soon", "сайт в разработке", "under construction")
# Слова, по которым домен не угадать: в названии они есть почти у всех.
STOP_WORDS = {
    "кафе", "кофейня", "кавярня", "кав'ярня", "кофе", "кава", "ресторан", "ресторация",
    "ресторація", "бар", "паб", "пекарня", "кондитерская", "кондитерська", "пиццерия", "піцерія",
    "піца", "пицца", "суши", "суші", "бистро", "бістро", "столовая", "їдальня", "лавка", "бутик",
    "салон", "краси", "красоты", "барбершоп", "перукарня", "парикмахерская", "студия", "студія",
    "магазин", "маркет", "крамниця", "готель", "гостиница", "отель", "хостел", "аптека", "оптика",
    "клиника", "клініка", "стоматология", "стоматологія", "медцентр", "центр", "сервис", "сервіс",
    "авто", "автосервис", "автосервіс", "автомойка", "автомийка", "шиномонтаж", "мойка", "мийка",
    "фитнес", "фітнес", "клуб", "спа", "студио", "ателье", "ательє", "тов", "фоп", "пп",
    "мебель", "меблі", "продукты", "продукти", "цветы", "квіти", "сто", "груп", "груп­па", "group",
    "the", "cafe", "coffee", "bar", "pub", "restaurant", "pizza", "sushi", "shop", "store",
    "market", "hotel", "hostel", "salon", "studio", "club", "beauty", "barbershop", "fitness",
    "service", "auto", "and", "для", "дом", "дім",
}
TRANSLIT = {
    "а": "a", "б": "b", "в": "v", "г": "h", "ґ": "g", "д": "d", "е": "e", "є": "ie", "ё": "e",
    "ж": "zh", "з": "z", "и": "y", "і": "i", "ї": "i", "й": "i", "к": "k", "л": "l", "м": "m",
    "н": "n", "о": "o", "п": "p", "р": "r", "с": "s", "т": "t", "у": "u", "ф": "f", "х": "kh",
    "ц": "ts", "ч": "ch", "ш": "sh", "щ": "shch", "ъ": "", "ы": "y", "ь": "", "э": "e",
    "ю": "iu", "я": "ia",
}

DB_LOCK = threading.Lock()
JOB_LOCK = threading.Lock()
# Задачи (поиск, проверка сайтов): у каждого пользователя своя, можно одновременно.
IDLE_JOB = {"running": False, "kind": "", "done": 0, "total": 0, "found": 0, "added": 0,
            "msg": "", "error": "", "stop": False, "token": 0, "started": 0.0, "uid": 0}
JOBS = {}        # номер задачи -> её состояние
USER_JOB = {}    # пользователь -> номер его последней задачи
TOKEN = [0]
MAX_JOBS = 4     # больше задач разом сервер не берёт
REV = [0]  # растёт при каждом изменении базы, чтобы окно знало, когда перечитать список


# ---------- база ----------

class Con(sqlite3.Connection):
    """Соединение, которое закрывается сразу после блока with. Обычное sqlite3 только
    сохраняет изменения, а файл держит открытым — на долгих задачах кончались дескрипторы."""
    def __exit__(self, kind, value, tb):
        try:
            return super().__exit__(kind, value, tb)
        finally:
            self.close()


def db():
    con = sqlite3.connect(DB_PATH, timeout=30, factory=Con)
    con.row_factory = sqlite3.Row
    con.execute("PRAGMA synchronous=NORMAL")  # вместе с WAL: запись в разы быстрее и так же надёжно
    con.execute("PRAGMA cache_size=-32000")   # 32 МБ кэша на соединение
    con.create_function("lc", 1, lambda v: (v or "").lower(), deterministic=True)  # lower() для кириллицы
    return con


COLUMNS = [
    ("name", "TEXT"), ("kind", "TEXT"), ("lat", "REAL"), ("lon", "REAL"), ("address", "TEXT"),
    ("city", "TEXT"), ("phone", "TEXT"), ("email", "TEXT"), ("website", "TEXT"), ("socials", "TEXT"),
    ("hours", "TEXT"), ("chain", "INTEGER DEFAULT 0"), ("site_state", "TEXT"),
    ("issues", "TEXT DEFAULT '[]'"), ("checked_at", "TEXT"), ("score", "INTEGER DEFAULT 0"),
    ("status", "TEXT DEFAULT 'new'"), ("note", "TEXT DEFAULT ''"), ("found_at", "TEXT"),
    # добавлено в версии 0.3
    ("found_site", "TEXT DEFAULT ''"), ("found_how", "TEXT DEFAULT ''"), ("searched_at", "TEXT"),
    ("wikidata", "TEXT DEFAULT ''"), ("cc", "TEXT DEFAULT ''"), ("hidden", "INTEGER DEFAULT 0"),
    ("instagram", "TEXT DEFAULT ''"), ("insta_at", "TEXT"),
    ("hidden_why", "TEXT DEFAULT ''"),
    ("ov_id", "TEXT DEFAULT ''"),  # совпавшая запись из Overture Maps
    ("area", "TEXT DEFAULT ''"),   # город, в поиске которого нашлось заведение (по нему — «мои города»)
    ("ov_conf", "REAL DEFAULT 0"),
    ("ov_src", "TEXT DEFAULT ''"),
    ("g_status", "TEXT DEFAULT ''"),  # что говорит Google: OPERATIONAL / CLOSED_TEMPORARILY / CLOSED_PERMANENTLY / NOT_FOUND
    ("g_at", "TEXT"),                 # когда проверяли в Google
    ("g_name", "TEXT DEFAULT ''"),    # как заведение называется в Google
    ("g_id", "TEXT DEFAULT ''"),      # id места в Google — по нему берём сайт и телефон
    ("g_det_at", "TEXT"),             # когда брали контакты из Google  # источники Overture через | : meta (страница Facebook), Microsoft, Foursquare...  # уверенность Overture, что место существует: от 0.5 — «подтверждено»
    ("social_check", "TEXT DEFAULT ''"),  # {"telegram": "ok"/"dead"/"?"} — живы ли ссылки на соцсети
    ("social_at", "TEXT"),
    ("osm_check", "INTEGER DEFAULT 0"),  # год последней проверки на месте по карте (check_date, survey:date)
    ("mobile", "TEXT DEFAULT ''"),        # мобильный номер в виде 380XXXXXXXXX — только на него есть мессенджеры
    ("phone_kind", "TEXT DEFAULT ''"),    # mobile / landline / bad / ''
    ("alive", "REAL DEFAULT 0"),          # итоговая оценка «заведение работает», 0..1
    ("cat", "TEXT DEFAULT ''"),    # ниша: ключ из CATEGORIES (food, beauty ...)
]


def init_db():
    """Создаёт базу, а в старой базе добавляет новые столбцы, не трогая найденное."""
    with DB_LOCK, db() as con:
        con.execute("CREATE TABLE IF NOT EXISTS places(id TEXT PRIMARY KEY)")
        con.execute("CREATE TABLE IF NOT EXISTS settings(key TEXT PRIMARY KEY, value TEXT)")
        have = {r["name"] for r in con.execute("PRAGMA table_info(places)")}
        for col, decl in COLUMNS:
            if col not in have:
                con.execute("ALTER TABLE places ADD COLUMN %s %s" % (col, decl))
        con.execute("CREATE INDEX IF NOT EXISTS places_state ON places(site_state)")
        # Индексы под частые выборки: список, поиск сайтов, проверка, Instagram.
        con.execute("CREATE INDEX IF NOT EXISTS places_state_hidden ON places(site_state, hidden, score)")
        con.execute("CREATE INDEX IF NOT EXISTS places_city ON places(city)")
        con.execute("CREATE INDEX IF NOT EXISTS places_name ON places(name)")
        con.execute("CREATE TABLE IF NOT EXISTS users(id INTEGER PRIMARY KEY AUTOINCREMENT, "
                    "login TEXT UNIQUE COLLATE NOCASE, pw TEXT, created TEXT)")
        con.execute("CREATE TABLE IF NOT EXISTS sessions(token TEXT PRIMARY KEY, uid INTEGER, expires REAL)")
        have_u = {r["name"] for r in con.execute("PRAGMA table_info(users)")}
        for col, decl in (("blocked", "INTEGER DEFAULT 0"), ("last_seen", "TEXT"), ("name", "TEXT DEFAULT ''"),
                          ("color", "TEXT DEFAULT ''"), ("status", "TEXT DEFAULT 'online'"),
                          ("status_text", "TEXT DEFAULT ''"), ("bio", "TEXT DEFAULT ''"), ("avatar", "BLOB"),
                          ("avatar_type", "TEXT DEFAULT ''"), ("avatar_v", "INTEGER DEFAULT 0"),
                          ("plan", "TEXT DEFAULT 'free'"), ("plan_until", "TEXT")):
            if col not in have_u:
                con.execute("ALTER TABLE users ADD COLUMN %s %s" % (col, decl))
        con.execute("CREATE TABLE IF NOT EXISTS marks(uid INTEGER, place_id TEXT, status TEXT DEFAULT 'new', "
                    "note TEXT DEFAULT '', hidden INTEGER DEFAULT 0, PRIMARY KEY(uid, place_id))")
        con.execute("CREATE INDEX IF NOT EXISTS marks_place ON marks(place_id)")
        con.execute("CREATE TABLE IF NOT EXISTS user_settings(uid INTEGER, key TEXT, value TEXT, PRIMARY KEY(uid, key))")
        con.execute("CREATE TABLE IF NOT EXISTS user_cities(uid INTEGER, city TEXT, PRIMARY KEY(uid, city))")
        con.execute("CREATE TABLE IF NOT EXISTS usage(uid INTEGER, day TEXT, kind TEXT, n INTEGER DEFAULT 0, "
                    "PRIMARY KEY(uid, day, kind))")
        con.execute("UPDATE places SET area=city WHERE coalesce(area,'')=''")
        con.execute("CREATE INDEX IF NOT EXISTS places_area ON places(area)")
        # заведение «принадлежит» всем городам, в поисках которых оно нашлось (соседние города пересекаются)
        con.execute("CREATE TABLE IF NOT EXISTS place_areas(place_id TEXT, area TEXT, PRIMARY KEY(place_id, area))")
        con.execute("CREATE INDEX IF NOT EXISTS place_areas_area ON place_areas(area)")
        con.execute("INSERT OR IGNORE INTO place_areas(place_id, area) SELECT id, area FROM places "
                    "WHERE coalesce(area,'')<>''")
        if "updated" not in {r["name"] for r in con.execute("PRAGMA table_info(marks)")}:
            con.execute("ALTER TABLE marks ADD COLUMN updated TEXT")
        if not con.execute("SELECT 1 FROM settings WHERE key='marks_moved'").fetchone():
            # Статусы, заметки и ручное «скрыть» раньше были общими — переносим их владельцу (uid 0).
            con.execute("""INSERT OR IGNORE INTO marks(uid, place_id, status, note, hidden)
                SELECT 0, id, COALESCE(status, 'new'), COALESCE(note, ''),
                       CASE WHEN hidden_why='скрыто вручную' THEN 1 ELSE 0 END FROM places
                WHERE COALESCE(status, 'new')<>'new' OR COALESCE(note, '')<>'' OR hidden_why='скрыто вручную'""")
            con.execute("UPDATE places SET hidden=0, hidden_why='' WHERE hidden_why='скрыто вручную'")
            con.execute("INSERT OR IGNORE INTO user_settings(uid, key, value) SELECT 0, key, value FROM settings "
                        "WHERE key IN ('my_name', 'offer', 'ui', 'lang')")
            con.execute("INSERT INTO settings(key, value) VALUES('marks_moved', '1')")
        if not con.execute("SELECT 1 FROM settings WHERE key='cities_moved'").fetchone():
            # До раздельных поисков все города были общими: владельцу (и версии на ПК) — все,
            # остальным — города, где у них уже есть статусы или заметки.
            con.execute("INSERT OR IGNORE INTO user_cities(uid, city) SELECT 0, area FROM places "
                        "WHERE coalesce(area,'')<>'' GROUP BY area")
            con.execute("INSERT OR IGNORE INTO user_cities(uid, city) SELECT 1, area FROM places "
                        "WHERE coalesce(area,'')<>'' GROUP BY area")
            con.execute("""INSERT OR IGNORE INTO user_cities(uid, city)
                SELECT DISTINCT m.uid, p.area FROM marks m JOIN places p ON p.id=m.place_id
                WHERE m.uid>1 AND coalesce(p.area,'')<>''""")
            con.execute("INSERT INTO settings(key, value) VALUES('cities_moved', '1')")
        if not con.execute("SELECT 1 FROM settings WHERE key='plans_moved'").fetchone():
            # подписки появились позже аккаунтов: у тех, кто уже был, ничего не обрезаем — им Ultra навсегда
            have = {r["name"] for r in con.execute("PRAGMA table_info(users)")}
            if "plan" in have:
                con.execute("UPDATE users SET plan='ultra', plan_until=NULL WHERE id<>1")
            con.execute("INSERT INTO settings(key, value) VALUES('plans_moved', '1')")
        if not con.execute("SELECT 1 FROM settings WHERE key='invite'").fetchone():
            con.execute("INSERT INTO settings(key, value) VALUES('invite', ?)", (secrets.token_hex(4),))
    # WAL: окно читает список, пока потоки пишут результаты, и никто никого не ждёт.
    with DB_LOCK:
        con = sqlite3.connect(DB_PATH, timeout=30)
        try:
            con.execute("PRAGMA journal_mode=WAL")
        finally:
            con.close()


def get_settings(uid=0):
    with db() as con:
        return {r["key"]: r["value"] for r in con.execute(
            "SELECT key, value FROM user_settings WHERE uid=?", (uid,))}


def global_setting(key):
    with db() as con:
        row = con.execute("SELECT value FROM settings WHERE key=?", (key,)).fetchone()
    return row["value"] if row else ""


# Заведение глазами конкретного человека: общие данные карты + его статус, заметка и «скрыть».
OWN_COLS = ("status", "note", "hidden", "hidden_why")
# Поля, которые нужны окну для списка: координаты, часы и служебное не гоняем — список в разы легче.
LIST_FIELDS = ("id", "name", "kind", "address", "city", "phone", "email", "socials", "site", "site_state", "issues",
               "status", "note", "hidden", "hidden_why", "instagram", "chain", "score", "found_how", "found_at",
               "checked_at", "searched_at", "map", "marked_at", "ov_conf", "social_check", "mobile", "phone_kind", "alive", "osm_check", "ov_src", "g_status", "g_at")


def map_link(row):
    if str(row["id"]).startswith("ov/"):
        return "https://www.google.com/maps/search/?api=1&query=%s,%s" % (row["lat"], row["lon"])
    return "https://www.openstreetmap.org/" + row["id"]


CATEGORY_KEYS = {c[0] for c in CATEGORIES} | {"other"}
# До заведения реально можно достучаться: есть телефон, почта или живая соцсеть кроме Facebook
# (страница в Facebook — чаще всего заброшенная, последний пост лет пять назад).
# И не все проверенные соцсети мёртвые при отсутствии телефона.
# можно написать в Telegram / Viber / WhatsApp: украинский мобильный или прямая ссылка на мессенджер
MESSENGER_SQL = ("(coalesce(mobile,'')<>'' OR socials LIKE '%telegram%' OR socials LIKE '%t.me/%' "
                 "OR socials LIKE '%viber%' OR socials LIKE '%whatsapp%' OR socials LIKE '%wa.me/%')")
REACHABLE_SQL = ("((coalesce(phone,'')<>'' AND coalesce(phone_kind,'')<>'bad') OR coalesce(email,'')<>'' OR coalesce(instagram,'')<>'' "
                 "OR socials LIKE '%instagram%' OR socials LIKE '%telegram%' OR socials LIKE '%viber%' "
                 "OR socials LIKE '%whatsapp%' OR socials LIKE '%tiktok%' OR socials LIKE '%taplink%' "
                 "OR socials LIKE '%linktr.ee%')"
                 " AND NOT (coalesce(phone,'')='' AND social_check LIKE '%\"dead\"%' AND social_check NOT LIKE '%\"ok\"%')")


def list_filter(q, uid=0):
    """Фильтры списка из окна -> условия SQL. Отдельно — условия без вкладки (для счётчиков вкладок)."""
    conds, args = [], []
    if AUTH:
        conds.append(MINE_SQL % int(uid))
    if q.get("hidden") != "1":
        conds.append("(hidden=0 OR (hidden_why IN ('закрылось','закрыто (отметка)') AND status<>'new'))")
    if q.get("chain") == "1":
        conds.append("chain=0")
    contact = q.get("contact", "")
    if contact == "phone":
        conds.append("coalesce(phone,'')<>''")
    elif contact == "any":
        conds.append("(coalesce(phone,'')<>'' OR coalesce(email,'')<>'' OR coalesce(socials,'')<>'' OR coalesce(instagram,'')<>'')")
    elif contact == "msg":
        conds.append(MESSENGER_SQL)
    elif contact == "insta":
        conds.append("(coalesce(instagram,'')<>'' OR socials LIKE '%instagram%')")
    if q.get("city"):
        conds.append("city=?")
        args.append(q["city"])
    site = q.get("site", "lead")
    if site == "lead":
        conds.append("site_state IN ('none','social')")
    elif site in ("none", "social", "found", "site"):
        conds.append("site_state=?")
        args.append(site)
    elif site == "bad":
        conds.append("coalesce(issues,'[]') NOT IN ('', '[]')")
    text = (q.get("text") or "").strip().lower().replace("%", "").replace("_", "")
    if text:
        conds.append("lc(name || ' ' || coalesce(address,'') || ' ' || coalesce(city,'') || ' ' || coalesce(phone,'')) LIKE ?")
        args.append("%" + text + "%")
    tab_conds, tab_args = list(conds), list(args)
    if q.get("status"):
        tab_conds.append("status=?")
        tab_args.append(q["status"])
    elif q.get("tab") == "base":
        tab_conds.append("status<>'new'")
    elif q.get("tab", "new") == "new":
        tab_conds.append("status='new'")
    # Актуальность по уверенности Overture: у заброшенных страниц (последний пост в 2017-м) она низкая
    if q.get("fresh") == "g":  # только те, что Google видит работающими
        for lst in (tab_conds, conds):
            lst.append("g_status='OPERATIONAL'")
            lst.append(REACHABLE_SQL)
    level = {"2": .7, "1": .5}.get(q.get("fresh") or "")
    if level:
        for lst in (tab_conds, conds):
            lst.append("coalesce(alive,0)>=%.2f" % level)
            lst.append(REACHABLE_SQL)
    niches = [c for c in (q.get("cats") or "").split(",") if c in CATEGORY_KEYS]
    if q.get("cats") and q.get("cats") != "all":
        mark = "cat IN (%s)" % ",".join("?" * len(niches)) if niches else "1=0"
        for lst, a in ((tab_conds, tab_args), (conds, args)):
            lst.append(mark)
            a.extend(niches)
    order = {"name": "lc(name)", "city": "city, score DESC", "new": "found_at DESC, score DESC"}.get(
        q.get("sort"), "score DESC, lc(name)")
    return tab_conds, tab_args, conds, args, order


def list_ids(uid, q):
    conds, args, _, _, order = list_filter(q, uid)
    where = (" WHERE " + " AND ".join(conds)) if conds else ""
    with db() as con:
        return set(r[0] for r in con.execute("SELECT id FROM (" + PLACE_SELECT + ")" + where, [uid] + args))
PLACE_SELECT = ("SELECT p.id, " + ", ".join("p." + c for c, _ in COLUMNS if c not in OWN_COLS) +
                """, COALESCE(m.status, 'new') AS status, COALESCE(m.note, '') AS note,
    CASE WHEN m.hidden=1 THEN 1 WHEN m.hidden=-1 THEN 0 ELSE p.hidden END AS hidden,
    CASE WHEN m.hidden=1 THEN 'скрыто вручную' WHEN m.hidden=-1 THEN '' ELSE p.hidden_why END AS hidden_why,
    m.updated AS marked_at
    FROM places p LEFT JOIN marks m ON m.place_id=p.id AND m.uid=? """)


def set_mark(con, uid, place_id, field, value):
    assert field in ("status", "note", "hidden")
    con.execute("INSERT OR IGNORE INTO marks(uid, place_id) VALUES(?, ?)", (uid, place_id))
    con.execute("UPDATE marks SET %s=? WHERE uid=? AND place_id=?" % field, (value, uid, place_id))
    if field == "status":  # когда заведение попало в «Базу»
        con.execute("UPDATE marks SET updated=? WHERE uid=? AND place_id=?",
                    (datetime.datetime.now().isoformat(timespec="seconds"), uid, place_id))


# ---------- вход ----------

def hash_pw(password, salt=None, rounds=240000):
    salt = salt or secrets.token_bytes(16)
    digest = hashlib.pbkdf2_hmac("sha256", password.encode("utf-8"), salt, rounds)
    return "pbkdf2$%d$%s$%s" % (rounds, salt.hex(), digest.hex())


def check_pw(password, stored):
    try:
        _, rounds, salt, digest = stored.split("$")
        calc = hashlib.pbkdf2_hmac("sha256", password.encode("utf-8"), bytes.fromhex(salt), int(rounds)).hex()
        return hmac.compare_digest(calc, digest)
    except (ValueError, AttributeError):
        return False


def token_key(token):
    return hashlib.sha256(token.encode("utf-8")).hexdigest()  # в базе лежит только отпечаток


def new_session(uid):
    token = secrets.token_urlsafe(32)
    with DB_LOCK, db() as con:
        con.execute("DELETE FROM sessions WHERE expires<?", (time.time(),))
        con.execute("INSERT INTO sessions(token, uid, expires) VALUES(?, ?, ?)",
                    (token_key(token), uid, time.time() + SESSION_DAYS * 86400))
    return token


def too_many_fails(ip):
    now = time.time()
    fails = [t for t in LOGIN_FAILS.get(ip, []) if now - t < 900]
    LOGIN_FAILS[ip] = fails
    return len(fails) >= 10


def login_user(login, password, ip):
    if too_many_fails(ip):
        raise ValueError("Слишком много попыток. Подождите 15 минут.")
    with db() as con:
        row = con.execute("SELECT id, pw, blocked FROM users WHERE login=?", (login,)).fetchone()
    if not row or not check_pw(password, row["pw"]):
        LOGIN_FAILS.setdefault(ip, []).append(time.time())
        raise ValueError("Неверный логин или пароль.")
    if row["blocked"]:
        raise ValueError("Доступ к аккаунту закрыт владельцем Zorko.")
    return row["id"]


SEEN = {}  # uid -> когда последний раз записали «был в сети» (пишем не чаще раза в 2 минуты)


# ---------- подписки: Free / Pro / Ultra ----------
# Подписку выдаёт владелец (на срок или навсегда), у каждого тарифа свои лимиты.
# -1 = без ограничений. Владелец может поменять числа в окне «Подписки».
PLAN_ORDER = ("free", "pro", "ultra")
PLAN_DEFAULTS = {
    "free": {"title": "Free", "price": "бесплатно", "scans_day": 3, "cities": 1, "checks_day": 1,
             "overture": False, "insta": False, "export": False, "google": False},
    "pro": {"title": "Pro", "price": "по договорённости", "scans_day": 30, "cities": 5, "checks_day": 5,
            "overture": True, "insta": False, "export": True, "google": False},
    "ultra": {"title": "Ultra", "price": "по договорённости", "scans_day": -1, "cities": 20, "checks_day": -1,
              "overture": True, "insta": True, "export": True, "google": True},
}
OWNER_PLAN = {"title": "Владелец", "price": "", "scans_day": -1, "cities": 20, "checks_day": -1,
              "overture": True, "insta": True, "export": True, "google": True}
PLAN_NUM = ("scans_day", "cities", "checks_day")
PLAN_BOOL = ("overture", "insta", "export", "google")


def plans_table():
    try:
        saved = json.loads(global_setting("plans") or "{}")
    except ValueError:
        saved = {}
    return {k: dict(PLAN_DEFAULTS[k], **{f: v for f, v in (saved.get(k) or {}).items() if f in PLAN_DEFAULTS[k]})
            for k in PLAN_ORDER}


def save_plans(data):
    out = {}
    for k in PLAN_ORDER:
        src, cur = (data or {}).get(k) or {}, {}
        for f in PLAN_NUM:
            if f in src:
                v = int(src[f])
                if v < -1 or v > 100000:
                    raise ValueError("Лимит должен быть от -1 (без ограничений) до 100000.")
                cur[f] = (20 if v == -1 else max(1, min(v, 20))) if f == "cities" else v
        for f in PLAN_BOOL:
            if f in src:
                cur[f] = bool(src[f])
        if "price" in src:
            cur["price"] = str(src["price"]).strip()[:40]
        out[k] = cur
    with DB_LOCK, db() as con:
        con.execute("INSERT INTO settings(key, value) VALUES('plans', ?) "
                    "ON CONFLICT(key) DO UPDATE SET value=excluded.value", (json.dumps(out, ensure_ascii=False),))


def user_plan(uid):
    """-> (ключ тарифа, до какого числа или None, лимиты)."""
    if not AUTH or uid == 1:
        return "owner", None, dict(OWNER_PLAN)
    with db() as con:
        row = con.execute("SELECT plan, plan_until FROM users WHERE id=?", (uid,)).fetchone()
    key = (row["plan"] if row else "") or "free"
    until = row["plan_until"] if row else None
    if key not in PLAN_DEFAULTS:
        key = "free"
    if key != "free" and until and until < datetime.datetime.now().isoformat(timespec="seconds"):
        key, until = "free", None  # срок вышел — обратно на Free
    return key, (until if key != "free" else None), plans_table()[key]


def used_today(uid, kind):
    with db() as con:
        row = con.execute("SELECT n FROM usage WHERE uid=? AND day=? AND kind=?",
                          (uid, datetime.date.today().isoformat(), kind)).fetchone()
    return row["n"] if row else 0


def need_quota(uid, kind, field, what):
    key, _until, plan = user_plan(uid)
    limit = plan[field]
    if limit >= 0 and used_today(uid, kind) >= limit:
        raise ValueError("Лимит тарифа %s: %s — %d в день. Завтра лимит обновится, или попросите владельца "
                         "выдать тариф выше." % (plan["title"], what, limit))


def count_use(uid, kind):
    with DB_LOCK, db() as con:
        con.execute("INSERT INTO usage(uid, day, kind, n) VALUES(?, ?, ?, 1) ON CONFLICT(uid, day, kind) "
                    "DO UPDATE SET n=n+1", (uid, datetime.date.today().isoformat(), kind))


def need_feature(uid, field, what):
    key, _until, plan = user_plan(uid)
    if not plan[field]:
        raise ValueError("%s нет в тарифе %s. Попросите владельца выдать тариф выше." % (what, plan["title"]))


def grant_plan(uid, plan, days):
    if uid == 1:
        raise ValueError("У владельца и так всё без ограничений.")
    if plan not in PLAN_DEFAULTS:
        raise ValueError("Нет такого тарифа.")
    with DB_LOCK, db() as con:
        row = con.execute("SELECT plan, plan_until FROM users WHERE id=?", (uid,)).fetchone()
        if not row:
            raise ValueError("Нет такого пользователя.")
        now = datetime.datetime.now()
        if plan == "free" or days <= 0:
            until = None  # Free или «навсегда»
        else:
            start = now
            if row["plan"] == plan and row["plan_until"]:
                try:  # продление того же тарифа: дни прибавляются к оставшимся
                    start = max(now, datetime.datetime.fromisoformat(row["plan_until"]))
                except ValueError:
                    pass
            until = (start + datetime.timedelta(days=days)).isoformat(timespec="seconds")
        con.execute("UPDATE users SET plan=?, plan_until=? WHERE id=?", (plan, until, uid))


def plan_info(uid):
    key, until, plan = user_plan(uid)
    return {"plan": key, "until": until, "limits": plan,
            "used": {"scan": used_today(uid, "scan"), "check": used_today(uid, "check")}}


def users_list():
    with db() as con:
        rows = con.execute("""SELECT u.id, u.login, u.created, u.last_seen, coalesce(u.blocked, 0) AS blocked,
            (SELECT COUNT(*) FROM marks m WHERE m.uid=u.id AND m.status<>'new') AS worked
            FROM users u ORDER BY u.id""").fetchall()
    out = []
    for r in rows:
        key, until, _plan = user_plan(r["id"])
        out.append(dict(r, plan=key, plan_until=until))
    return out


# ---------- профили, как в Discord ----------
STATUSES_ME = ("online", "idle", "dnd", "invisible")


def presence(row):
    """Что видят другие: online / idle / dnd / offline. Невидимка для других — не в сети."""
    seen = row["last_seen"]
    if not seen:
        return "offline"
    try:
        age = time.time() - datetime.datetime.fromisoformat(seen).timestamp()
    except ValueError:
        return "offline"
    st = row["status"] or "online"
    if st == "invisible" or age > 300:
        return "offline"
    return st if st in ("idle", "dnd") else "online"


def members_list(viewer):
    with db() as con:
        rows = con.execute("""SELECT u.id, u.login, u.name, u.color, u.status, u.status_text, u.bio, u.created,
            u.last_seen, coalesce(u.blocked, 0) AS blocked, u.avatar_type, u.avatar_v,
            (SELECT COUNT(*) FROM marks m WHERE m.uid=u.id AND m.status<>'new') AS worked
            FROM users u ORDER BY u.id""").fetchall()
    out = []
    for r in rows:
        if r["blocked"] and viewer != 1:
            continue  # закрытых видит только владелец
        st = presence(r)
        if r["id"] == viewer and (r["status"] or "online") == "invisible":
            st = "invisible"
        out.append({"id": r["id"], "login": r["login"], "name": r["name"] or r["login"], "color": r["color"] or "",
                    "status": st, "status_text": r["status_text"] or "", "bio": r["bio"] or "",
                    "created": r["created"], "worked": r["worked"], "me": r["id"] == viewer,
                    "owner": r["id"] == 1, "blocked": bool(r["blocked"]),
                    "my_status": (r["status"] or "online") if r["id"] == viewer else "",
                    "plan": user_plan(r["id"])[0],
                    "avatar": ("/api/avatar?id=%d&v=%d" % (r["id"], r["avatar_v"] or 0)) if r["avatar_type"] else ""})
    rank = {"online": 0, "dnd": 1, "idle": 2, "invisible": 3, "offline": 4}
    out.sort(key=lambda u: (rank.get(u["status"], 5), u["name"].lower()))
    return out


def save_profile(uid, d):
    upd = {}
    if "name" in d:
        upd["name"] = re.sub(r"\s+", " ", str(d["name"])).strip()[:32]
    if "color" in d:
        color = str(d["color"] or "")
        if color and not re.match(r"^#[0-9a-fA-F]{6}$", color):
            raise ValueError("Цвет: нужен формат #RRGGBB.")
        upd["color"] = color
    if "status" in d:
        if d["status"] not in STATUSES_ME:
            raise ValueError("Неизвестный статус.")
        upd["status"] = d["status"]
    if "status_text" in d:
        upd["status_text"] = str(d["status_text"]).strip()[:80]
    if "bio" in d:
        upd["bio"] = str(d["bio"]).strip()[:300]
    if "avatar" in d and d["avatar"] is not None:
        if not d["avatar"]:
            upd.update(avatar=None, avatar_type="", avatar_v=int(time.time()))
        else:
            m = re.match(r"^data:image/(png|jpeg|webp);base64,([A-Za-z0-9+/=]+)$", str(d["avatar"]))
            if not m:
                raise ValueError("Аватар: нужна картинка PNG, JPEG или WebP.")
            raw = base64.b64decode(m.group(2))
            ok = (raw[:8] == b"\x89PNG\r\n\x1a\n" or raw[:3] == b"\xff\xd8\xff" or
                  (raw[:4] == b"RIFF" and raw[8:12] == b"WEBP"))
            if not ok or len(raw) > 200000:
                raise ValueError("Аватар не подошёл: нужна картинка до 200 КБ.")
            upd.update(avatar=raw, avatar_type="image/" + m.group(1), avatar_v=int(time.time()))
    if upd:
        with DB_LOCK, db() as con:
            con.execute("UPDATE users SET " + ", ".join(k + "=?" for k in upd) + " WHERE id=?",
                        list(upd.values()) + [uid])


def set_blocked(uid, block):
    if uid == 1:
        raise ValueError("Владельца заблокировать нельзя.")
    with DB_LOCK, db() as con:
        if not con.execute("SELECT 1 FROM users WHERE id=?", (uid,)).fetchone():
            raise ValueError("Нет такого пользователя.")
        con.execute("UPDATE users SET blocked=? WHERE id=?", (1 if block else 0, uid))
        if block:
            con.execute("DELETE FROM sessions WHERE uid=?", (uid,))  # сразу выкидываем из всех сессий


def register_user(login, password, invite, ip):
    if too_many_fails(ip):
        raise ValueError("Слишком много попыток. Подождите 15 минут.")
    if not hmac.compare_digest(invite.strip().lower().encode(), global_setting("invite").lower().encode()):
        LOGIN_FAILS.setdefault(ip, []).append(time.time())
        raise ValueError("Неверный код приглашения.")
    if not re.match(r"^[A-Za-z0-9_.\-]{3,32}$", login):
        raise ValueError("Логин: 3–32 символа, латиница, цифры, точка, дефис или _.")
    if len(password) < 8:
        raise ValueError("Пароль: не короче 8 символов.")
    with DB_LOCK, db() as con:
        if con.execute("SELECT 1 FROM users WHERE login=?", (login,)).fetchone():
            raise ValueError("Такой логин уже занят.")
        uid = con.execute("INSERT INTO users(login, pw, created) VALUES(?, ?, ?)",
                          (login, hash_pw(password), datetime.datetime.now().isoformat(timespec="seconds"))).lastrowid
        if uid == 1:  # первый — владелец: ему достаются статусы и подпись, что были до аккаунтов
            con.execute("UPDATE OR IGNORE marks SET uid=1 WHERE uid=0")
            con.execute("UPDATE OR IGNORE user_settings SET uid=1 WHERE uid=0")
            con.execute("INSERT OR IGNORE INTO user_cities(uid, city) SELECT 1, city FROM user_cities WHERE uid=0")
    return uid


def bump():
    REV[0] += 1


# ---------- сеть ----------

def http_get(url, data=None, timeout=60):
    req = urllib.request.Request(url, data=data, headers={"User-Agent": UA, "Accept-Language": "ru,uk,en"})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.read()


def geocode(city):
    """Город -> (название, код страны, юг, север, запад, восток)."""
    qs = urllib.parse.urlencode({"q": city, "format": "jsonv2", "limit": 5,
                                 "accept-language": "uk,ru,en", "addressdetails": 1})
    items = json.loads(http_get(NOMINATIM + "?" + qs, timeout=30).decode("utf-8"))
    if not items:
        raise ValueError("Город «%s» не найден. Проверьте написание." % city)
    good = ("city", "town", "village", "hamlet", "municipality", "administrative", "suburb", "borough")
    item = next((i for i in items if i.get("type") in good or i.get("addresstype") in good), items[0])
    s, n, w, e = [float(x) for x in item["boundingbox"]]
    side = max((n - s) * 111.0, (e - w) * 111.0 * math.cos(math.radians((s + n) / 2)))
    if side > MAX_SIDE_KM:
        raise ValueError("«%s» — слишком большая область (%d км). Укажите город или район." % (city, side))
    cc = ((item.get("address") or {}).get("country_code") or "").lower()
    return item.get("display_name", city).split(",")[0].strip(), cc, s, n, w, e


def make_cells(s, n, w, e, km):
    """Режет область на квадраты примерно km x km, ближние к центру идут первыми."""
    km = max(0.5, float(km))
    while True:
        lat_step = km / 111.0
        lon_step = km / (111.0 * max(0.2, math.cos(math.radians((s + n) / 2))))
        rows = max(1, math.ceil((n - s) / lat_step))
        cols = max(1, math.ceil((e - w) / lon_step))
        if rows * cols <= MAX_CELLS:
            break
        km *= 1.25
    cells = []
    for i in range(rows):
        for j in range(cols):
            cells.append((s + i * lat_step, w + j * lon_step,
                          min(n, s + (i + 1) * lat_step), min(e, w + (j + 1) * lon_step)))
    cy, cx = (s + n) / 2, (w + e) / 2
    cells.sort(key=lambda c: ((c[0] + c[2]) / 2 - cy) ** 2 + ((c[1] + c[3]) / 2 - cx) ** 2)
    return cells


def overpass(filters, s, w, n, e, alive=lambda: True, attempts=None, timeout=120, server_timeout=180,
             hedge=None, only=None, wait=None, note=None):
    """Один запрос к серверам карт.

    Серверы бесплатные и часто перегружены. Поэтому:
      * если зеркало молчит дольше hedge секунд, параллельно спрашиваем следующее
        и берём ответ, который придёт первым;
      * если зеркало ответило «очередь полна» (429/502/503/504), оно живое: через несколько
        секунд спрашиваем его снова, а не списываем;
      * зеркало, которое не отвечает совсем, в этом запросе больше не трогаем;
      * всё вместе ждём не дольше wait секунд.
    only — спросить только это зеркало (для «Проверить связь»)."""
    hedge = HEDGE_SECONDS if hedge is None else hedge
    wait = (timeout + 30) if wait is None else wait
    parts = "".join("nwr%s(%.6f,%.6f,%.6f,%.6f);" % (f, s, w, n, e) for f in filters)
    query = "[out:json][timeout:%d];(" % server_timeout + parts + ");out center tags;"
    body = urllib.parse.urlencode({"data": query}).encode("utf-8")
    if only is not None:
        order = [only]
    else:
        count = len(OVERPASS) if attempts is None else max(1, min(attempts, len(OVERPASS)))
        order = [(OVERPASS_NEXT[0] + k) % len(OVERPASS) for k in range(count)]
    answers = queue.Queue()
    flying, dead, retry_at, busy_count = set(), set(), {}, {}
    state = {"last_start": 0.0, "next": 0}
    deadline = time.time() + wait
    last = None

    def ask(index):
        try:
            answers.put(("ok", index, http_get(OVERPASS[index], data=body,
                                               timeout=max(5, min(timeout, deadline - time.time())))))
        except Exception as err:
            answers.put(("err", index, err))

    def launch(index):
        flying.add(index)
        retry_at.pop(index, None)
        state["last_start"] = time.time()
        threading.Thread(target=ask, args=(index,), daemon=True).start()

    def fresh():
        """Следующее зеркало, которое ещё не спрашивали в этом запросе."""
        while state["next"] < len(order):
            index = order[state["next"]]
            state["next"] += 1
            if index not in dead and index not in flying:
                return index
        return None

    launch(fresh())
    while True:
        if not alive():
            raise RuntimeError("stopped")
        now = time.time()
        if now > deadline:
            raise RuntimeError("сервер карт не ответил: %s" % (last or "очередь не дошла"))
        for index, at in list(retry_at.items()):  # занятые зеркала спрашиваем снова
            if now >= at and index not in flying:
                launch(index)
        if not flying and not retry_at:
            index = fresh()
            if index is None:
                raise RuntimeError("сервер карт не ответил: %s" % last)
            launch(index)
        try:
            kind, index, payload = answers.get(timeout=0.5)
        except queue.Empty:
            if time.time() - state["last_start"] > hedge:  # молчат долго: зовём ещё одно зеркало
                index = fresh()
                if index is not None:
                    launch(index)
                else:
                    state["last_start"] = time.time()
            continue
        flying.discard(index)
        if kind == "ok":
            try:
                elements = json.loads(payload.decode("utf-8")).get("elements", [])
            except ValueError as err:
                last = err
                dead.add(index)
                continue
            OVERPASS_NEXT[0] = index  # это зеркало работает, с него и начнём в следующий раз
            return elements
        last = payload
        code = getattr(payload, "code", None)
        if code in BUSY_CODES:
            busy_count[index] = busy_count.get(index, 0) + 1
            retry_at[index] = time.time() + min(15, 3 + 2 * busy_count[index])
            if note:
                note("Серверы карт перегружены, стою в очереди: прошло %d с" % (time.time() - deadline + wait))
            index = fresh()  # пока ждём, спросим и следующее зеркало
            if index is not None:
                launch(index)
        else:
            dead.add(index)  # не отвечает совсем или ответил ошибкой — в этом запросе не трогаем


def own_map(filters, box, timeout=90):
    """Запрос к своему серверу карт. None — если он недоступен (тогда идём на зеркала)."""
    s, w, n, e = box
    parts = "".join("nwr%s(%.6f,%.6f,%.6f,%.6f);" % (f, s, w, n, e) for f in filters)
    query = "[out:json][timeout:%d];(" % timeout + parts + ");out center tags;"
    try:
        raw = http_get(OWN_OVERPASS, data=urllib.parse.urlencode({"data": query}).encode("utf-8"),
                       timeout=timeout + 15)
        data = json.loads(raw.decode("utf-8"))
        if "remark" in data and not data.get("elements"):
            return None  # сервер ответил ошибкой (например, тайм-аут) — пусть решают зеркала
        return data.get("elements", [])
    except Exception:
        return None


def ask_map(filters, box, alive, report, timeout, hedge, max_wait, note=None, cc=""):
    """Серверы карт бесплатные и часто перегружены. Ждём очередь с нарастающей паузой
    и говорим человеку, что происходит, вместо того чтобы молча стоять."""
    if OWN_OVERPASS and cc in OWN_COUNTRIES:
        own = own_map(filters, box)
        if own is not None:
            return own
    started = time.time()
    attempt = 0
    last = None
    while alive():
        attempt += 1
        try:
            return overpass(filters, box[0], box[1], box[2], box[3], alive=alive, timeout=timeout,
                            hedge=hedge, note=note,
                            wait=max(20, min(timeout + 30, started + max_wait - time.time())))
        except RuntimeError as err:
            last = err
            if "stopped" in str(err) or not alive() or time.time() + 4 > started + max_wait:
                break
            wait = min(30, 4 * attempt)
            report(attempt, int(time.time() - started), wait)
            end = time.time() + wait
            while time.time() < end and alive():
                time.sleep(0.2)
    raise last or RuntimeError("stopped")


def split_box(box):
    """Делит участок на четыре части."""
    s, w, n, e = box
    ms, mw = (s + n) / 2, (w + e) / 2
    return [(s, w, ms, mw), (s, mw, ms, e), (ms, w, n, mw), (ms, mw, n, e)]


def ping_servers(token=None):
    """Проверяет связь с сервером городов и со всеми зеркалами карты."""
    lines = []
    ok = False
    try:
        http_get(NOMINATIM + "?q=Lviv&format=jsonv2&limit=1", timeout=15)
        lines.append("поиск городов: отвечает")
    except Exception:
        lines.append("поиск городов: НЕ отвечает")
    INSTA_OFF[0] = ""
    try:
        got = instagram_name("instagram")
        lines.append("Instagram: %s" % ("профили читаются" if got else "страницы профилей не читаются"))
    except Exception:
        lines.append("Instagram: не отвечает")
    for index, url in enumerate(OVERPASS):
        host = urllib.parse.urlparse(url).hostname
        if token is not None:
            setj(token, msg="Проверяю %s" % host, done=index)
        start = time.time()
        try:
            overpass(['["amenity"="cafe"]'], 49.838, 24.028, 49.842, 24.034,
                     only=index, timeout=25, server_timeout=20, wait=40)
            lines.append("%s: отвечает (%.0f с)" % (host, time.time() - start))
            ok = True
        except Exception:
            lines.append("%s: не отвечает" % host)
        if token is not None and not alive(token):
            return lines, ok
    return lines, ok


# ---------- разбор заведений ----------

def normalize_url(url):
    url = (url or "").strip()
    if url and not re.match(r"^https?://", url, re.I):
        url = "http://" + url
    return url


def host_of(url):
    return (urllib.parse.urlparse(normalize_url(url)).hostname or "").lower()


def is_social(url):
    host = host_of(url)
    return any(host == h or host.endswith("." + h) for h in SOCIAL_HOSTS)


def site_state(website):
    if not website:
        return "none"
    return "social" if is_social(website) else "site"


def normalize_name(name):
    """«Кофейня "Зерно"» и «кофейня зерно» -> один и тот же ключ."""
    return re.sub(r"[^0-9a-zа-яёіїєґ]+", "", (name or "").lower())


def meters(lat1, lon1, lat2, lon2):
    dy = (lat1 - lat2) * 111000.0
    dx = (lon1 - lon2) * 111000.0 * math.cos(math.radians((lat1 + lat2) / 2))
    return math.hypot(dx, dy)


def score_place(p):
    """Приоритет 0-100: выше те, кому сайт нужнее и с кем есть как связаться."""
    state = p.get("site_state") or "none"
    issues = p.get("issues") or []
    if isinstance(issues, str):
        issues = json.loads(issues or "[]")
    phone, email = p.get("phone"), p.get("email")
    socials = p.get("socials")
    if state == "none":
        score = 60
    elif state == "social":
        score = 45
    elif state == "found":
        score = 18 + min(12, 6 * len(issues))  # сайт есть, но мы его нашли сами
    else:
        score = 10 + min(25, 8 * len(issues))
    online = bool(email or socials or p.get("instagram") or state == "social")
    score += 25 if phone else 0
    score += 10 if online else 0
    score += 5 if p.get("address") else 0
    if not (phone or online):
        score -= 15  # написать некуда
    if p.get("chain"):
        score -= 40  # сетевым заведениям сайт делает головной офис
    kind = p.get("phone_kind")
    if kind == "mobile":
        score += 8   # можно сразу в мессенджер
    elif kind == "bad" and not (email or socials or p.get("instagram")):
        score -= 25  # номер битый, а больше связаться не через что
    if p.get("alive") is not None:
        score += round((float(p.get("alive") or 0) - .5) * 30)  # живые выше, сомнительные ниже
    return max(0, min(100, score))


# ---------- качество лида: телефон, «живость», приоритет ----------
UA_MOBILE = {"39", "50", "63", "66", "67", "68", "73", "89", "91", "92", "93", "94", "95", "96", "97", "98", "99"}


def phone_info(raw):
    """-> (вид, мобильный 380XXXXXXXXX). Вид: mobile / landline / bad / '' (номера нет).
    Мессенджеры (Telegram, Viber, WhatsApp) бывают только на мобильных."""
    kinds, mobile = [], ""
    for part in re.split(r"[;,]|\s{2,}", raw or ""):
        d = re.sub(r"\D", "", part)
        if not d:
            continue
        if d.startswith("380") and len(d) == 12:
            nat = d[3:]
        elif d.startswith("80") and len(d) == 11:
            nat = d[2:]
        elif d.startswith("0") and len(d) == 10:
            nat = d[1:]
        elif len(d) == 9:
            nat = d
        elif len(d) >= 11 and not d.startswith("38"):
            kinds.append("foreign")  # иностранный номер — считаем рабочим, но без украинских правил
            continue
        else:
            kinds.append("bad")
            continue
        if nat[:2] in UA_MOBILE:
            kinds.append("mobile")
            mobile = mobile or "380" + nat
        elif nat[0] in "3456" or nat.startswith("80"):  # городские и бесплатные линии 0 800
            kinds.append("landline")
        else:
            kinds.append("bad")
    for k in ("mobile", "foreign", "landline", "bad"):
        if k in kinds:
            return ("landline" if k == "foreign" else k), mobile
    return "", ""


def alive_score(r):
    """Насколько вероятно, что заведение сейчас работает (0..1): свежая база Overture,
    недавняя проверка на месте по карте, живые Telegram/сайт, отметка «закрыто»."""
    if r["hidden_why"] in ("закрылось", "закрыто (отметка)"):
        return 0.0
    g = r["g_status"] or ""
    if g == "CLOSED_PERMANENTLY":
        return 0.0
    if g == "OPERATIONAL":
        return 0.95  # Google видит заведение работающим — самое надёжное, что у нас есть
    a = float(r["ov_conf"] or 0)
    src = [x for x in (r["ov_src"] or "").split("|") if x]
    if src and all(x == "meta" for x in src):
        # заведение известно только по странице Facebook: страницы живут годами после закрытия,
        # поэтому без другого подтверждения в «самые надёжные» (от 0.7) не попадает
        a = min(a, .6)
    year = int(r["osm_check"] or 0)
    if year >= 2024:
        a = max(a, .85)
    elif year >= 2022:
        a = max(a, .65)
    try:
        sc = json.loads(r["social_check"] or "{}")
    except ValueError:
        sc = {}
    if any(v == "ok" for v in sc.values()):
        a = max(a, .75) if a >= .3 else max(a, .6)
    if sc and all(v == "dead" for v in sc.values() if v != "?") and any(v == "dead" for v in sc.values()):
        a *= .5  # все проверенные соцсети удалены
    if g == "CLOSED_TEMPORARILY":
        a = min(a, .3)
    elif g == "NOT_FOUND":
        a = min(a, .45)  # на Google Картах такого заведения нет
    return round(min(a, 1.0), 3)


def rescore(con=None):
    """Пересчитывает телефоны, «живость» и приоритет у всех заведений (быстро, ~1 с на 70 тыс.)."""
    def work(c):
        rows = c.execute("SELECT id, phone, email, socials, instagram, site_state, issues, address, chain, "
                         "ov_conf, ov_src, osm_check, social_check, hidden_why, g_status FROM places").fetchall()
        upd = []
        for r in rows:
            kind, mobile = phone_info(r["phone"])
            alive = alive_score(r)
            p = dict(r, phone_kind=kind, mobile=mobile, alive=alive)
            upd.append((kind, mobile, alive, score_place(p), r["id"]))
        c.executemany("UPDATE places SET phone_kind=?, mobile=?, alive=?, score=? WHERE id=?", upd)
        c.execute("CREATE INDEX IF NOT EXISTS places_alive ON places(alive)")
    if con is not None:
        work(con)
    else:
        with DB_LOCK, db() as c:
            work(c)
    bump()


# Частые виды магазинов, которые иначе показывались бы по-английски.
KIND_RU.setdefault('supermarket', 'супермаркет')
KIND_RU.setdefault('convenience', 'продукты')
KIND_RU.setdefault('hardware', 'хозтовары')
KIND_RU.setdefault('clothes', 'одежда')
KIND_RU.setdefault('pawnbroker', 'ломбард')
KIND_RU.setdefault('shoes', 'обувь')
KIND_RU.setdefault('mobile_phone', 'телефоны')
KIND_RU.setdefault('electronics', 'электроника')
KIND_RU.setdefault('furniture', 'мебель')
KIND_RU.setdefault('doityourself', 'стройматериалы')
KIND_RU.setdefault('variety_store', 'товары для дома')
KIND_RU.setdefault('pet', 'зоомагазин')
KIND_RU.setdefault('gift', 'подарки')
KIND_RU.setdefault('books', 'книги')
KIND_RU.setdefault('stationery', 'канцтовары')
KIND_RU.setdefault('kiosk', 'киоск')
KIND_RU.setdefault('department_store', 'универмаг')
KIND_RU.setdefault('chemist', 'бытовая химия')
KIND_RU.setdefault('computer', 'компьютеры')
KIND_RU.setdefault('fabric', 'ткани')
KIND_RU.setdefault('garden_centre', 'садовый центр')
KIND_RU.setdefault('farm', 'фермерский магазин')
KIND_RU.setdefault('household_linen', 'текстиль')
KIND_RU.setdefault('bed', 'товары для сна')
KIND_RU.setdefault('kitchen', 'кухни')
KIND_RU.setdefault('interior_decoration', 'декор')
KIND_RU.setdefault('lighting', 'освещение')
KIND_RU.setdefault('paint', 'краски')
KIND_RU.setdefault('trade', 'оптовая торговля')
KIND_RU.setdefault('second_hand', 'секонд-хенд')
KIND_RU.setdefault('boutique', 'бутик')
KIND_RU.setdefault('bag', 'сумки')
KIND_RU.setdefault('baby_goods', 'детские товары')
KIND_RU.setdefault('frozen_food', 'заморозка')
KIND_RU.setdefault('nuts', 'орехи')
KIND_RU.setdefault('water', 'вода')
KIND_RU.setdefault('wine', 'вино')
KIND_RU.setdefault('tobacco', 'табак')
KIND_RU.setdefault('e-cigarette', 'вейп-шоп')
KIND_RU.setdefault('car_parts', 'автозапчасти')
KIND_RU.setdefault('tyres', 'шины')
KIND_RU.setdefault('appliance', 'бытовая техника')
KIND_RU.setdefault('general', 'магазин')
KIND_RU.setdefault('public_bath', 'баня')
KIND_RU.setdefault('money_lender', 'кредиты')
KIND_RU.setdefault('bookmaker', 'букмекер')
KIND_RU.setdefault('lottery', 'лотерея')
KIND_RU.setdefault('fireplace', 'камины')
KIND_RU.setdefault('doors', 'двери')
KIND_RU.setdefault('windows', 'окна')
KIND_RU.setdefault('flooring', 'напольные покрытия')
KIND_RU.setdefault('tiles', 'плитка')
KIND_RU.setdefault('bathroom_furnishing', 'сантехника')
KIND_RU.setdefault('medical_supply', 'медтовары')


def _cat_rule(f):
    m = re.match(r'\["([^"]+)"(?:(=|~)"([^"]*)")?\]', f)
    key, op, val = m.groups()
    if op == "~":
        return key, re.compile(val)
    if op == "=":
        return key, re.compile("^" + re.escape(val) + "$")
    return key, None


CAT_RULES = [(key, [_cat_rule(f) for f in flt]) for key, _title, flt in CATEGORIES]


def osm_cat(tags):
    """Ниша заведения по его тегам — по тем же правилам, по которым его ищут."""
    for key, rules in CAT_RULES:
        for tag, rx in rules:
            value = tags.get(tag)
            if value and (rx is None or rx.search(value)):
                return key
    return "other"


def guess_cat(kind, place_id):
    """Ниша для заведений, сохранённых до появления ниш: по виду («кафе», «аптека»)."""
    if str(place_id).startswith("ov/"):
        raw = next((k for k, v in OV_KIND.items() if v == kind), (kind or "").replace(" ", "_"))
        return ov_category(raw, "") or "other"
    raw = next((k for k, v in KIND_RU.items() if v == kind), kind or "")
    for key, rules in CAT_RULES:
        for _tag, rx in rules:
            if rx is not None and rx.search(raw):
                return key
    return "shops" if raw else "other"  # всё прочее из карты попало в поиск через «магазины»


def osm_check_year(tags):
    """Год, когда участники карты в последний раз проверяли заведение на месте."""
    best = 0
    for key in ("check_date", "survey:date", "check_date:opening_hours", "survey_date", "source:date"):
        m = re.match(r"^\s*((?:19|20)\d\d)", tags.get(key) or "")
        if m:
            best = max(best, int(m.group(1)))
    return best


def parse_element(el):
    tags = el.get("tags") or {}
    name = tags.get("name") or tags.get("name:ru") or tags.get("name:uk") or tags.get("name:en")
    lat = el.get("lat", (el.get("center") or {}).get("lat"))
    lon = el.get("lon", (el.get("center") or {}).get("lon"))
    if not name or lat is None or lon is None:
        return None
    kind = next((tags[k] for k in ("amenity", "shop", "tourism", "leisure", "healthcare", "office", "craft")
                 if tags.get(k)), "")
    street = " ".join(x for x in (tags.get("addr:street"), tags.get("addr:housenumber")) if x)
    website = ""
    for key in ("website", "contact:website", "url", "contact:url", "website:menu", "operator:website",
                "brand:website", "contact:webpage"):
        if tags.get(key):
            website = tags[key].split(";")[0].strip()
            break
    socials = []
    for key in ("instagram", "facebook", "telegram", "viber", "whatsapp", "vk", "tiktok", "youtube"):
        val = tags.get("contact:" + key) or tags.get(key)
        if val:
            socials.append("%s: %s" % (key, val.split(";")[0].strip()))
    phone = ""
    for key in ("phone", "contact:phone", "contact:mobile", "mobile", "phone:mobile"):
        if tags.get(key):
            phone = tags[key].strip()
            break
    email = (tags.get("email") or tags.get("contact:email") or "").split(";")[0].strip()
    insta = (tags.get("contact:instagram") or tags.get("instagram") or "").strip()
    qid = (tags.get("wikidata") or tags.get("brand:wikidata") or "").strip()
    return {
        "id": "%s/%s" % (el.get("type"), el.get("id")),
        "name": name.strip()[:160], "kind": KIND_RU.get(kind, kind), "lat": lat, "lon": lon,
        "address": street, "city": tags.get("addr:city", ""), "phone": phone, "email": email,
        "website": website, "socials": "; ".join(socials), "hours": tags.get("opening_hours", ""),
        "chain": 1 if (tags.get("brand") or tags.get("brand:wikidata")) else 0,
        "site_state": site_state(website),
        "instagram": instagram_handle(insta),
        "wikidata": qid if re.match(r"^Q\d+$", qid) else "",
        "cat": osm_cat(tags),
        "osm_check": osm_check_year(tags),
    }


def save_places(elements, city, cc):
    """Сохраняет найденное. Статусы, заметки и найденные сайты у известных заведений не трогает."""
    added, touched, checks = 0, [], []
    now = datetime.datetime.now().isoformat(timespec="seconds")
    with DB_LOCK, db() as con:
        for el in elements:
            p = parse_element(el)
            if not p:
                continue
            p["city"] = p["city"] or city
            p["cc"] = cc
            touched.append((city, p["cat"], p["id"]))
            checks.append((p["osm_check"], p["id"]))
            old = con.execute("SELECT issues, website, found_site FROM places WHERE id=?", (p["id"],)).fetchone()
            if old is None:
                # дубль: то же название в пределах 150 метров (точка и здание отмечены дважды)
                dup = None
                for row in con.execute(
                        "SELECT id, name, lat, lon FROM places WHERE lat BETWEEN ? AND ? AND lon BETWEEN ? AND ?",
                        (p["lat"] - 0.003, p["lat"] + 0.003, p["lon"] - 0.005, p["lon"] + 0.005)):
                    if normalize_name(row["name"]) == normalize_name(p["name"]) and \
                            meters(p["lat"], p["lon"], row["lat"], row["lon"]) < DUPLICATE_METERS:
                        dup = row["id"]
                        break
                p["issues"] = "[]"
                p["score"] = score_place(p)
                p["hidden"] = 1 if dup else 0
                p["hidden_why"] = "дубль" if dup else ""
                added += 0 if dup else 1
                con.execute("""INSERT INTO places(id,name,kind,lat,lon,address,city,cc,phone,email,website,
                    socials,hours,chain,site_state,wikidata,instagram,issues,score,status,note,found_at,hidden,hidden_why)
                    VALUES(:id,:name,:kind,:lat,:lon,:address,:city,:cc,:phone,:email,:website,:socials,:hours,
                    :chain,:site_state,:wikidata,:instagram,:issues,:score,'new','',:found_at,:hidden,:hidden_why)""",
                            dict(p, found_at=now))
            else:
                if old["website"] != p["website"]:
                    con.execute("UPDATE places SET issues='[]', checked_at=NULL WHERE id=?", (p["id"],))
                    p["issues"] = []
                else:
                    p["issues"] = json.loads(old["issues"] or "[]")
                if not p["website"] and old["found_site"]:
                    p["site_state"] = "found"  # сайт, который мы нашли сами, остаётся
                p["score"] = score_place(p)
                con.execute("""UPDATE places SET name=:name,kind=:kind,lat=:lat,lon=:lon,address=:address,
                    city=:city,cc=:cc,phone=:phone,email=:email,website=:website,socials=:socials,hours=:hours,
                    chain=:chain,site_state=:site_state,wikidata=:wikidata,score=:score,
                    instagram=CASE WHEN :instagram<>'' THEN :instagram ELSE instagram END WHERE id=:id""",
                            dict(p, issues=json.dumps(p["issues"], ensure_ascii=False)))
        con.executemany("UPDATE places SET area=CASE WHEN coalesce(area,'')='' THEN ? ELSE area END, cat=? "
                        "WHERE id=?", touched)
        con.executemany("INSERT OR IGNORE INTO place_areas(place_id, area) VALUES(?, ?)", [(i, c) for c, _k, i in touched])
        con.executemany("UPDATE places SET osm_check=? WHERE id=?", checks)
        con.executemany("UPDATE places SET hidden=0, hidden_why='' WHERE id=? AND hidden_why='закрылось'",
                        [(i,) for _c, _k, i in touched])
    bump()
    return added


def dedupe():
    """Одно заведение — одна строка: совпал телефон или название в том же городе — это повтор.
    Оставляем самую полную запись, остальные прячем. Те, с кем вы уже работали, не трогаем."""
    with DB_LOCK, db() as con:
        rows = con.execute("SELECT p.id, p.name, p.city, p.phone, p.address, p.score, p.hidden, p.chain, "
                           "EXISTS(SELECT 1 FROM marks m WHERE m.place_id=p.id) AS worked "
                           "FROM places p").fetchall()
        parent = {r["id"]: r["id"] for r in rows}

        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x
        groups = {}
        for r in rows:
            key = normalize_name(r["name"])
            if key:
                groups.setdefault(("n", key, (r["city"] or "").lower()), []).append(r["id"])
            digits = re.sub(r"\D", "", (r["phone"] or "").split(";")[0])[-9:]
            if len(digits) == 9:
                groups.setdefault(("p", digits), []).append(r["id"])
        for key, ids in groups.items():
            if key[0] == "p" and len(ids) > 3:
                continue  # один номер у многих — это общий телефон ТЦ или сети, не повтор
            if key[0] == "n" and len(ids) > 2:
                continue  # 3+ одинаковых названия — сеть или общее слово («Продукти»): это разные места
            for other in ids[1:]:
                parent[find(other)] = find(ids[0])
        sets = {}
        for r in rows:
            sets.setdefault(find(r["id"]), []).append(r)
        hide = []
        for members in sets.values():
            if len(members) < 2:
                continue
            members.sort(key=lambda r: (bool(r["worked"]), not r["hidden"],
                                        bool(r["address"]), bool(r["phone"]), r["score"]), reverse=True)
            for r in members[1:]:
                if not r["hidden"] and not r["worked"]:
                    hide.append((r["id"],))
        con.executemany("UPDATE places SET hidden=1, hidden_why='повтор' WHERE id=?", hide)
    bump()
    return len(hide)


def mark_chains():
    """Если одно и то же название встречается 3+ раза, это сеть: сайт ей делает головной офис."""
    with DB_LOCK, db() as con:
        counts = {}
        for row in con.execute("SELECT id, name FROM places"):
            counts.setdefault(normalize_name(row["name"]), []).append(row["id"])
        for key, ids in counts.items():
            if len(ids) >= 3 and key:
                con.executemany("UPDATE places SET chain=1 WHERE id=? AND chain=0", [(i,) for i in ids])
    bump()


# ---------- открываем сайты ----------

DNS_CACHE = {}  # домен -> ответ host_is_public: один домен спрашиваем у DNS один раз за запуск
DNS_LOCK = threading.Lock()


def host_is_public(host):
    """True: обычный адрес в интернете. False: локальный адрес. None: домена не существует."""
    host = (host or "").lower().rstrip(".")
    with DNS_LOCK:
        if host in DNS_CACHE:
            return DNS_CACHE[host]
    try:
        infos = socket.getaddrinfo(host, None)
        answer = True
        for info in infos:
            ip = ipaddress.ip_address(info[4][0].split("%")[0])
            if ip.is_private or ip.is_loopback or ip.is_link_local or ip.is_reserved or ip.is_multicast:
                answer = False
                break
    except (socket.gaierror, UnicodeError, OSError, ValueError):
        answer = None
    with DNS_LOCK:
        if len(DNS_CACHE) > 200000:
            DNS_CACHE.clear()
        DNS_CACHE[host] = answer
    return answer


def is_timeout(err):
    """Сервер молчит (а не отказал): второй раз по http стучаться бессмысленно."""
    reason = getattr(err, "reason", err)
    return isinstance(reason, (socket.timeout, TimeoutError)) or "timed out" in str(reason).lower()


class SafeRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        host = urllib.parse.urlparse(newurl).hostname or ""
        if host_is_public(host) is not True:
            raise urllib.error.URLError("redirect to non-public host")
        return super().redirect_request(req, fp, code, msg, headers, newurl)


def fetch_page(url, timeout=PAGE_TIMEOUT):
    opener = urllib.request.build_opener(SafeRedirect)
    req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0 (compatible; Zorko/0.3)",
                                               "Accept-Language": "ru,uk,en"})
    with opener.open(req, timeout=timeout) as resp:
        raw = resp.read(400000)
        charset = resp.headers.get_content_charset() or "utf-8"
        try:
            html = raw.decode(charset, errors="ignore")
        except LookupError:
            html = raw.decode("utf-8", errors="ignore")
        return html, resp.geturl()


def page_text(html):
    text = re.sub(r"(?is)<(script|style|noscript)[^>]*>.*?</\1>", " ", html)
    return re.sub(r"\s+", " ", re.sub(r"(?s)<[^>]+>", " ", text)).strip().lower()


def open_domain(domain, timeout=GUESS_TIMEOUT):
    """Пробует открыть домен. Возвращает (html, адрес) или (None, None)."""
    if host_is_public(domain) is not True:
        return None, None
    try:
        return fetch_page("https://" + domain, timeout=timeout)
    except Exception as err:
        # https промолчал: http даём короткий шанс, долго ждать второй раз незачем
        second = 2 if is_timeout(err) else timeout
    try:
        return fetch_page("http://" + domain, timeout=second)
    except Exception:
        return None, None


GUESS_POOL = None  # общий пул для подбора доменов, создаётся при первом поиске
GUESS_POOL_LOCK = threading.Lock()


def guess_pool():
    global GUESS_POOL
    with GUESS_POOL_LOCK:
        if GUESS_POOL is None:
            import concurrent.futures
            GUESS_POOL = concurrent.futures.ThreadPoolExecutor(max_workers=WORKERS * 3,
                                                               thread_name_prefix="guess")
        return GUESS_POOL


def try_guessed_domains(domains, place):
    """Пробует все подобранные домены разом. Из подошедших берёт самый вероятный,
    то есть тот, что раньше в списке, а не тот, что ответил первым."""
    if not domains:
        return "", ""
    # Сначала только DNS: большинства подобранных доменов не существует, это видно за доли секунды.
    pool = guess_pool()
    alive = [d for d, ok in zip(domains, pool.map(host_is_public, domains)) if ok is True]
    if not alive:
        return "", ""

    def probe(domain):
        html, final = open_domain(domain)
        return (final, guess_is_theirs(html, final, domain, place)) if html else ("", "")

    for final, why in pool.map(probe, alive):  # map сохраняет порядок списка
        if why:
            return final, "подобран домен, " + why
    return "", ""


def name_tokens(name):
    return [t for t in re.split(r"[^0-9a-zа-яёіїєґ]+", (name or "").lower())
            if len(t) > 3 and t not in STOP_WORDS]


def page_matches(html, name, phone):
    """Правда ли, что эта страница про это заведение."""
    text = page_text(html)
    if len(text) < 120 or any(w in text for w in PARKED):
        return ""
    digits = re.sub(r"\D", "", phone or "")
    if len(digits) >= 7 and digits[-7:] in re.sub(r"\D", "", text):
        return "телефон совпал"
    for token in name_tokens(name):
        if token in text:
            return "название совпало"
    return ""


TRANSLIT_ALT = dict(TRANSLIT, **{"я": "ya", "ю": "yu", "є": "ye", "ї": "yi", "и": "i",
                                 "й": "y", "г": "g", "х": "h"})


def translit(word, table=None):
    table = table or TRANSLIT
    import unicodedata  # é -> e, ó -> o: иначе «Édes» превращается в des
    word = "".join(ch for ch in unicodedata.normalize("NFKD", word)
                   if not unicodedata.combining(ch) or ch in "̆̈")  # й, ї оставляем
    word = unicodedata.normalize("NFKC", word)
    return "".join(table.get(ch, ch if ch.isalnum() and ch.isascii() else "") for ch in word.lower())


def name_words(name):
    """Все слова названия, вместе с «кафе» и «coffee»: «Aroma Kava» -> ['aroma', 'kava']."""
    import unicodedata  # Édes -> edes, но й и ї не трогаем
    text = "".join(ch for ch in unicodedata.normalize("NFKD", (name or "").lower())
                   if not unicodedata.combining(ch) or ch in "̆̈")
    text = unicodedata.normalize("NFKC", text).replace("'", "").replace("’", "")
    return [w for w in re.split(r"[^0-9a-zа-яёіїєґ]+", text) if w]


def domain_bases(name):
    """Имена доменов, которые действительно означают это название целиком.
    «Aroma Kava» даёт aromakava, но не kava: kava.com — чужой сайт про кофе вообще."""
    words = name_words(name)
    significant = [w for w in words if w not in STOP_WORDS]
    bases = []
    for group in (words, significant):
        for table in (TRANSLIT, TRANSLIT_ALT):
            base = "".join(translit(w, table) for w in group)
            if 3 <= len(base) <= 30 and base not in bases and not base.isdigit():
                bases.append(base)
    return bases


def guess_domains(name, cc):
    """Домены, которые стоит попробовать для такого названия."""
    bases = domain_bases(name)
    tlds = {"ua": ["com.ua", "ua", "in.ua"], "pl": ["pl", "com.pl"], "ru": ["ru"],
            "de": ["de"], "cz": ["cz"], "sk": ["sk"], "ro": ["ro"], "md": ["md"]}.get(cc, [cc] if cc else [])
    out = []
    for tld in tlds + ["com"]:  # сначала домены своей страны, они вероятнее
        for base in bases:
            domain = base + "." + tld
            if tld and domain not in out:
                out.append(domain)
    return out[:8]


STREET_WORDS = {"вулиця", "вул", "улица", "ул", "проспект", "просп", "пр", "площа", "площадь", "пл",
                "провулок", "пров", "переулок", "пер", "бульвар", "бульв", "шосе", "шоссе", "набережна",
                "набережная", "узвіз", "спуск", "street", "avenue", "str"}


def place_spots(place):
    """Слова, по которым видно, что страница про это место: (город во всех написаниях, улица)."""
    spots = set()
    city = (place.get("city") or "").strip().lower()
    if city:
        forms = {city, (CITY_UA.get(city) or "").lower()}
        for form in list(forms):
            if form:
                forms.add(form.replace("ї", "є"))  # Київ -> у Києві
                for table in (TRANSLIT, TRANSLIT_ALT):
                    latin = translit(form, table)
                    forms.add(latin)
                    forms.add(CITY_ALIASES.get(latin, ""))
        for form in forms:
            if len(form) >= 4:
                spots.add(form[:-1] if not form.isascii() and len(form) > 4 else form)  # Львів/Львові
    street = set()
    for word in name_words(place.get("address") or ""):
        if len(word) >= 5 and word not in STREET_WORDS and not word.isdigit():
            street.add(word[:-1] if not word.isascii() else word)  # Хрещатик/Хрещатику
    return {x for x in spots if len(x) >= 4}, street


# Слова, которые обязательно есть на сайте заведения такого рода. Они отсекают тёзок:
# «Liberty» — кафе, а liberty.ua — веб-студия; «Орнамент» — кофейня, а ornament.ua — турфирма.
KIND_HINTS = {
    "food": ("меню", "menu", "кафе", "кав", "coffee", "кофе", "ресторан", "restaurant", "бар ", "bar ",
             "паб ", "pub ", "доставк", "delivery", "страв", "блюд", "кухн", "kitchen", "піц", "пицц",
             "pizza", "суш", "sushi", "випічк", "выпечк", "хліб", "хлеб", "bakery", "десерт", "торт",
             "пив", "beer", "вин", "wine", "столик", "бронюв", "брониров", "сніданк", "завтрак", "food"),
    "beauty": ("салон", "манікюр", "маникюр", "стриж", "hair", "barber", "барбер", "beauty", "космет",
               "nail", "нігт", "ногт", "масаж", "массаж", "spa ", "спа ", "тату", "tattoo", "брів", "бров"),
    "auto": ("авто", "auto", "шин", "мийк", "мойк", "техобслуг", "ремонт", "запчаст", "двигун", "двигат"),
    "med": ("клінік", "клиник", "стомат", "dental", "лікар", "врач", "аптек", "pharm", "ветерин", "vet",
            "оптик", "лаборатор", "аналіз", "анализ", "прийом", "прием", "медич", "медиц"),
    "stay": ("готел", "гостин", "hotel", "hostel", "хостел", "номер", "room", "бронюв", "брониров",
             "проживан", "заселен"),
    "sport": ("фітнес", "фитнес", "fitness", "трену", "трени", "gym", "спорт", "sport", "абонемент"),
    "edu": ("курс", "школ", "school", "навчан", "обучен", "урок", "занят", "дитяч", "детск"),
}


def kind_group(kind_ru):
    """«кафе» -> food: по русскому названию вида находим его категорию."""
    osm = next((k for k, v in KIND_RU.items() if v == kind_ru), kind_ru)
    for key, _title, filters in CATEGORIES:
        if any(re.search(r"[\"|(]%s[\"|)]" % re.escape(osm), f) for f in filters):
            return key
    return ""


def kind_fits(text, place, need=2):
    """Есть ли на странице хотя бы need разных слов из лексики такого заведения.
    Сравниваем с началом слова: «кав» — это «кава», но не «цікаво»; «бар » — только слово целиком.
    Одного слова мало: «меню» есть на любом сайте, «доставка» — в любом магазине."""
    hints = KIND_HINTS.get(kind_group(place.get("kind") or ""))
    if not hints:
        return True
    words = " " + " ".join(name_words(text)) + " "
    return sum(1 for h in hints if " " + h in words) >= need


def same_site(final, domain):
    host = (urllib.parse.urlparse(final).hostname or "").lower()
    return host == domain or host == "www." + domain


def guess_is_theirs(html, final, domain, place):
    """Правда ли, что подобранный домен — сайт именно этого заведения. Лучше пропустить
    настоящий сайт, чем выкинуть из списка заведение, которому сайт на самом деле нужен."""
    text = page_text(html)
    if len(text) < 120 or any(w in text for w in PARKED):
        return ""
    digits = re.sub(r"\D", "", place.get("phone") or "")
    if len(digits) >= 9 and digits[-9:] in re.sub(r"\D", "", text):
        return "телефон совпал"
    if not same_site(final, domain):
        return ""  # увёл на другой сайт: nba.com/bucks для «Bucks coffee»
    if domain.split(".")[0] not in domain_bases(place.get("name")):
        return ""
    words = " " + " ".join(name_words(text)) + " "
    forms = set()
    for table in (TRANSLIT, TRANSLIT_ALT):
        forms.add(" ".join(translit(w, table) for w in name_words(place.get("name"))))
    forms.add(" ".join(name_words(place.get("name"))))
    compact = re.sub(r"[^0-9a-zа-яёіїєґ]+", "", text)
    if not any(f and (" %s " % f in words or (len(f) >= 6 and f.replace(" ", "") in compact)) for f in forms):
        return ""
    city, street = place_spots(place)
    if any(spot in text for spot in street):
        return "название и улица совпали"
    # Город упоминают почти все сайты страны, поэтому одного города хватает только для
    # названия из двух слов и больше: «Grade Coffee» — да, «Beer» или «Tomato» — нет.
    if not any(spot in text for spot in city) or not kind_fits(text, place):
        return ""  # город не тот, или на странице нет ничего про такое заведение
    words_all = name_words(place.get("name"))
    significant = [w for w in words_all if w not in STOP_WORDS]
    if len(words_all) >= 2 and significant:
        return "название и город совпали"
    # Одно слово: длинное и стоит в заголовке страницы — это бренд (Київхліб, Okwine),
    # короткое обычное слово (Beer, Tomato, Надія) без улицы или телефона не принимаем.
    title = " ".join(name_words(html_lib.unescape(
        (re.search(r"(?is)<title[^>]*>(.{0,300}?)</title>", html) or ["", ""])[1])))
    title_latin = translit(title)
    if significant and len(significant[0]) >= 7 and kind_fits(text, place, need=3) and any(
            f.replace(" ", "") in (title + title_latin).replace(" ", "") for f in forms if f):
        return "название в заголовке и город совпали"
    return ""


INSTA_LOCK = threading.Lock()
INSTA_LAST = [0.0]
INSTA_OFF = [""]  # если Instagram нас закрыл, пишем сюда причину и больше не стучимся


def instagram_handle(value):
    """Из «@kava_lviv» или ссылки делает просто kava_lviv."""
    v = (value or "").strip().split(";")[0].strip().strip("@")
    if "instagram.com" in v.lower():
        v = urllib.parse.urlparse(normalize_url(v)).path.strip("/").split("/")[0]
    v = v.strip().strip("@")
    return v if re.match(r"^[A-Za-z0-9._]{2,30}$", v) else ""


def instagram_name(handle):
    """Имя аккаунта, если такой профиль открыт. Читаем только заголовок страницы —
    ровно то, что видит обычный браузер, когда вы открываете профиль."""
    if INSTA_OFF[0] or not re.match(r"^[A-Za-z0-9._]{2,30}$", handle or ""):
        return ""
    with INSTA_LOCK:  # не чаще одного обращения в секунду с небольшим
        delay = INSTAGRAM_PAUSE - (time.time() - INSTA_LAST[0])
        if delay > 0:
            time.sleep(delay)
        INSTA_LAST[0] = time.time()
    req = urllib.request.Request(
        "https://www.instagram.com/%s/" % handle,
        headers={"User-Agent": BROWSER_UA, "Accept-Language": "uk,ru;q=0.9,en;q=0.8",
                 "Accept": "text/html,application/xhtml+xml"})
    try:
        with urllib.request.urlopen(req, timeout=20) as resp:
            raw = resp.read(400000).decode("utf-8", errors="ignore")
    except urllib.error.HTTPError as err:
        if err.code in (401, 403, 429):
            INSTA_OFF[0] = "Instagram перестал отвечать на запросы с этого компьютера (ошибка %d)." % err.code
        return ""
    except Exception:
        return ""
    title = html_lib.unescape((re.search(r"<title[^>]*>([^<]{0,160})</title>", raw) or ["", ""])[1]).strip()
    if "(@" not in title:
        return ""  # профиля нет, либо Instagram показал общую страницу
    name, _, tail = title.partition("(@")
    if tail.split(")")[0].strip().lower() != handle.lower():
        return ""  # нас перебросило на другой профиль
    return name.strip() or handle


def same_business(name, display):
    """Правда ли, что аккаунт принадлежит этому заведению."""
    a, b = set(name_tokens(name)), set(name_tokens(display))
    if a & b:
        return True
    squeeze = lambda t: translit(re.sub(r"[^0-9a-zа-яёіїєґ]+", "", (t or "").lower()))
    x, y = squeeze(name), squeeze(display)
    return bool(x) and len(x) >= 4 and (x in y or y in x)


def guess_handles(name, city):
    """Какие имена аккаунтов стоит попробовать для такого названия."""
    raw = [t for t in re.split(r"[^0-9a-zа-яёіїєґ]+", (name or "").lower()) if len(t) > 2]
    tokens = name_tokens(name) or raw
    if not tokens:
        return []
    variants = []
    for table in (TRANSLIT, TRANSLIT_ALT):
        first = translit(tokens[0], table)[:28]
        if first and first not in variants:
            variants.append(first)
    if len(tokens) > 1:
        pair = ("".join(translit(t) for t in tokens[:2]))[:28]
        if pair not in variants:
            variants.append(pair)
    whole = "".join(translit(t) for t in raw)[:28]
    if len(raw) > len(tokens) and whole and whole not in variants:
        variants.append(whole)

    city_tokens = name_tokens(city) or [t for t in re.split(r"[^0-9a-zа-яёіїєґ]+", (city or "").lower()) if t]
    city_names = []
    if city_tokens:
        base = translit(city_tokens[0])[:20]
        for option in (CITY_ALIASES.get(base), base):  # местное написание чаще
            if option and option not in city_names:
                city_names.append(option)

    out = []
    for handle in variants + ["%s.%s" % (variants[0], c) for c in city_names] + \
                  ["%s_%s" % (variants[0], c) for c in city_names]:
        if handle and 3 <= len(handle) <= 30 and handle not in out:
            out.append(handle)
    return out[:4]


def find_instagram(p):
    """Ищет аккаунт заведения в Instagram. Возвращает (имя аккаунта, подпись аккаунта)."""
    for handle in guess_handles(p["name"], p["city"]):
        if INSTA_OFF[0]:
            return "", ""
        display = instagram_name(handle)
        if display and same_business(p["name"], display):
            return handle, display
    return "", ""


def wikidata_site(qid):
    if not re.match(r"^Q\d+$", qid or ""):
        return ""
    try:
        data = json.loads(http_get(WIKIDATA % qid, timeout=20).decode("utf-8"))
        claims = data["entities"][qid]["claims"].get("P856") or []
        return claims[0]["mainsnak"]["datavalue"]["value"]
    except Exception:
        return ""


def find_site(place, known_names):
    """Ищет сайт заведения, которого нет в карте. Возвращает (адрес, как нашли)."""
    name, phone = place["name"], place["phone"]

    # 1. Такое же заведение в базе, у которого сайт уже известен (сеть, второй вход, филиал).
    twin = known_names.get(normalize_name(name))
    if twin:
        return twin, "такое же название в базе"

    # 2. Домен из почты: info@zerno-cafe.com означает сайт zerno-cafe.com.
    email = (place["email"] or "").strip()
    if "@" in email:
        domain = email.split("@")[-1].lower().strip(" .,;")
        if domain and domain not in FREE_MAIL and "." in domain:
            html, final = open_domain(domain)
            if html and (page_matches(html, name, phone) or len(page_text(html)) > 400):
                return final, "домен из почты"

    # 3. Wikidata: у известных заведений там записан официальный сайт.
    if place["wikidata"]:
        site = wikidata_site(place["wikidata"])
        if site:
            return site, "Wikidata"

    # 4. Подбор домена из названия, с проверкой, что страница про это заведение.
    return try_guessed_domains(guess_domains(name, place["cc"]), place)


def check_site(website):
    """Возвращает список проблем сайта простыми словами."""
    url = normalize_url(website)
    host = urllib.parse.urlparse(url).hostname or ""
    public = host_is_public(host) if host else None
    if public is None:
        return ["сайт не открывается"]
    if public is False:
        return ["адрес сайта некорректный"]
    rest = url.split("://", 1)[1]
    issues = []
    t0 = time.time()
    try:
        html, final = fetch_page("https://" + rest)
        if final.lower().startswith("http://"):
            issues.append("нет HTTPS")
    except Exception as err:
        try:
            # Если https промолчал, http даём короткий шанс: старые сайты иногда без https вовсе.
            html, final = fetch_page("http://" + rest, timeout=3 if is_timeout(err) else PAGE_TIMEOUT)
            issues.append("нет HTTPS")
        except Exception:
            return ["сайт не открывается"]
    low = html.lower()
    text = page_text(html)
    if is_social(final):
        return issues + ["сайт ведёт в соцсеть"]
    if any(w in text for w in PARKED):
        return issues + ["домен есть, сайта нет"]
    secs = time.time() - t0
    if secs > 4:
        issues.append("грузится %d сек" % round(secs))
    if len(text) < 200:
        issues.append("на странице почти нет текста")
    if not re.search(r"<meta[^>]+name\s*=\s*[\"']?viewport", low):
        issues.append("нет мобильной версии")
    for builder, marks in BUILDERS.items():
        if any(m in low or m in final.lower() for m in marks):
            issues.append("сайт на конструкторе (%s)" % builder)
            break
    if "tel:" not in low:
        issues.append("нет кнопки звонка")
    if not re.search(r"<meta[^>]+name\s*=\s*[\"']?description[^>]+content\s*=\s*[\"']\s*[^\"'\s]", low) and \
            not re.search(r"<meta[^>]+content\s*=\s*[\"']\s*[^\"'\s][^>]+name\s*=\s*[\"']?description", low):
        issues.append("нет описания для Google")
    years = []
    for m in re.finditer(r"(?:©|&copy;|\(c\)|copyright)[^<]{0,40}?((?:19|20)\d{2})(?:\s*[-–—]\s*((?:19|20)\d{2}))?", low):
        years.append(int(m.group(2) or m.group(1)))
    if years and max(years) <= datetime.date.today().year - 2:
        issues.append("в подвале %d год" % max(years))
    return issues


# ---------- проверка в Google Places: работает ли заведение ----------
# Только поля тарифа Text Search Pro (до 5000 запросов в месяц бесплатно). Ключ хранится только в базе сервера.
G_URL = "https://places.googleapis.com/v1/places:searchText"
G_FIELDS = "places.id,places.displayName,places.businessStatus,places.location"
G_LIMIT_DEFAULT = 160  # в день: ~4800 в месяц, с запасом до бесплатных 5000
G_RECHECK_DAYS = 90


def google_key():
    return (global_setting("google_key") or "").strip()


def google_limit():
    try:
        return max(0, int(global_setting("google_limit") or G_LIMIT_DEFAULT))
    except ValueError:
        return G_LIMIT_DEFAULT


def google_left():
    return max(0, google_limit() - used_today(0, "google"))


G_AUTO_DEFAULT = 150  # из дневного лимита ночью сами проверяем столько, остальное — на кнопку и черновики


def google_auto():
    try:
        return max(0, int(global_setting("google_auto") or G_AUTO_DEFAULT))
    except ValueError:
        return G_AUTO_DEFAULT


def google_info():
    key = google_key()
    try:
        last = json.loads(global_setting("google_auto_last") or "{}")
    except ValueError:
        last = {}
    return {"has_key": bool(key), "tail": key[-4:] if key else "", "limit": google_limit(),
            "used": used_today(0, "google"), "auto": google_auto(), "last": last,
            "det_limit": google_det_limit(), "det_used": used_today(0, "gdetails")}


def run_google_auto(token):
    """Ночью: проверяем в Google лучших непроверенных кандидатов из КАЖДОЙ ниши по очереди,
    чтобы утром в любой нише были свежие подтверждённые заведения."""
    n = min(google_auto(), google_left())
    day = datetime.date.today().isoformat()
    with DB_LOCK, db() as con:
        con.execute("INSERT INTO settings(key, value) VALUES('google_auto_day', ?) "
                    "ON CONFLICT(key) DO UPDATE SET value=excluded.value", (day,))
    if n <= 0 or not google_key():
        return
    since = (datetime.datetime.now() - datetime.timedelta(days=G_RECHECK_DAYS)).isoformat()
    with db() as con:
        rows = con.execute(
            "SELECT id, name, address, city, lat, lon, cat FROM places WHERE hidden=0 AND chain=0 "
            "AND site_state IN ('none','social') AND " + REACHABLE_SQL +
            " AND (g_at IS NULL OR g_at<?) ORDER BY " + MESSENGER_SQL + " DESC, score DESC", (since,)).fetchall()
    by_cat = {}
    for r in rows:
        by_cat.setdefault(r["cat"] or "other", []).append(r)
    # Сначала добираем ниши, где подтверждённых Google заведений меньше всего: кафе уже проверены,
    # а в красоте, услугах, спорте почти всё из страниц Facebook и в «самые надёжные» не попадает.
    with db() as con:
        have = {r[0] or "other": r[1] for r in con.execute(
            "SELECT cat, count(*) FROM places WHERE hidden=0 AND g_status='OPERATIONAL' "
            "AND site_state IN ('none','social') GROUP BY cat")}
    todo = []
    while len(todo) < n and any(by_cat.values()):
        k = min((c for c in by_cat if by_cat[c]), key=lambda c: have.get(c, 0))
        todo.append(by_cat[k].pop(0))
        have[k] = have.get(k, 0) + 1
    stat = {}
    setj(token, total=len(todo), done=0, msg="Ночная проверка в Google по всем нишам")
    for done, r in enumerate(todo, 1):
        if not alive(token):
            break
        try:
            status, gname, gid = google_lookup(r)
        except GoogleError as e:
            setj(token, msg=str(e))
            break
        google_save(r["id"], status, gname, gid)
        cs = stat.setdefault(r["cat"] or "other", {})
        cs[status] = cs.get(status, 0) + 1
        if status == "OPERATIONAL" and want_contacts(r["id"]):
            for w in google_contacts(r["id"]):
                cs["+" + w] = cs.get("+" + w, 0) + 1
        setj(token, done=done)
        pause(token, 0.2)
    with DB_LOCK, db() as con:
        con.execute("INSERT INTO settings(key, value) VALUES('google_auto_last', ?) "
                    "ON CONFLICT(key) DO UPDATE SET value=excluded.value",
                    (json.dumps({"day": day, "stat": stat}, ensure_ascii=False),))


class GoogleError(Exception):
    pass


def google_lookup(p):
    """Ищет заведение в Google Places. -> (статус, название в Google). Тратит один запрос из дневного лимита."""
    key = google_key()
    if not key:
        raise GoogleError("Ключ Google не задан.")
    if google_left() <= 0:
        raise GoogleError("Дневной лимит проверок в Google исчерпан (%d). Завтра обновится." % google_limit())
    query = " ".join(x for x in (p["name"], p["address"] or "", p["city"] or "") if x)
    body = {"textQuery": query, "languageCode": "uk", "pageSize": 5,
            "locationBias": {"circle": {"center": {"latitude": p["lat"], "longitude": p["lon"]}, "radius": 500.0}}}
    req = urllib.request.Request(G_URL, data=json.dumps(body).encode("utf-8"), method="POST", headers={
        "Content-Type": "application/json", "X-Goog-Api-Key": key, "X-Goog-FieldMask": G_FIELDS})
    count_use(0, "google")
    try:
        with urllib.request.urlopen(req, timeout=20) as resp:
            data = json.loads(resp.read().decode("utf-8"))
    except urllib.error.HTTPError as e:
        detail = ""
        try:
            detail = json.loads(e.read().decode("utf-8")).get("error", {}).get("message", "")
        except Exception:
            pass
        if e.code in (400, 401, 403):
            raise GoogleError("Google не принял ключ: %s" % (detail or e.code))
        if e.code == 429:
            raise GoogleError("Google просит сбавить темп (лимит запросов). Попробуйте позже.")
        raise GoogleError("Google ответил ошибкой %s" % e.code)
    best = None
    for g in data.get("places") or []:
        loc = g.get("location") or {}
        if not loc:
            continue
        dist = meters(p["lat"], p["lon"], loc.get("latitude", 0), loc.get("longitude", 0))
        gname = (g.get("displayName") or {}).get("text", "")
        if dist < 300 and same_business(p["name"], gname) and (best is None or dist < best[0]):
            best = (dist, g.get("businessStatus") or "OPERATIONAL", gname, g.get("id") or "")
    if not best:
        return "NOT_FOUND", "", ""
    return best[1], best[2], best[3]


def google_save(pid, status, gname, gid=""):
    now = datetime.datetime.now().isoformat(timespec="seconds")
    with DB_LOCK, db() as con:
        con.execute("UPDATE places SET g_status=?, g_name=?, g_at=?, g_id=? WHERE id=?", (status, gname, now, gid, pid))
        if status == "CLOSED_PERMANENTLY":
            con.execute("UPDATE places SET hidden=1, hidden_why='закрылось' WHERE id=?", (pid,))
        r = con.execute("SELECT id, phone, email, socials, instagram, site_state, issues, address, chain, ov_conf, ov_src, "
                        "osm_check, social_check, hidden_why, g_status FROM places WHERE id=?", (pid,)).fetchone()
        if r:
            kind, mobile = phone_info(r["phone"])
            a = alive_score(r)
            con.execute("UPDATE places SET alive=?, score=? WHERE id=?",
                        (a, score_place(dict(r, phone_kind=kind, mobile=mobile, alive=a)), pid))
    bump()


# ---------- контакты из Google: сайт (часто это Instagram) и телефон ----------
# Поля websiteUri и телефон — тариф Place Details Enterprise: бесплатно 1000 в месяц, поэтому лимит 30 в день.
G_DET_DEFAULT = 30


def google_det_limit():
    try:
        return max(0, int(global_setting("google_det_limit") or G_DET_DEFAULT))
    except ValueError:
        return G_DET_DEFAULT


def google_det_left():
    return max(0, google_det_limit() - used_today(0, "gdetails"))


def google_contacts(pid):
    """Берёт из Google сайт и телефон работающего заведения и дописывает недостающее.
    -> что добавили (список слов) или [] . Тратит один запрос из лимита контактов."""
    key = google_key()
    if not key or google_det_left() <= 0:
        return []
    with db() as con:
        o = con.execute("SELECT id, phone, email, website, found_site, socials, instagram, site_state, ov_id, "
                        "g_id, g_status FROM places WHERE id=?", (pid,)).fetchone()
    if not o or not o["g_id"] or o["g_status"] != "OPERATIONAL":
        return []
    req = urllib.request.Request("https://places.googleapis.com/v1/places/" + urllib.parse.quote(o["g_id"]), headers={
        "X-Goog-Api-Key": key, "X-Goog-FieldMask": "websiteUri,internationalPhoneNumber,nationalPhoneNumber"})
    count_use(0, "gdetails")
    try:
        with urllib.request.urlopen(req, timeout=20) as resp:
            d = json.loads(resp.read().decode("utf-8"))
    except Exception:
        return []
    web = (d.get("websiteUri") or "").strip()
    phone = (d.get("internationalPhoneNumber") or d.get("nationalPhoneNumber") or "").strip()
    fake = {"websites": web, "socials": "", "phones": phone, "emails": "", "cat": "", "id": o["ov_id"] or "",
            "name": "", "lat": 0, "lon": 0, "addr": "", "country": "", "brand": None}
    np = ov_place(fake, "", "")
    np["ov_id"] = o["ov_id"]
    added = []
    if np["instagram"] and not o["instagram"]:
        added.append("Instagram")
    if np["phone"] and not o["phone"]:
        added.append("телефон")
    if np["website"] and not o["website"] and not o["found_site"]:
        added.append("сайт")
    elif np["socials"] and np["socials"].split(":")[0] + ":" not in (o["socials"] or "") and not np["instagram"]:
        added.append(np["socials"].split(":")[0])
    now = datetime.datetime.now().isoformat(timespec="seconds")
    with DB_LOCK, db() as con:
        ov_enrich(con, dict(o), np)
        con.execute("UPDATE places SET g_det_at=? WHERE id=?", (now, pid))
        if "сайт" in added:
            con.execute("UPDATE places SET found_how='из Google' WHERE id=?", (pid,))
        r = con.execute("SELECT id, phone, email, socials, instagram, site_state, issues, address, chain, ov_conf, ov_src, "
                        "osm_check, social_check, hidden_why, g_status FROM places WHERE id=?", (pid,)).fetchone()
        kind, mobile = phone_info(r["phone"])
        a = alive_score(r)
        con.execute("UPDATE places SET phone_kind=?, mobile=?, alive=?, score=? WHERE id=?",
                    (kind, mobile, a, score_place(dict(r, phone_kind=kind, mobile=mobile, alive=a)), pid))
    bump()
    return added


def want_contacts(pid):
    """Стоит ли тратить запрос контактов: у работающего заведения нет Instagram или нет телефона."""
    with db() as con:
        r = con.execute("SELECT instagram, socials, phone, g_det_at FROM places WHERE id=?", (pid,)).fetchone()
    return bool(r) and not r["g_det_at"] and (not (r["instagram"] or "instagram" in (r["socials"] or ""))
                                              or not r["phone"])


def google_check_one(uid, pid):
    """Проверка одного заведения при открытии черновика — если можно и ещё не проверяли. -> статус или ''."""
    with db() as con:
        p = con.execute("SELECT id, name, address, city, lat, lon, g_status, g_at FROM places WHERE id=?", (pid,)).fetchone()
    if not p:
        return ""
    if p["g_at"] and p["g_at"] > (datetime.datetime.now() - datetime.timedelta(days=G_RECHECK_DAYS)).isoformat():
        return p["g_status"] or ""  # уже проверено недавно — запрос не тратим
    if not google_key() or google_left() <= 0 or not user_plan(uid)[2].get("google"):
        return p["g_status"] or ""
    try:
        status, gname, gid = google_lookup(p)
    except GoogleError:
        return ""
    google_save(pid, status, gname, gid)
    if status == "OPERATIONAL" and want_contacts(pid):
        google_contacts(pid)
    return status


def run_google(token, uid, filters):
    """Проверяет в Google заведения из текущего списка (сначала самые перспективные), пока хватает дневного лимита."""
    q = {k: str(v) for k, v in (filters or {}).items()}
    q.pop("fresh", None)  # проверяем как раз сомнительные — фильтр актуальности не нужен
    ids = list_ids(uid, q)
    fresh_since = (datetime.datetime.now() - datetime.timedelta(days=G_RECHECK_DAYS)).isoformat()
    with db() as con:
        rows = [r for r in con.execute(
            "SELECT id, name, address, city, lat, lon, g_at, score FROM places WHERE hidden=0 AND "
            "(g_at IS NULL OR g_at<?) ORDER BY score DESC", (fresh_since,)) if r["id"] in ids]
    left = google_left()
    todo = rows[:left]
    if not todo:
        setj(token, msg="Все заведения этого списка уже проверены в Google" if rows else "Нечего проверять",
             done=0, total=0)
        if rows and not left:
            setj(token, msg="Дневной лимит проверок в Google исчерпан (%d). Завтра обновится." % google_limit())
        return
    stat = {"OPERATIONAL": 0, "CLOSED_PERMANENTLY": 0, "CLOSED_TEMPORARILY": 0, "NOT_FOUND": 0}
    setj(token, total=len(todo), done=0, msg="Проверяю в Google, работают ли заведения")
    for n, p in enumerate(todo, 1):
        if not alive(token):
            return
        try:
            status, gname, gid = google_lookup(p)
        except GoogleError as e:
            setj(token, msg=str(e))
            break
        google_save(p["id"], status, gname, gid)
        stat[status] = stat.get(status, 0) + 1
        if status == "OPERATIONAL" and want_contacts(p["id"]):
            for w in google_contacts(p["id"]):
                stat["+" + w] = stat.get("+" + w, 0) + 1
        found = " · ".join("%s +%d" % (k[1:], v) for k, v in stat.items() if k.startswith("+"))
        setj(token, done=n, msg="Google: работают %d · закрылись %d · временно закрыты %d · нет на картах %d%s" % (
            stat["OPERATIONAL"], stat["CLOSED_PERMANENTLY"], stat["CLOSED_TEMPORARILY"], stat["NOT_FOUND"],
            (". Нашли контакты: " + found) if found else ""))
        pause(token, 0.15)
    rest = len(rows) - len(todo)
    if rest > 0 and alive(token):
        setj(token, msg=JOBS[token]["msg"] + ". Осталось непроверенных: %d — продолжу завтра по кнопке." % rest)


# ---------- фоновые задачи ----------

def job_of(uid):
    return JOBS.get(USER_JOB.get(uid), IDLE_JOB)


def job_uid(token):
    return JOBS.get(token, IDLE_JOB)["uid"]


def start_job(uid, kind, target, *args):
    with JOB_LOCK:
        if job_of(uid)["running"]:
            raise ValueError("Уже идёт ваша задача. Дождитесь её или нажмите «Остановить».")
        if sum(1 for j in JOBS.values() if j["running"]) >= MAX_JOBS:
            raise ValueError("Сервер сейчас занят другими поисками. Попробуйте через минуту.")
        TOKEN[0] += 1
        token = TOKEN[0]
        JOBS[token] = dict(IDLE_JOB, running=True, kind=kind, msg="Запускаю", token=token,
                           started=time.time(), uid=uid)
        USER_JOB[uid] = token
        for old in [t for t, j in JOBS.items() if not j["running"] and t not in USER_JOB.values()]:
            del JOBS[old]  # законченные чужие задачи больше не нужны
    threading.Thread(target=_job_wrapper, args=(token, target) + args, daemon=True).start()


def stop_job(uid):
    """Останавливает только свою задачу: фоновый поток сам заметит это и тихо завершится."""
    with JOB_LOCK:
        job = job_of(uid)
        if job["running"]:
            job.update(running=False, stop=True, msg="Остановлено")


def alive(token):
    job = JOBS.get(token)
    return bool(job) and job["running"] and not job["stop"]


def setj(token, **values):
    """Меняет состояние задачи, только если она не остановлена."""
    job = JOBS.get(token)
    if job and not job["stop"]:
        job.update(values)


MINE_SQL = "id IN (SELECT pa.place_id FROM place_areas pa JOIN user_cities uc ON uc.city=pa.area WHERE uc.uid=%s)"


def my_cities_sql(uid):
    """Условие «только города, которые этот человек искал сам» (на своём компьютере — все)."""
    return (" AND " + MINE_SQL % int(uid)) if AUTH else ""


def add_user_city(uid, city):
    with DB_LOCK, db() as con:
        con.execute("INSERT OR IGNORE INTO user_cities(uid, city) VALUES(?, ?)", (uid, city))


def pause(token, seconds):
    end = time.time() + seconds
    while time.time() < end and alive(token):
        time.sleep(0.1)


def _job_wrapper(token, target, *args):
    try:
        target(token, *args)
    except Exception as err:  # показываем причину в окне, а не роняем программу
        setj(token, error=str(err))
    finally:
        setj(token, running=False)


# ---------- Overture Maps: вторая, большая база заведений ----------
# На сервере лежит выгрузка открытого набора Overture Maps (CDLA-Permissive-2.0) по Украине:
# ~330 тыс. заведений, у большинства телефон, соцсети, часто почта. При поиске города Zorko
# берёт и карту OSM, и эту базу: совпавшие заведения дополняет контактами, новые добавляет.
OV_DB = os.environ.get("ZORKO_OV", "/srv/ov/ov.db")
OV_MIN_CONF = 0.4  # ниже — часто мусор и закрытые места
OV_SKIP = {"government", "worship", "church", "mosque", "synagogue", "temple", "park", "historic", "monument",
           "landmark", "cemetery", "military", "atm", "bank", "credit", "public", "community", "political",
           "embassy", "police", "fire", "station", "transportation", "airport", "parking", "gas", "fuel",
           "university", "college", "hospital", "structure", "natural", "beach", "mountain", "river", "lake",
           "plaza", "bridge", "residential", "library", "charging", "utility", "courthouse", "prison", "office_building"}
OV_RULES = [
    ("beauty", {"beauty", "salon", "barber", "barbershop", "hair", "hairdresser", "nail", "nails", "spa", "massage",
                "tattoo", "cosmetic", "cosmetics", "makeup", "eyelash", "brow", "tanning", "manicure", "piercing"}),
    ("food", {"restaurant", "cafe", "coffee", "bar", "pub", "bakery", "eatery", "food", "pizza", "pizzeria", "sushi",
              "burger", "dessert", "tea", "brewery", "winery", "catering", "confectionery", "butcher", "diner",
              "bistro", "canteen", "grill", "steakhouse", "gastropub", "shawarma", "kebab", "doner", "ice"}),
    ("auto", {"automotive", "car", "cars", "tire", "tires", "motorcycle", "vehicle", "truck", "auto"}),
    ("med", {"dental", "dentist", "clinic", "doctor", "medical", "health", "pharmacy", "veterinarian", "veterinary",
             "optometrist", "optician", "laboratory", "physiotherapy", "psychologist", "therapist", "chiropractor"}),
    ("stay", {"hotel", "lodging", "hostel", "motel", "resort", "inn", "apartments", "guest", "vacation"}),
    ("sport", {"gym", "fitness", "sport", "sports", "yoga", "pilates", "dance", "martial", "boxing", "swimming",
               "climbing", "bowling", "golf", "tennis"}),
    ("edu", {"school", "education", "learning", "tutor", "tutoring", "kindergarten", "preschool", "daycare",
             "language", "training", "childcare"}),
    ("fun", {"entertainment", "nightclub", "cinema", "karaoke", "escape", "arcade", "amusement", "theater", "theatre",
             "billiard", "billiards", "hookah", "game", "games"}),
    ("office", {"professional", "real", "estate", "lawyer", "legal", "accountant", "accounting", "insurance",
                "advertising", "marketing", "agency", "consultant", "consulting", "notary", "architect", "software",
                "corporate", "financial", "employment"}),
    ("service", {"service", "repair", "laundry", "cleaning", "florist", "flowers", "photographer", "photography",
                 "printing", "travel", "event", "party", "wedding", "moving", "storage", "tailor", "locksmith", "pet",
                 "funeral"}),
    ("shops", {"store", "shop", "shopping", "retail", "market", "boutique", "supermarket"}),
]
OV_KIND = {
    "restaurant": "ресторан", "cafe": "кафе", "coffee_shop": "кофейня", "bar": "бар", "pub": "паб",
    "bakery": "пекарня", "casual_eatery": "закусочная", "fast_food_restaurant": "фастфуд", "pizzaria": "пиццерия",
    "pizza_restaurant": "пиццерия", "sushi_restaurant": "суши", "dessert_shop": "десерты", "food_and_beverage_store": "продукты",
    "personal_or_beauty_service": "салон красоты", "beauty_salon": "салон красоты", "hair_salon": "парикмахерская",
    "barber_shop": "барбершоп", "nail_salon": "маникюр", "spa": "спа", "massage": "массаж", "tattoo_parlor": "тату",
    "automotive_service": "автосервис", "car_dealer": "автосалон", "auto_parts_store": "автозапчасти", "car_wash": "автомойка",
    "tire_shop": "шины", "dental_clinic": "стоматология", "clinic": "клиника", "doctor": "врач", "medical_center": "медцентр",
    "pharmacy_and_drug_store": "аптека", "pharmacy": "аптека", "veterinarian": "ветеринар", "optician": "оптика",
    "hotel": "гостиница", "lodging": "жильё", "hostel": "хостел", "guest_house": "гостевой дом", "resort": "курорт",
    "gym": "спортзал", "sport_or_fitness_facility": "спорт", "fitness_center": "фитнес", "yoga_studio": "йога",
    "dance_school": "танцы", "specialty_school": "курсы", "language_school": "языковая школа", "kindergarten": "детский сад",
    "driving_school": "автошкола", "education": "обучение", "place_of_learning": "обучение",
    "professional_service": "услуги", "real_estate_service": "недвижимость", "real_estate_agent": "недвижимость",
    "lawyer": "юрист", "legal_service": "юрист", "accountant": "бухгалтер", "insurance_agency": "страхование",
    "financial_service": "финансы", "advertising_agency": "реклама", "marketing_agency": "маркетинг",
    "corporate_or_business_office": "офис", "travel_service": "туризм", "travel_agency": "турагентство",
    "event_or_party_service": "праздники", "home_service": "услуги для дома", "technical_service": "техсервис",
    "wellness_service": "оздоровление", "photographer": "фотограф", "florist": "цветы", "laundry": "прачечная",
    "fashion_and_apparel_store": "одежда", "clothing_store": "одежда", "shoe_store": "обувь",
    "hardware_home_and_garden_store": "дом и сад", "electronics_store": "электроника", "furniture_store": "мебель",
    "jewelry_store": "ювелирный", "flower_shop": "цветы", "pet_store": "зоомагазин", "shopping": "магазин",
    "convenience_store": "продукты", "grocery_store": "продукты", "supermarket": "супермаркет",
    "cosmetics_store": "косметика", "book_store": "книги", "toy_store": "игрушки", "sporting_goods_store": "спорттовары",
    "nightclub": "ночной клуб", "karaoke": "караоке", "cinema": "кино", "escape_room": "квест", "hookah_bar": "кальянная",
    "entertainment": "развлечения", "arts_and_entertainment": "развлечения", "manufacturer": "производство",
}


def ov_category(cat, hier):
    """Категория Overture -> ключ категории Zorko (food, beauty ...) или None, если это не бизнес."""
    words = set(re.split(r"[>_\s]+", ((cat or "") + ">" + (hier or "")).lower())) - {""}
    if not words or set(re.split(r"[_\s]+", (cat or "").lower())) & OV_SKIP:
        return None
    for key, vocab in OV_RULES:
        if words & vocab:
            return key
    return None


def phone9(value):
    digits = re.sub(r"\D", "", (value or "").split(";")[0].split("|")[0])
    return digits[-9:] if len(digits) >= 9 else ""


def tkey(name):
    return re.sub(r"[^a-z0-9]", "", translit(name or ""))


def same_name(a, b):
    """Названия одного места: «Піца Ветерано» и «Pizza Veterano» сравниваем латиницей."""
    if not a or not b:
        return False
    if a == b:
        return True
    if min(len(a), len(b)) >= 5 and (a in b or b in a):
        return True
    return difflib.SequenceMatcher(None, a, b).ratio() >= .82


def ov_rows(box):
    if not os.path.exists(OV_DB):
        return []
    s, w, n, e = box
    con = sqlite3.connect("file:%s?mode=ro" % OV_DB, uri=True, timeout=30)
    con.row_factory = sqlite3.Row
    try:
        return con.execute("SELECT * FROM ov WHERE lat BETWEEN ? AND ? AND lon BETWEEN ? AND ? AND confidence>=?",
                           (s, n, w, e, OV_MIN_CONF)).fetchall()
    finally:
        con.close()


def ov_place(r, city, cc):
    webs = [u.strip() for u in (r["websites"] or "").split("|") if u.strip()]
    links = [u.strip() for u in (r["socials"] or "").split("|") if u.strip()] + [u for u in webs if is_social(u)]
    site = next((u for u in webs if not is_social(u)), "")
    socials, insta = [], ""
    for url in links:
        host = host_of(url)
        key = ("instagram" if "instagram" in host else "facebook" if ("facebook" in host or host.startswith("fb.")) else
               "telegram" if ("t.me" in host or "telegram" in host) else "tiktok" if "tiktok" in host else
               "youtube" if "youtu" in host else "whatsapp" if "wa.me" in host else host)
        if key == "instagram" and not insta:
            insta = instagram_handle(url)
        if key and not any(x.startswith(key + ":") for x in socials):
            socials.append("%s: %s" % (key, url))
    phone = (r["phones"] or "").split("|")[0].strip()
    email = (r["emails"] or "").split("|")[0].strip()
    state = site_state(site) if site else ("social" if socials else "none")
    cat = r["cat"] or ""
    return {"id": "ov/" + r["id"], "name": (r["name"] or "").strip()[:160],
            "kind": OV_KIND.get(cat, cat.replace("_", " ")), "lat": r["lat"], "lon": r["lon"],
            "address": (r["addr"] or "").strip()[:200], "city": city, "cc": (r["country"] or cc or "").lower(),
            "phone": phone, "email": email, "website": site, "socials": "; ".join(socials), "hours": "",
            "chain": 1 if r["brand"] else 0, "site_state": state, "instagram": insta, "wikidata": "",
            "ov_id": r["id"]}


def ov_enrich(con, o, p):
    """Совпавшему заведению из карты добавляем то, чего у него не было: телефон, почту, соцсети, сайт."""
    upd = {}
    if not o["phone"] and p["phone"]:
        upd["phone"] = p["phone"]
    if not o["email"] and p["email"]:
        upd["email"] = p["email"]
    have = o["socials"] or ""
    extra = [x for x in (p["socials"].split("; ") if p["socials"] else []) if x.split(":")[0] + ":" not in have]
    if extra:
        upd["socials"] = "; ".join([x for x in [have] + extra if x])
    if not o["instagram"] and p["instagram"]:
        upd["instagram"] = p["instagram"]
    if p["website"] and not o["website"] and not o["found_site"]:
        upd.update(found_site=p["website"], found_how="из Overture", site_state="found", checked_at=None)
    elif o["site_state"] == "none" and (upd.get("socials") or p["socials"]):
        upd["site_state"] = "social"
    if o["ov_id"] != p["ov_id"]:
        upd["ov_id"] = p["ov_id"]
    if not upd:
        return False
    merged = dict(o)
    merged.update(upd)
    upd["score"] = score_place(merged)
    con.execute("UPDATE places SET " + ", ".join(k + "=?" for k in upd) + " WHERE id=?",
                list(upd.values()) + [o["id"]])
    return True


def merge_overture(box, city, cc, cat_keys):
    """Добавляет заведения Overture в границах города. -> (новых, дополнено)."""
    rows = ov_rows(box)
    if not rows:
        return 0, 0
    keys = set(cat_keys)
    s, w, n, e = box
    cell = lambda lat, lon: (int(lat / 0.0015), int(lon / 0.0022))  # клетки ~160 м
    added = enriched = 0
    now = datetime.datetime.now().isoformat(timespec="seconds")
    with DB_LOCK, db() as con:
        old = [dict(r) for r in con.execute(
            "SELECT id, name, lat, lon, phone, email, website, found_site, socials, instagram, site_state, ov_id, "
            "address, chain, issues FROM places WHERE lat BETWEEN ? AND ? AND lon BETWEEN ? AND ?",
            (s - .01, n + .01, w - .015, e + .015))]
        grid, by_phone, by_ov = {}, {}, {}
        for o in old:
            o["tk"] = tkey(o["name"])
            grid.setdefault(cell(o["lat"], o["lon"]), []).append(o)
            if phone9(o["phone"]):
                by_phone.setdefault(phone9(o["phone"]), []).append(o)
            if o["ov_id"]:
                by_ov[o["ov_id"]] = o
        for r in rows:
            niche = ov_category(r["cat"], r["hier"])
            p = ov_place(r, city, cc)
            p["cat"] = niche or "other"
            p["ov_conf"] = float(r["confidence"] or 0)
            p["ov_src"] = r["ds"] if "ds" in r.keys() else ""
            if not p["name"]:
                continue
            match = by_ov.get(r["id"])
            if not match:
                tk, (ci, cj) = tkey(p["name"]), cell(p["lat"], p["lon"])
                for di in (-1, 0, 1):
                    for dj in (-1, 0, 1):
                        for o in grid.get((ci + di, cj + dj), ()):
                            if not match and meters(p["lat"], p["lon"], o["lat"], o["lon"]) < 150 and same_name(tk, o["tk"]):
                                match = o
            if not match and phone9(p["phone"]):
                match = next((o for o in by_phone.get(phone9(p["phone"]), ())
                              if meters(p["lat"], p["lon"], o["lat"], o["lon"]) < 2000), None)
            if match:
                if ov_enrich(con, match, p):
                    enriched += 1
                con.execute("UPDATE places SET ov_conf=max(coalesce(ov_conf,0), ?) WHERE id=?", (p["ov_conf"], match["id"]))
                if p["ov_src"]:
                    con.execute("UPDATE places SET ov_src=? WHERE id=?", (p["ov_src"], match["id"]))
                con.execute("UPDATE places SET area=? WHERE id=? AND coalesce(area,'')=''", (city, match["id"]))
                con.execute("INSERT OR IGNORE INTO place_areas(place_id, area) VALUES(?, ?)", (match["id"], city))
                if str(match["id"]).startswith("ov/"):
                    con.execute("UPDATE places SET hidden=0, hidden_why='' WHERE id=? AND hidden_why='закрылось'",
                                (match["id"],))
                continue
            if niche not in keys or not (p["phone"] or p["email"] or p["socials"] or p["website"]):
                continue  # не та ниша или написать некуда — новым не добавляем
            p["issues"] = "[]"
            p["score"] = score_place(p)
            con.execute("""INSERT OR IGNORE INTO places(id,name,kind,lat,lon,address,city,cc,phone,email,website,
                socials,hours,chain,site_state,wikidata,instagram,issues,score,status,note,found_at,hidden,hidden_why,ov_id)
                VALUES(:id,:name,:kind,:lat,:lon,:address,:city,:cc,:phone,:email,:website,:socials,:hours,
                :chain,:site_state,:wikidata,:instagram,:issues,:score,'new','',:found_at,0,'',:ov_id)""",
                        dict(p, found_at=now))
            con.execute("UPDATE places SET area=?, cat=?, ov_conf=?, ov_src=? WHERE id=?",
                        (city, p["cat"], p["ov_conf"], p["ov_src"], p["id"]))
            con.execute("INSERT OR IGNORE INTO place_areas(place_id, area) VALUES(?, ?)", (p["id"], city))
            added += 1
            o = dict(p, found_site="", tk=tkey(p["name"]))
            grid.setdefault(cell(p["lat"], p["lon"]), []).append(o)
            if phone9(p["phone"]):
                by_phone.setdefault(phone9(p["phone"]), []).append(o)
            by_ov[r["id"]] = o
    bump()
    return added, enriched


def run_scan(token, cities, cat_keys, cell_km=0):
    filters, seen = [], set()
    for key, _title, flt in CATEGORIES:
        if key in cat_keys:
            for f in flt:
                if f not in seen:
                    seen.add(f)
                    filters.append(f)
    if not filters:
        raise ValueError("Выберите хотя бы одну категорию.")

    # Сначала просим весь город одним запросом: так сервер карт нагружается в десятки раз
    # меньше и реже нас ограничивает. Если запрос не прошёл, делим участок на четыре части.
    tasks, city_boxes = [], []
    for i, city in enumerate(cities):
        setj(token, msg="Ищу на карте: %s" % city)
        name, cc, s, n, w, e = geocode(city)
        tasks.append([name, cc, (s, w, n, e), 0])
        city_boxes.append((name, cc, (s, w, n, e)))
        add_user_city(job_uid(token), name)  # теперь этот город в списке у того, кто искал
        if i + 1 < len(cities):
            pause(token, 1.2)  # правила бесплатного поиска городов: не чаще раза в секунду
        if not alive(token):
            return
    setj(token, total=len(tasks))

    failed = in_row = found = added = 0
    begun = time.time()
    i = 0
    while i < len(tasks):
        if not alive(token):
            return
        name, cc, box, depth = tasks[i]
        setj(token, msg="%s: участок %d из %d" % (name, i + 1, len(tasks)))
        try:
            elements = ask_map(
                filters, box, lambda: alive(token),
                lambda attempt, waited, nxt: setj(token, msg=(
                    "Серверы карт заняты, жду очередь: попытка %d, прошло %d с, следующая через %d с. "
                    "Можно остановить." % (attempt, waited, nxt))),
                timeout=120 if depth == 0 else 90, hedge=None if depth == 0 else 8,
                # Весь город одним запросом — самый лёгкий для серверов путь: ждём очередь подольше,
                # прежде чем делить город на части (части — это больше запросов к тем же серверам).
                max_wait=150 if depth == 0 else 120,
                note=lambda text: setj(token, msg="%s: %s. Можно остановить." % (name, text)), cc=cc)
            if not elements and depth == 0 and len(OVERPASS) > 1 and cc not in OWN_COUNTRIES:
                # пусто на целый город подозрительно: спрашиваем другое зеркало
                OVERPASS_NEXT[0] = (OVERPASS_NEXT[0] + 1) % len(OVERPASS)
                try:
                    elements = overpass(filters, box[0], box[1], box[2], box[3],
                                        alive=lambda: alive(token), attempts=1, timeout=80)
                except RuntimeError:
                    pass
            if not alive(token):
                return
            found += len(elements)
            added += save_places(elements, name, cc)
            setj(token, found=found, added=added)
            in_row = 0
        except RuntimeError as err:
            if not alive(token) or "stopped" in str(err):
                return
            if depth < MAX_SPLITS and len(tasks) < MAX_CELLS:
                for part in split_box(box):  # участок великоват или сервер занят: берём по частям
                    tasks.append([name, cc, part, depth + 1])
                setj(token, total=len(tasks), msg="%s: участок великоват, делю на части" % name)
            else:
                failed += 1
            in_row += 1
            if (found == 0 and (in_row >= 3 or time.time() - begun > 420)) or failed >= 8:
                raise RuntimeError(NO_MAP)
        i += 1
        setj(token, done=i)
        pause(token, PAUSE_BETWEEN_CELLS)
    ov_added = ov_more = 0
    for cname, ccc, cbox in city_boxes:
        if not alive(token):
            return
        setj(token, msg="%s: добавляю заведения и контакты из Overture" % cname)
        try:
            a, m = merge_overture(cbox, cname, ccc, cat_keys) if user_plan(job_uid(token))[2]["overture"] else (0, 0)
        except Exception as err:  # вторая база — бонус: её сбой не должен ломать поиск
            print("overture:", err)
            a = m = 0
        ov_added += a
        ov_more += m
        added += a
        setj(token, added=added)
    mark_chains()
    added = max(0, added - dedupe())
    rescore()
    msg = "Готово. Новых заведений: %d" % added
    if ov_added or ov_more:
        msg += " (из Overture: %d, дополнено контактов: %d)" % (ov_added, ov_more)
    if failed:
        msg += ", не получилось участков: %d" % failed
    setj(token, msg=msg)


# ---------- обновление базы: закрывшиеся заведения и свежие контакты ----------
REFRESH_DAYS = 7


def ov_ids_in(box):
    if not os.path.exists(OV_DB):
        return None
    s, w, n, e = box
    con = sqlite3.connect("file:%s?mode=ro" % OV_DB, uri=True, timeout=30)
    try:
        return {r[0] for r in con.execute("SELECT id FROM ov WHERE lat BETWEEN ? AND ? AND lon BETWEEN ? AND ?",
                                          (s, n, w, e))}
    finally:
        con.close()


def run_refresh(token):
    """Перепроверяет все города базы по свежим данным карты и Overture. Кого больше нет ни там,
    ни там — помечаем «закрылось» (из «Новых» уходит, в «Базе» остаётся с пометкой)."""
    filters, seen = [], set()
    for _key, _title, flt in CATEGORIES:
        for f in flt:
            if f not in seen:
                seen.add(f)
                filters.append(f)
    all_cats = [c[0] for c in CATEGORIES]
    with db() as con:
        areas = con.execute("""SELECT pa.area, MIN(p.lat), MAX(p.lat), MIN(p.lon), MAX(p.lon), MAX(p.cc)
            FROM place_areas pa JOIN places p ON p.id=pa.place_id GROUP BY pa.area ORDER BY COUNT(*) DESC""").fetchall()
    setj(token, total=len(areas))
    closed = reopened_before = added = 0
    skipped = []
    with db() as con:
        reopened_before = con.execute("SELECT COUNT(*) FROM places WHERE hidden_why='закрылось'").fetchone()[0]
    for i, (area, s, n, w, e, cc) in enumerate(areas):
        if not alive(token):
            return
        setj(token, done=i, msg="Обновляю базу: %s (%d из %d)" % (area, i + 1, len(areas)))
        cc = cc or "ua"
        box = (s - .005, w - .007, n + .005, e + .007)
        try:
            elements = ask_map(filters, box, lambda: alive(token), lambda *a: None,
                               timeout=120, hedge=None, max_wait=150, cc=cc)
        except RuntimeError:
            skipped.append(area)
            continue
        if not alive(token):
            return
        fresh = {"%s/%s" % (el.get("type"), el.get("id")) for el in elements}
        with db() as con:
            osm_ids = [r[0] for r in con.execute(
                "SELECT p.id FROM place_areas pa JOIN places p ON p.id=pa.place_id "
                "WHERE pa.area=? AND p.id NOT LIKE 'ov/%'", (area,))]
        if osm_ids and sum(1 for x in osm_ids if x in fresh) < len(osm_ids) * .5:
            skipped.append(area)  # карта ответила подозрительно мало — лучше ничего не трогать
            continue
        added += save_places(elements, area, cc)
        gone = [x for x in osm_ids if x not in fresh]
        ov_now = ov_ids_in(box)
        if ov_now:
            a, _m = merge_overture(box, area, cc, all_cats)
            added += a
            with db() as con:
                gone += [r[0] for r in con.execute(
                    "SELECT p.id FROM place_areas pa JOIN places p ON p.id=pa.place_id "
                    "WHERE pa.area=? AND p.id LIKE 'ov/%'", (area,)) if r[0][3:] not in ov_now]
        with DB_LOCK, db() as con:
            cur = con.executemany("UPDATE places SET hidden=1, hidden_why='закрылось' "
                                  "WHERE id=? AND coalesce(hidden_why,'')<>'закрылось'", [(x,) for x in gone])
            closed += max(0, cur.rowcount)
        bump()
    mark_chains()
    dedupe()
    rescore()
    with DB_LOCK, db() as con:
        con.execute("INSERT INTO settings(key, value) VALUES('last_refresh', ?) "
                    "ON CONFLICT(key) DO UPDATE SET value=excluded.value", (str(time.time()),))
        still = con.execute("SELECT COUNT(*) FROM places WHERE hidden_why='закрылось'").fetchone()[0]
    msg = "База обновлена: городов %d, закрылось %d, новых %d" % (len(areas) - len(skipped), closed, added)
    reopened = max(0, reopened_before + closed - still)
    if reopened:
        msg += ", снова открылись %d" % reopened
    if skipped:
        msg += ". Пропущены (карта не ответила): %s" % ", ".join(skipped[:5])
    setj(token, done=len(areas), msg=msg)


def auto_refresh():
    """Раз в неделю ночью обновляем базу сами (только на сервере)."""
    while True:
        time.sleep(1800)
        try:
            last = float(global_setting("last_refresh") or 0)
            night = 2 <= datetime.datetime.now().hour < 6
            if AUTH and night and time.time() - last > REFRESH_DAYS * 86400 and not any(j["running"] for j in JOBS.values()):
                start_job(0, "refresh", run_refresh)
            elif (AUTH and night and google_key() and google_auto() > 0 and not job_of(0)["running"]
                  and global_setting("google_auto_day") != datetime.date.today().isoformat()):
                start_job(0, "google", run_google_auto)
        except Exception as err:
            print("auto refresh:", err)


def run_ping(token):
    setj(token, total=len(OVERPASS))
    lines, ok = ping_servers(token)
    if not alive(token):
        return
    setj(token, done=len(OVERPASS),
         msg=" · ".join(lines) + ("" if ok else ". " + NO_MAP))


def run_parallel(token, items, work, report, workers=WORKERS):
    """Выполняет work(item) в несколько потоков. «Остановить» срабатывает сразу."""
    pending = list(reversed(items))  # забираем с конца, значит начинаем с самых приоритетных
    lock = threading.Lock()
    counter = {"done": 0}

    def worker():
        while alive(token):
            with lock:
                if not pending:
                    return
                item = pending.pop()
            try:
                work(item)
            except Exception:
                pass  # одно упавшее заведение не должно останавливать всю проверку
            with lock:
                counter["done"] += 1
                done = counter["done"]
            report(done, item)

    threads = [threading.Thread(target=worker, daemon=True) for _ in range(workers)]
    for t in threads:
        t.start()
    for t in threads:
        t.join()
    return counter["done"]


# ---------- живы ли соцсети заведения ----------
# Проверяем только то, что открыто без входа: Telegram (страница t.me показывает, есть ли аккаунт)
# и обычные ссылки (свой сайт, Taplink, YouTube). Instagram и Facebook без входа профиль не
# показывают — их честно помечаем «?» (проверить нельзя), а не «не работает».
TG_NAME = re.compile(r"^(?:https?://)?(?:www\.)?(?:t\.me|telegram\.me)/([A-Za-z0-9_]{5,32})/?$", re.I)
NO_CHECK = ("instagram.", "facebook.", "fb.", "fb.com", "tiktok.", "vk.com", "ok.ru")


def check_social_link(key, value):
    v = (value or "").strip()
    if key in ("whatsapp", "viber", "instagram", "facebook", "tiktok", "vk"):
        return "?"
    if key == "telegram" or "t.me/" in v or "telegram.me/" in v:
        m = TG_NAME.match(v if "/" in v else "https://t.me/" + v.lstrip("@"))
        if not m:
            return "?"  # ссылка-приглашение или номер — так не проверить
        try:
            req = urllib.request.Request("https://t.me/" + m.group(1), headers={"User-Agent": BROWSER_UA})
            with urllib.request.urlopen(req, timeout=12) as resp:
                page = resp.read(60000).decode("utf-8", errors="ignore")
        except Exception:
            return "?"
        return "ok" if "tgme_page_title" in page else "dead"
    if not re.match(r"^https?://", v, re.I):
        return "?"
    host = host_of(v)
    if any(h in host for h in NO_CHECK):
        return "?"
    public = host_is_public(host)
    if public is None:
        return "dead"  # такого домена больше нет
    if public is False:
        return "?"
    try:
        req = urllib.request.Request(v, headers={"User-Agent": BROWSER_UA, "Accept": "text/html"})
        with urllib.request.urlopen(req, timeout=12) as resp:
            return "ok" if resp.status < 400 else "?"
    except urllib.error.HTTPError as err:
        return "dead" if err.code in (404, 410) else "?"
    except Exception:
        return "?"


def check_socials(token, mine, deep):
    """Перед поиском сайтов проверяем, живы ли соцсети заведений. -> (проверено, мёртвых ссылок)."""
    with db() as con:
        rows = [dict(r) for r in con.execute(
            "SELECT id, socials FROM places WHERE hidden=0 AND coalesce(socials,'')<>''" +
            ("" if deep else " AND social_at IS NULL") + mine + " ORDER BY score DESC")]
    jobs = []
    for r in rows:
        links = []
        for part in (r["socials"] or "").split(";"):
            key, _, value = part.partition(":")
            key, value = key.strip().lower(), value.strip()
            if key and value:
                links.append((key, value))
        jobs.append((r["id"], links))
    if not jobs:
        return 0, 0
    dead_total = 0
    now = datetime.datetime.now().isoformat(timespec="seconds")

    def one(job):
        pid, links = job
        return pid, {k: check_social_link(k, v) for k, v in links}

    setj(token, total=len(jobs), done=0, msg="Проверяю, живы ли соцсети заведений")
    batch = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=16) as pool:
        for n, (pid, result) in enumerate(pool.map(one, jobs), 1):
            if not alive(token):
                pool.shutdown(wait=False, cancel_futures=True)
                break
            dead_total += sum(1 for x in result.values() if x == "dead")
            batch.append((json.dumps(result, ensure_ascii=False), now, pid))
            if len(batch) >= 200:
                with DB_LOCK, db() as con:
                    con.executemany("UPDATE places SET social_check=?, social_at=? WHERE id=?", batch)
                batch.clear()
            if n % 20 == 0:
                setj(token, done=n, msg="Проверяю соцсети: %d из %d, не работают: %d" % (n, len(jobs), dead_total))
    if batch:
        with DB_LOCK, db() as con:
            con.executemany("UPDATE places SET social_check=?, social_at=? WHERE id=?", batch)
    rescore()
    return len(jobs), dead_total


def run_check(token, deep, insta=False):
    """Ищет сайты у тех, у кого их нет в карте, и проверяет все известные сайты."""
    with db() as con:
        known = {}
        for row in con.execute("SELECT name, website, found_site FROM places "
                               "WHERE (website<>'' OR found_site<>'') AND hidden=0"):
            site = row["website"] or row["found_site"]
            if site and not is_social(site):
                known.setdefault(normalize_name(row["name"]), site)
        mine = my_cities_sql(job_uid(token))
        where = "site_state='none' AND hidden=0" + ("" if deep else " AND searched_at IS NULL") + mine
        to_find = [dict(r) for r in con.execute("SELECT * FROM places WHERE " + where + " ORDER BY score DESC")]
        where2 = "site_state IN ('site','found') AND hidden=0" + ("" if deep else " AND checked_at IS NULL") + mine
        waiting = con.execute("SELECT COUNT(*) n FROM places WHERE " + where2).fetchone()["n"]

    soc_checked, soc_dead = check_socials(token, mine, deep)  # сначала — живы ли соцсети
    if not alive(token):
        return

    if not to_find and not waiting:
        if soc_checked:
            setj(token, msg="Соцсети проверены: %d заведений, не работают ссылок: %d. Сайты уже проверены раньше."
                 % (soc_checked, soc_dead))
            return
        setj(token, msg="Проверять нечего: сначала найдите заведения, или всё уже проверено. "
                        "Чтобы пройти всё заново, включите «проверить всё заново».")
        return

    # Одинаковые названия — одно и то же заведение или сеть: ищем сайт один раз на название.
    groups = {}
    for p in to_find:
        groups.setdefault(normalize_name(p["name"]), []).append(p)
    leaders = sorted((g[0] for g in groups.values()), key=lambda p: -p["score"])
    rest = [p for g in groups.values() for p in g[1:]]

    total = len(to_find) + waiting
    setj(token, total=total)
    counts = {"found": 0}
    guard = threading.Lock()
    now = lambda: datetime.datetime.now().isoformat(timespec="seconds")

    def remember(p, site, how):
        state = "social" if is_social(site) else "found"
        with DB_LOCK, db() as con:
            con.execute("UPDATE places SET found_site=?, found_how=?, site_state=?, searched_at=?, "
                        "issues='[]', checked_at=NULL, score=? WHERE id=?",
                        (site, how, state, now(), score_place(dict(p, site_state=state, issues=[])), p["id"]))
        with guard:
            counts["found"] += 1

    def search_one(p):
        if not alive(token):
            return
        site, how = find_site(p, known)
        if not alive(token):
            return
        if site:
            known.setdefault(normalize_name(p["name"]), site)
            remember(p, site, how)
        else:
            with DB_LOCK, db() as con:
                con.execute("UPDATE places SET searched_at=? WHERE id=?", (now(), p["id"]))
        bump()

    def report_find(done, item):
        setj(token, done=done, found=counts["found"],
             msg="Ищу сайт: %s (%d из %d)" % (item["name"][:38], done, total))

    run_parallel(token, leaders, search_one, report_find)
    if not alive(token):
        return

    # Остальным заведениям с тем же названием сайт уже известен, сеть для этого не нужна.
    for p in rest:
        site = known.get(normalize_name(p["name"]))
        if site:
            remember(p, site, "такое же название в базе")
        else:
            with DB_LOCK, db() as con:
                con.execute("UPDATE places SET searched_at=? WHERE id=?", (now(), p["id"]))
    bump()
    done_find = len(to_find)
    setj(token, done=done_find, found=counts["found"])

    # Поиск аккаунтов в Instagram: идёт по одному запросу в секунду, поэтому
    # берём только самые приоритетные заведения.
    counts["insta"] = 0
    if insta and alive(token):
        with db() as con:
            where3 = ("site_state='none' AND hidden=0 AND instagram=''" + ("" if deep else " AND insta_at IS NULL") +
                      my_cities_sql(job_uid(token)))
            to_insta = [dict(r) for r in con.execute(
                "SELECT * FROM places WHERE " + where3 + " ORDER BY score DESC LIMIT ?", (INSTAGRAM_LIMIT,))]
        setj(token, total=done_find + len(to_insta))
        for number, place in enumerate(to_insta):
            if not alive(token) or INSTA_OFF[0]:
                break
            setj(token, msg="Ищу в Instagram: %s (%d из %d)" % (place["name"][:34], number + 1, len(to_insta)))
            handle, _display = find_instagram(place)
            if not alive(token):
                return
            with DB_LOCK, db() as con:
                con.execute("UPDATE places SET instagram=?, insta_at=?, score=? WHERE id=?",
                            (handle, now(), score_place(dict(place, instagram=handle)), place["id"]))
            if handle:
                counts["insta"] += 1
            bump()
            done_find += 1
            setj(token, done=done_find, found=counts["found"])

    # Сайты, которые только что нашлись, проверяем в этом же заходе.
    with db() as con:
        to_check = [dict(r) for r in con.execute("SELECT id, website, found_site FROM places WHERE " + where2)]
    total = done_find + len(to_check)
    setj(token, total=total)
    counts["bad"] = 0

    def check_one(p):
        if not alive(token):
            return
        issues = check_site(p["website"] or p["found_site"])
        if not alive(token):
            return
        with DB_LOCK, db() as con:
            row = con.execute("SELECT * FROM places WHERE id=?", (p["id"],)).fetchone()
            if row:
                con.execute("UPDATE places SET issues=?, checked_at=?, score=? WHERE id=?",
                            (json.dumps(issues, ensure_ascii=False), now(),
                             score_place(dict(row, issues=issues)), p["id"]))
        if issues:
            with guard:
                counts["bad"] += 1
        bump()

    def report_check(done, item):
        setj(token, done=done_find + done, msg="Проверяю сайты: %d из %d" % (done, len(to_check)))

    run_parallel(token, to_check, check_one, report_check)
    if not alive(token):
        return
    message = ("Готово. Нашли сайтов: %d (столько заведений ушло из списка). Проверено сайтов: %d, с проблемами: %d."
               % (counts["found"], len(to_check), counts["bad"]))
    if insta:
        message += " Аккаунтов в Instagram нашлось: %d." % counts["insta"]
        if INSTA_OFF[0]:
            message += " " + INSTA_OFF[0] + " Попробуйте через час."
    setj(token, done=total, msg=message)


# ---------- черновик сообщения и выгрузка ----------

# Что полезного будет на сайте — своё для каждого вида заведений.
BENEFITS = [
    (("пекарня", "кондитерская", "шоколад", "мороженое", "мясная лавка", "сыры", "деликатесы", "овощи"),
     {"ru": ("ассортимент и цены", "предзаказ и доставка", "фото витрины"),
      "ua": ("асортимент і ціни", "передзамовлення і доставка", "фото вітрини")}),
    (("кафе", "ресторан", "фастфуд", "бар", "паб", "пивная", "кофе", "чай", "фуд-корт"),
     {"ru": ("меню с ценами и фото", "бронь столика", "доставка и самовывоз"),
      "ua": ("меню з цінами і фото", "бронь столика", "доставка і самовивіз")}),
    (("парикмахерская", "салон красоты", "барбершоп", "ногтевая студия", "массаж", "тату",
      "косметика", "спа", "сауна", "груминг", "парфюмерия"),
     {"ru": ("онлайн-запись", "прайс на услуги", "фото работ"),
      "ua": ("онлайн-запис", "прайс на послуги", "фото робіт")}),
    (("автосервис", "шиномонтаж", "автомойка", "автозапчасти", "автосалон", "автошкола",
      "мотосалон", "велосипеды"),
     {"ru": ("список услуг с ценами", "запись на удобное время", "как к вам доехать"),
      "ua": ("перелік послуг з цінами", "запис на зручний час", "як до вас доїхати")}),
    (("стоматология", "клиника", "врач", "ветклиника", "аптека", "лаборатория", "оптика",
      "физиотерапия", "медтехника"),
     {"ru": ("услуги и цены", "запись к нужному специалисту", "отзывы пациентов"),
      "ua": ("послуги і ціни", "запис до потрібного спеціаліста", "відгуки пацієнтів")}),
    (("гостиница", "хостел", "гостевой дом", "апартаменты", "мотель", "домик"),
     {"ru": ("номера и цены", "бронь напрямую, без комиссии посредникам", "фото и условия"),
      "ua": ("номери і ціни", "бронь напряму, без комісії посередникам", "фото і умови")}),
    (("фитнес", "спорткомплекс", "танцы", "боулинг", "скалодром", "конный клуб", "спорттовары"),
     {"ru": ("расписание занятий", "цены на абонементы", "запись на пробное"),
      "ua": ("розклад занять", "ціни на абонементи", "запис на пробне")}),
    (("детский сад", "языковая школа", "музыкальная школа", "курсы", "колледж", "детский центр",
      "учебный центр"),
     {"ru": ("программы и цены", "расписание", "запись на пробное занятие"),
      "ua": ("програми і ціни", "розклад", "запис на пробне заняття")}),
    (("цветы", "ателье", "ювелирный", "часы", "фотостудия", "прачечная", "химчистка", "ремонт",
      "типография", "копицентр", "прокат", "турагентство", "ключи"),
     {"ru": ("услуги и цены", "примеры работ", "заказ прямо со страницы"),
      "ua": ("послуги і ціни", "приклади робіт", "замовлення прямо зі сторінки")}),
]
# Как вид заведения называется по-украински: это попадает в текст письма.
KIND_UA = {
    "кафе": "кав'ярня", "ресторан": "ресторан", "фастфуд": "фастфуд", "бар": "бар", "паб": "паб",
    "пивная": "пивна", "мороженое": "морозиво", "фуд-корт": "фуд-корт", "пекарня": "пекарня",
    "кондитерская": "кондитерська", "кофе": "кава", "чай": "чай", "деликатесы": "делікатеси",
    "мясная лавка": "м'ясна лавка", "овощи и фрукты": "овочі і фрукти", "алкоголь": "алкоголь",
    "напитки": "напої", "рыба и морепродукты": "риба і морепродукти", "сыры": "сири",
    "шоколад": "шоколад", "парикмахерская": "перукарня", "салон красоты": "салон краси",
    "косметика": "косметика", "массаж": "масаж", "тату-салон": "тату-салон",
    "ногтевая студия": "нігтьова студія", "парфюмерия": "парфумерія", "сауна": "сауна", "спа": "спа",
    "автосервис": "автосервіс", "шиномонтаж": "шиномонтаж", "автозапчасти": "автозапчастини",
    "автосалон": "автосалон", "мотосалон": "мотосалон", "велосипеды": "велосипеди",
    "автомойка": "автомийка", "автошкола": "автошкола", "стоматология": "стоматологія",
    "клиника": "клініка", "врач": "лікар", "ветклиника": "ветклініка", "аптека": "аптека",
    "физиотерапия": "фізіотерапія", "лаборатория": "лабораторія", "оптометрист": "оптометрист",
    "оптика": "оптика", "слуховые аппараты": "слухові апарати", "медтехника": "медтехніка",
    "гостиница": "готель", "гостевой дом": "гостьовий будинок", "хостел": "хостел", "мотель": "мотель",
    "апартаменты": "апартаменти", "домик": "будиночок", "фитнес": "фітнес-клуб",
    "спорткомплекс": "спорткомплекс", "танцы": "танці", "конный клуб": "кінний клуб",
    "боулинг": "боулінг", "скалодром": "скеледром", "спорттовары": "спорттовари",
    "рыбалка": "рибалка", "туризм": "туризм", "языковая школа": "мовна школа",
    "музыкальная школа": "музична школа", "курсы": "курси", "детский сад": "дитячий садок",
    "колледж": "коледж", "детский центр": "дитячий центр", "учебный центр": "навчальний центр",
    "прачечная": "пральня", "химчистка": "хімчистка", "ремонт обуви": "ремонт взуття",
    "ключи и замки": "ключі та замки", "фотостудия": "фотостудія", "турагентство": "турагенція",
    "цветы": "квіти", "ритуальные услуги": "ритуальні послуги", "ателье": "ательє",
    "ювелирный": "ювелірний магазин", "часы": "годинники", "копицентр": "копіцентр",
    "типография": "друкарня", "груминг": "грумінг", "склады": "склади", "прокат": "прокат",
    "недвижимость": "нерухомість", "юрист": "юрист", "бухгалтер": "бухгалтер",
    "страхование": "страхування", "реклама": "реклама", "IT-компания": "IT-компанія",
    "архитектор": "архітектор", "компания": "компанія", "кадровое агентство": "кадрова агенція",
    "турагент": "турагент", "нотариус": "нотаріус", "финансы": "фінанси",
    "ночной клуб": "нічний клуб", "кинотеатр": "кінотеатр", "караоке": "караоке",
    "кальянная": "кальянна", "зал для мероприятий": "зала для подій", "компьютерный клуб": "комп'ютерний клуб",
    "коворкинг": "коворкінг", "квест-комната": "квест-кімната", "игровые автоматы": "ігрові автомати",
    "батутный парк": "батутний парк", "аквапарк": "аквапарк", "мини-гольф": "міні-гольф",
    "игровой зал": "ігрова зала", "хакерспейс": "хакерспейс", "настольные игры": "настільні ігри",
    "игрушки": "іграшки", "музыкальный магазин": "музичний магазин", "музыкальные инструменты": "музичні інструменти",
    "видеоигры": "відеоігри", "товары для праздника": "товари для свята", "товары для хобби": "товари для хобі",
    "художественный салон": "художній салон", "товары для рукоделия": "товари для рукоділля",
}
# Города, записанные в карте по-русски, в украинском письме пишем по-украински.
CITY_UA = {
    "киев": "Київ", "львов": "Львів", "харьков": "Харків", "одесса": "Одеса", "днепр": "Дніпро",
    "запорожье": "Запоріжжя", "николаев": "Миколаїв", "винница": "Вінниця", "чернигов": "Чернігів",
    "черкассы": "Черкаси", "сумы": "Суми", "ровно": "Рівне", "хмельницкий": "Хмельницький",
    "черновцы": "Чернівці", "тернополь": "Тернопіль", "ивано-франковск": "Івано-Франківськ",
    "луцк": "Луцьк", "кропивницкий": "Кропивницький", "мариуполь": "Маріуполь",
    "кривой рог": "Кривий Ріг", "белая церковь": "Біла Церква", "бровары": "Бровари",
    "ирпень": "Ірпінь", "дрогобыч": "Дрогобич", "трускавец": "Трускавець", "борисполь": "Бориспіль",
    "вишневое": "Вишневе", "каменец-подольский": "Кам'янець-Подільський", "умань": "Умань",
    "житомир": "Житомир", "полтава": "Полтава", "херсон": "Херсон", "ужгород": "Ужгород",
}
DEFAULT_BENEFIT = {"ru": ("услуги и цены", "часы работы и контакты", "как вас найти"),
                   "ua": ("послуги і ціни", "години роботи і контакти", "як вас знайти")}
ISSUE_WORDS = {
    "нет HTTPS": {"ru": "браузер помечает его как небезопасный: нет сертификата",
                  "ua": "браузер позначає його як небезпечний: немає сертифіката"},
    "нет мобильной версии": {"ru": "с телефона им пользоваться неудобно, а с телефона заходит больше половины людей",
                             "ua": "з телефона ним користуватися незручно, а з телефона заходить більше половини людей"},
    "сайт не открывается": {"ru": "он сейчас вообще не открывается", "ua": "він зараз взагалі не відкривається"},
    "домен есть, сайта нет": {"ru": "домен есть, а страницы на нём нет", "ua": "домен є, а сторінки на ньому немає"},
    "сайт ведёт в соцсеть": {"ru": "адрес ведёт в соцсеть, а не на сайт", "ua": "адреса веде в соцмережу, а не на сайт"},
    "на странице почти нет текста": {"ru": "на странице почти нет информации о вас",
                                     "ua": "на сторінці майже немає інформації про вас"},
    "адрес сайта некорректный": {"ru": "адрес сайта в справочниках записан с ошибкой",
                                 "ua": "адреса сайту в довідниках записана з помилкою"},
    "нет кнопки звонка": {"ru": "с телефона нельзя позвонить вам в одно касание — номер приходится копировать",
                          "ua": "з телефона не можна подзвонити вам в один дотик — номер доводиться копіювати"},
    "нет описания для Google": {"ru": "у сайта нет описания для Google, поэтому в поиске он показывается хуже конкурентов",
                                "ua": "у сайту немає опису для Google, тому в пошуку він показується гірше за конкурентів"},
}

BROKEN = ("сайт не открывается", "домен есть, сайта нет", "сайт ведёт в соцсеть", "адрес сайта некорректный")


def site_verdict(p, issues):
    """Что с сайтом: none — нет, social — только соцсети, broken — не работает, bad — есть проблемы,
    ok — в порядке, unchecked — ещё не проверяли."""
    state = p["site_state"] or "none"
    if state not in ("site", "found"):
        return state if state == "social" else "none"
    if any(i in BROKEN for i in issues):
        return "broken"
    if not p["checked_at"]:
        return "unchecked"
    return "bad" if issues else "ok"


KIND_UA.setdefault('супермаркет', 'супермаркет')
KIND_UA.setdefault('продукты', 'продукти')
KIND_UA.setdefault('хозтовары', 'господарські товари')
KIND_UA.setdefault('одежда', 'одяг')
KIND_UA.setdefault('ломбард', 'ломбард')
KIND_UA.setdefault('обувь', 'взуття')
KIND_UA.setdefault('телефоны', 'телефони')
KIND_UA.setdefault('электроника', 'електроніка')
KIND_UA.setdefault('мебель', 'меблі')
KIND_UA.setdefault('стройматериалы', 'будматеріали')
KIND_UA.setdefault('товары для дома', 'товари для дому')
KIND_UA.setdefault('зоомагазин', 'зоомагазин')
KIND_UA.setdefault('подарки', 'подарунки')
KIND_UA.setdefault('книги', 'книги')
KIND_UA.setdefault('канцтовары', 'канцтовари')
KIND_UA.setdefault('киоск', 'кіоск')
KIND_UA.setdefault('универмаг', 'універмаг')
KIND_UA.setdefault('бытовая химия', 'побутова хімія')
KIND_UA.setdefault('компьютеры', "комп'ютери")
KIND_UA.setdefault('ткани', 'тканини')
KIND_UA.setdefault('садовый центр', 'садовий центр')
KIND_UA.setdefault('фермерский магазин', 'фермерська крамниця')
KIND_UA.setdefault('текстиль', 'текстиль')
KIND_UA.setdefault('товары для сна', 'товари для сну')
KIND_UA.setdefault('кухни', 'кухні')
KIND_UA.setdefault('декор', 'декор')
KIND_UA.setdefault('освещение', 'освітлення')
KIND_UA.setdefault('краски', 'фарби')
KIND_UA.setdefault('оптовая торговля', 'оптова торгівля')
KIND_UA.setdefault('секонд-хенд', 'секонд-хенд')
KIND_UA.setdefault('бутик', 'бутик')
KIND_UA.setdefault('сумки', 'сумки')
KIND_UA.setdefault('детские товары', 'дитячі товари')
KIND_UA.setdefault('заморозка', 'заморожені продукти')
KIND_UA.setdefault('орехи', 'горіхи')
KIND_UA.setdefault('вода', 'вода')
KIND_UA.setdefault('вино', 'вино')
KIND_UA.setdefault('табак', 'тютюн')
KIND_UA.setdefault('вейп-шоп', 'вейп-шоп')
KIND_UA.setdefault('автозапчасти', 'автозапчастини')
KIND_UA.setdefault('шины', 'шини')
KIND_UA.setdefault('бытовая техника', 'побутова техніка')
KIND_UA.setdefault('магазин', 'магазин')
KIND_UA.setdefault('баня', 'лазня')
KIND_UA.setdefault('кредиты', 'кредити')
KIND_UA.setdefault('букмекер', 'букмекер')
KIND_UA.setdefault('лотерея', 'лотерея')
KIND_UA.setdefault('камины', 'каміни')
KIND_UA.setdefault('двери', 'двері')
KIND_UA.setdefault('окна', 'вікна')
KIND_UA.setdefault('напольные покрытия', 'підлогові покриття')
KIND_UA.setdefault('плитка', 'плитка')
KIND_UA.setdefault('сантехника', 'сантехніка')
KIND_UA.setdefault('медтовары', 'медтовари')


def benefits_for(kind, lang):
    for keys, texts in BENEFITS:
        if any(k in (kind or "") for k in keys):
            return texts[lang]
    return DEFAULT_BENEFIT[lang]


def issue_phrase(issue, lang):
    """Одна находка проверки — живой фразой с последствием для клиента. Неизвестная — None."""
    if issue in ISSUE_WORDS:
        return ISSUE_WORDS[issue][lang]
    year = re.search(r"в подвале (\d{4}) год", issue)
    if year:
        return ({"ru": "последнее обновление на нём датировано %s годом — люди думают, что заведение заброшено",
                 "ua": "останнє оновлення на ньому датоване %s роком — люди думають, що заклад покинутий"}[lang]) % year.group(1)
    builder = re.search(r"конструкторе \(([^)]+)\)", issue)
    if builder:
        return ({"ru": "он собран на конструкторе %s — выглядит шаблонно, и его легко обогнать",
                 "ua": "він зібраний на конструкторі %s — виглядає шаблонно, і його легко обігнати"}[lang]) % builder.group(1)
    slow = re.search(r"грузится (\d+) сек", issue)
    if slow:
        return ({"ru": "он грузится %s секунд — половина людей закрывает страницу уже после трёх",
                 "ua": "він вантажиться %s секунд — половина людей закриває сторінку вже після трьох"}[lang]) % slow.group(1)
    return None


def issue_words(issues, lang):
    """Первая находка проверки живой фразой."""
    for issue in issues:
        w = issue_phrase(issue, lang)
        if w:
            return w
    return {"ru": "есть что улучшить", "ua": "є що покращити"}[lang]


SITE_RECHECK_DAYS = 14


def analyze_site_now(uid, p):
    """Перед черновиком проверяем сайт заведения, если не проверяли последние 2 недели. -> свежая строка."""
    if p["site_state"] not in ("site", "found"):
        return p
    since = (datetime.datetime.now() - datetime.timedelta(days=SITE_RECHECK_DAYS)).isoformat()
    if p["checked_at"] and p["checked_at"] > since:
        return p
    issues = check_site(p["website"] or p["found_site"])
    with DB_LOCK, db() as con:
        row = con.execute("SELECT * FROM places WHERE id=?", (p["id"],)).fetchone()
        if row:
            con.execute("UPDATE places SET issues=?, checked_at=?, score=? WHERE id=?",
                        (json.dumps(issues, ensure_ascii=False), now(), score_place(dict(row, issues=issues)), p["id"]))
        p2 = con.execute(PLACE_SELECT + "WHERE p.id=?", (uid, p["id"])).fetchone()
    bump()
    return p2 or p


def contact_line(p):
    return " · ".join(x for x in (p["phone"], p["email"], p["socials"]) if x)


def draft_variants(p, settings, rivals=0):
    """Продающие тексты под конкретное заведение: короткий (мессенджеры), письмо и разговор по телефону.
    rivals — сколько похожих заведений в том же городе уже с сайтом (настоящая цифра из базы)."""
    lang = settings.get("lang") if settings.get("lang") in ("ru", "ua") else "ua"
    ua = lang == "ua"
    seed = int(hashlib.md5(p["id"].encode("utf-8")).hexdigest()[:8], 16)
    pick = lambda options, salt=0: options[(seed + salt) % len(options)]
    cap = lambda t: t[:1].upper() + t[1:]

    name = re.sub(r'["«»„“”]', "", p["name"]).strip() or p["name"]
    city, kind = (p["city"] or ""), (p["kind"] or "")
    issues = json.loads(p["issues"] or "[]")
    site = (p["website"] or p["found_site"] or "").replace("https://", "").replace("http://", "").rstrip("/")
    verdict = site_verdict(p, issues)
    # сайт, который не открывается, для клиента — всё равно что нет сайта: продаём новый, а не переделку
    has_site = verdict in ("bad", "ok", "unchecked")
    phrases = [w for w in (issue_phrase(i, lang) for i in issues) if w]
    me = (settings.get("my_name") or "").strip()
    offer = (settings.get("offer") or "").strip()
    b1, b2, b3 = benefits_for(kind, lang)
    where = (" на " + p["address"]) if p["address"] else ""
    if ua:
        kind = KIND_UA.get(kind, kind) or "заклад"
        city = CITY_UA.get(city.lower(), city)
    else:
        kind = kind or "заведение"
    in_city = ((" у місті " if ua else " в городе ") + city) if city else ""
    query = ("%s %s" % (kind, city)).strip()
    sign = ("\n\n— %s" % me) if me else ""
    T = (lambda u, r: u if ua else r)

    # ---------- зачепка: что мы увидели
    if p["site_state"] == "none":
        intro = pick([
            T("Шукав %s%s і натрапив на «%s»%s — але сайту у вас не знайшов.",
              "Искал %s%s и наткнулся на «%s»%s — но сайта у вас не нашёл.") % (kind, in_city, name, where),
            T("Знайшов «%s» на карті%s%s, а от сайту у вас немає.",
              "Нашёл «%s» на карте%s%s, а вот сайта у вас нет.") % (name, in_city, where),
            T("Побачив «%s» серед закладів%s — і не знайшов вашого сайту.",
              "Увидел «%s» среди заведений%s — и не нашёл вашего сайта.") % (name, in_city)], 1)
    elif p["site_state"] == "social":
        intro = pick([
            T("Знайшов «%s» — у вас є сторінка в соцмережі, але власного сайту немає.",
              "Нашёл «%s» — у вас есть страница в соцсети, но своего сайта нет.") % name,
            T("Бачу «%s» у соцмережах, а сайту, де все зібрано в одному місці, у вас немає.",
              "Вижу «%s» в соцсетях, а сайта, где всё собрано в одном месте, у вас нет.") % name], 1)
    elif verdict == "broken":
        intro = pick([
            T("Хотів зайти на ваш сайт (%s), а %s.", "Хотел зайти на ваш сайт (%s), а %s.") % (site, issue_words(issues, lang)),
            T("Знайшов «%s» на карті, перейшов на сайт %s — а %s.",
              "Нашёл «%s» на карте, перешёл на сайт %s — а %s.") % (name, site, issue_words(issues, lang))], 1)
    elif verdict == "bad" and len(phrases) >= 2:
        intro = T("Подивився ваш сайт (%s) і знайшов %d проблеми, через які ви втрачаєте клієнтів:\n%s",
                  "Посмотрел ваш сайт (%s) и нашёл %d проблемы, из-за которых вы теряете клиентов:\n%s") % (
                      site, len(phrases[:4]), "\n".join("❌ " + cap(w) for w in phrases[:4]))
    elif verdict == "bad":
        intro = T("Подивився ваш сайт (%s) — %s.", "Посмотрел ваш сайт (%s) — %s.") % (site, issue_words(issues, lang))
    else:
        intro = T("Подивився ваш сайт (%s): він працює, але клієнтів з нього ви втрачаєте більше, ніж могли б.",
                  "Посмотрел ваш сайт (%s): он работает, но клиентов с него вы теряете больше, чем могли бы.") % site

    # ---------- боль: что они теряют прямо сейчас
    if verdict == "broken":
        loss = T("Адресу сайту люди бачать у Google і на картах, переходять — і отримують помилку. Це гірше, ніж зовсім без сайту: "
                 "людина вирішує, що заклад закрився, і йде до конкурента.",
                 "Адрес сайта люди видят в Google и на картах, переходят — и получают ошибку. Это хуже, чем вовсе без сайта: "
                 "человек решает, что заведение закрылось, и уходит к конкуренту.")
    elif has_site:
        loss = T("Більшість людей відкривають сайт з телефона і за 3–5 секунд вирішують: лишитися чи піти до конкурента. "
                 "Якщо головне не видно одразу — вони йдуть.",
                 "Большинство людей открывают сайт с телефона и за 3–5 секунд решают: остаться или уйти к конкуренту. "
                 "Если главное не видно сразу — они уходят.")
    else:
        loss = pick([
            T("Щодня люди шукають «%s» у Google і на картах — і обирають тих, у кого є сайт з цінами, фото і кнопкою «Подзвонити». "
              "Зараз ці клієнти йдуть повз вас.",
              "Каждый день люди ищут «%s» в Google и на картах — и выбирают тех, у кого есть сайт с ценами, фото и кнопкой «Позвонить». "
              "Сейчас эти клиенты проходят мимо вас.") % query,
            T("Перш ніж прийти, людина гуглить заклад. Не знайшла сайт — відкрила сусідній, де все видно. "
              "Так ви щодня віддаєте клієнтів конкурентам, навіть не знаючи про це.",
              "Прежде чем прийти, человек гуглит заведение. Не нашёл сайт — открыл соседнее, где всё видно. "
              "Так вы каждый день отдаёте клиентов конкурентам, даже не зная об этом.")], 2)
    rival = ""
    if rivals >= 3 and city and verdict in ("none", "social", "broken"):
        rival = T("Конкурентів із сайтом%s: уже %d — і саме вони забирають тих, хто шукає «%s».",
                  "Конкурентов с сайтом%s: уже %d — и именно они забирают тех, кто ищет «%s».") % (
                      in_city, rivals, query)

    # ---------- выгоды
    found = T("вас знаходять у Google і на картах за запитом «%s» — це люди, які вже готові прийти",
              "вас находят в Google и на картах по запросу «%s» — это люди, которые уже готовы прийти") % query
    buttons = T("кнопки «Подзвонити», «Маршрут», «Написати» — клієнт звертається до вас в один дотик",
                "кнопки «Позвонить», «Маршрут», «Написать» — клиент обращается к вам в одно касание")
    trust = T("солідний вигляд: закладу з сайтом довіряють більше і обирають частіше",
              "солидный вид: заведению с сайтом доверяют больше и выбирают чаще")
    always = T("сайт працює 24/7 і показується всім, а не лише тим, кому покаже алгоритм Instagram",
               "сайт работает 24/7 и показывается всем, а не только тем, кому покажет алгоритм Instagram")
    phone = T("відкривається за секунду з телефона і виглядає сучасно",
              "открывается за секунду с телефона и выглядит современно")
    own = T("це ваша власна площадка: її не заблокують і не «уріжуть» охоплення, як у соцмережах",
            "это ваша собственная площадка: её не заблокируют и не «порежут» охваты, как в соцсетях")
    if has_site:
        short_list = [phone, b1, buttons, found, trust]
        full_list = [phone, b1, b2, b3, buttons, found, trust, always]
    else:
        short_list = [found, b1, b2, buttons, always]
        full_list = [found, b1, b2, b3, buttons, trust, always, own]
    bullets = lambda items, mark: "\n".join("%s %s" % (mark, cap(x)) for x in items)
    head = T("Що дасть вам сайт:", "Что даст вам сайт:") if not has_site else \
        T("Що зміниться після переробки:", "Что изменится после переделки:")
    if verdict == "broken":
        head = T("Що дасть вам новий робочий сайт:", "Что даст вам новый рабочий сайт:")

    payback = T("Сайт окупається, якщо приводить хоча б 2–3 нових клієнтів на місяць, а далі працює на вас роками. "
                "Кожен місяць без нього — це клієнти, які вже пішли до інших.",
                "Сайт окупается, если приводит хотя бы 2–3 новых клиента в месяц, а дальше работает на вас годами. "
                "Каждый месяц без него — это клиенты, которые уже ушли к другим.")
    who = (T("Я %s.", "Я %s.") % offer) if offer else T("Я роблю сайти для місцевого бізнесу.", "Я делаю сайты для местного бизнеса.")
    free = T("Щоб ви нічим не ризикували: я безкоштовно зроблю макет сайту саме для «%s» — подивитеся і вирішите. "
             "Без передоплати і без зобов'язань.",
             "Чтобы вы ничем не рисковали: я бесплатно сделаю макет сайта именно для «%s» — посмотрите и решите. "
             "Без предоплаты и без обязательств.") % name
    cta = pick([
        T("Напишіть «+» у відповідь — і за 1–2 дні надішлю, як це виглядатиме у вас.",
          "Напишите «+» в ответ — и через 1–2 дня пришлю, как это будет выглядеть у вас."),
        T("Відповідайте «так» — і я почну макет для вас вже сьогодні.",
          "Ответьте «да» — и я начну макет для вас уже сегодня.")], 3)
    greet = pick(T(["Вітаю!", "Доброго дня!", "Добрий день!"], ["Здравствуйте!", "Добрый день!", "Доброго дня!"]))

    short = "%s %s\n\n%s%s\n\n%s\n%s\n\n%s %s%s" % (
        greet, intro, loss, (" " + rival) if rival else "", head, bullets(short_list, "✅"), free, cta, sign)
    letter = "%s\n\n%s %s\n\n%s%s\n\n%s\n%s\n\n%s\n\n%s %s\n\n%s%s" % (
        greet, intro, who, loss, ("\n\n" + rival) if rival else "", head, bullets(full_list, "—"),
        payback, free, "", cta, sign)
    letter = letter.replace(" \n\n", "\n\n")
    subject = (T("«%s»: ви втрачаєте клієнтів без сайту", "«%s»: вы теряете клиентов без сайта") if not has_site else
               T("«%s»: що заважає сайту приводити клієнтів", "«%s»: что мешает сайту приводить клиентов")) % name
    if verdict == "broken":
        subject = T("«%s»: ваш сайт не працює", "«%s»: ваш сайт не работает") % name

    # ---------- разговор по телефону с ответами на возражения
    call_intro = intro
    if verdict == "bad" and len(phrases) >= 2:  # в разговоре список не зачитаешь — перечисляем через «;»
        call_intro = T("Подивився ваш сайт (%s): %s.", "Посмотрел ваш сайт (%s): %s.") % (site, "; ".join(phrases[:3]))
    if ua:
        call = ("Розмова з «%s»\n\n"
                "1. Доброго дня! Мене звати%s. %s Хвилинку, по справі вашого закладу.\n"
                "2. %s\n"
                "3. %s%s\n"
                "4. Що ви отримаєте: %s; %s; %s.\n"
                "5. %s\n"
                "6. Закрити: «На який номер у Viber чи Telegram надіслати макет?»\n\n"
                "Якщо кажуть:\n"
                "• «У нас є Instagram» — «Чудово, сайт його не замінює, а підсилює: Instagram показує дописи не всім, "
                "а сайт знаходять у Google ті, хто шукає «%s» прямо зараз».\n"
                "• «Дорого» — «Сайт окупається 2–3 новими клієнтами на місяць. А макет — безкоштовно, ви нічим не ризикуєте».\n"
                "• «Клієнтів і так вистачає» — «Тоді сайт допоможе піднімати ціну і вибирати клієнтів. "
                "А сезон буває різний — краще, щоб потік не залежав від нього».\n"
                "• «Нам не треба» / «Подумаємо» — «Розумію. Давайте я просто надішлю макет — подивитеся, коли буде час, "
                "і вирішите. На який номер?»") % (
                    name, (" " + me) if me else "", who,
                    call_intro if (has_site or verdict == "broken") else T("Знайшов вас на карті%s. Підкажіть, сайт у вас є?", "") % in_city,
                    loss, (" " + rival) if rival else "", found, b1, buttons, free, query)
    else:
        call = ("Разговор с «%s»\n\n"
                "1. Добрый день! Меня зовут%s. %s Минутку, по делу вашего заведения.\n"
                "2. %s\n"
                "3. %s%s\n"
                "4. Что вы получите: %s; %s; %s.\n"
                "5. %s\n"
                "6. Закрыть: «На какой номер в Viber или Telegram прислать макет?»\n\n"
                "Если говорят:\n"
                "• «У нас есть Instagram» — «Отлично, сайт его не заменяет, а усиливает: Instagram показывает посты не всем, "
                "а сайт находят в Google те, кто ищет «%s» прямо сейчас».\n"
                "• «Дорого» — «Сайт окупается 2–3 новыми клиентами в месяц. А макет — бесплатно, вы ничем не рискуете».\n"
                "• «Клиентов и так хватает» — «Тогда сайт поможет поднимать цену и выбирать клиентов. "
                "А сезон бывает разный — лучше, чтобы поток от него не зависел».\n"
                "• «Нам не надо» / «Подумаем» — «Понимаю. Давайте я просто пришлю макет — посмотрите, когда будет время, "
                "и решите. На какой номер?»") % (
                    name, (" " + me) if me else "", who,
                    call_intro if (has_site or verdict == "broken") else "Нашёл вас на карте%s. Подскажите, сайт у вас есть?" % in_city,
                    loss, (" " + rival) if rival else "", found, b1, buttons, free, query)
    titles = T(("Коротко: Telegram, Viber, Instagram", "Лист на пошту", "Що сказати по телефону"),
               ("Коротко: Telegram, Viber, Instagram", "Письмо на почту", "Что сказать по телефону"))
    return {
        "name": p["name"],
        "contact": contact_line(p),
        "analysis": {"verdict": verdict, "site": site, "issues": issues},
        "variants": [
            {"key": "short", "title": titles[0], "text": short},
            {"key": "mail", "title": titles[1], "text": T("Тема: %s\n\n%s", "Тема: %s\n\n%s") % (subject, letter)},
            {"key": "call", "title": titles[2], "text": call},
        ],
    }


def csv_cell(value):
    """Не даём Excel принять текст из карты за формулу."""
    text = "" if value is None else str(value)
    if text[:1] in ("=", "@", "\t") or (text[:1] in ("+", "-") and not re.match(r"^[+\-][\d\s()\-]+$", text)):
        return "'" + text
    return text


def export_csv(ids=None, uid=0):
    status_ru = dict(STATUSES)
    out = io.StringIO()
    writer = csv.writer(out, delimiter=";")
    writer.writerow(["Приоритет", "Название", "Категория", "Адрес", "Город", "Телефон", "Email", "Соцсети",
                     "Сайт", "Откуда сайт", "Состояние", "Проблемы сайта", "Статус", "Заметка",
                     "Часы работы", "На карте"])
    with db() as con:
        rows = con.execute(PLACE_SELECT + "ORDER BY p.score DESC, p.name", (uid,))
        for p in rows:
            if ids is not None and p["id"] not in ids:
                continue
            writer.writerow([csv_cell(v) for v in (
                p["score"], p["name"], p["kind"], p["address"], p["city"], p["phone"], p["email"], p["socials"],
                p["website"] or p["found_site"], p["found_how"] or ("из карты" if p["website"] else ""),
                SITE_STATES.get(p["site_state"], ""), "; ".join(json.loads(p["issues"] or "[]")),
                status_ru.get(p["status"], p["status"]), p["note"], p["hours"], map_link(p))])
    return out.getvalue().encode("utf-8-sig")


def save_csv_file(ids=None, uid=0):
    """Кладёт выгрузку рядом с программой и открывает эту папку."""
    data = export_csv(ids, uid)
    rows = max(0, data.decode("utf-8-sig").strip().count("\n"))
    path = os.path.join(BASE, "zorko_export.csv")
    try:
        with open(path, "wb") as f:
            f.write(data)
    except PermissionError:  # прежний файл открыт в Excel
        path = os.path.join(BASE, "zorko_export_%s.csv" % datetime.datetime.now().strftime("%H%M%S"))
        with open(path, "wb") as f:
            f.write(data)
    if hasattr(os, "startfile") and "--no-browser" not in sys.argv:
        try:
            os.startfile(BASE)
        except OSError:
            pass
    return path, rows


# ---------- веб-сервер ----------

class Handler(BaseHTTPRequestHandler):
    server_version = "Zorko"

    def log_message(self, *args):
        pass

    def reply(self, code, body, ctype="application/json; charset=utf-8", extra=None):
        if isinstance(body, (dict, list)):
            body = json.dumps(body, ensure_ascii=False).encode("utf-8")
        elif isinstance(body, str):
            body = body.encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        if "Cache-Control" not in (extra or {}):
            self.send_header("Cache-Control", "no-store")
        for key, value in (extra or {}).items():
            self.send_header(key, value)
        self.end_headers()
        self.wfile.write(body)

    def local_only(self):
        host = (self.headers.get("Host") or "").rsplit(":", 1)[0]
        if host not in ("127.0.0.1", "localhost"):
            self.reply(403, {"error": "forbidden"})
            return False
        return True

    def client_ip(self):
        fwd = (self.headers.get("X-Forwarded-For") or "").split(",")[-1].strip()
        return fwd or self.client_address[0]

    def session_token(self):
        for part in (self.headers.get("Cookie") or "").split(";"):
            key, _, value = part.strip().partition("=")
            if key == "zs":
                return value
        return ""

    def user(self):
        """id вошедшего; на своём компьютере всегда 0; None — не вошёл."""
        if not AUTH:
            return 0
        token = self.session_token()
        if not token:
            return None
        with db() as con:
            row = con.execute("SELECT s.uid FROM sessions s JOIN users u ON u.id=s.uid "
                              "WHERE s.token=? AND s.expires>? AND coalesce(u.blocked, 0)=0",
                              (token_key(token), time.time())).fetchone()
        if not row:
            return None
        uid = row["uid"]
        if time.time() - SEEN.get(uid, 0) > 120:
            SEEN[uid] = time.time()
            with DB_LOCK, db() as con:
                con.execute("UPDATE users SET last_seen=? WHERE id=?",
                            (datetime.datetime.now().isoformat(timespec="seconds"), uid))
        return uid

    def do_GET(self):
        if not self.local_only():
            return
        url = urllib.parse.urlparse(self.path)
        query = urllib.parse.parse_qs(url.query)
        uid = self.user()
        if uid is None:
            if url.path == "/":
                self.reply(200, LOGIN_PAGE, "text/html; charset=utf-8")
            elif url.path == "/favicon.ico":
                self.reply(204, b"", "image/x-icon")
            else:
                self.reply(401, {"error": "Войдите заново."})
            return
        if url.path == "/":
            self.reply(200, PAGE, "text/html; charset=utf-8")
        elif url.path == "/favicon.ico":
            self.reply(204, b"", "image/x-icon")
        elif url.path == "/api/state":
            job = dict(job_of(uid))
            job["eta"] = 0
            if job["running"] and job["done"]:
                job["eta"] = int((time.time() - job["started"]) / job["done"] * (job["total"] - job["done"]))
            with db() as con:
                mine = my_cities_sql(uid)
                stats = {r["site_state"]: r["n"] for r in con.execute(
                    "SELECT site_state, COUNT(*) n FROM places WHERE hidden=0" + mine + " GROUP BY site_state")}
                stats["hidden"] = con.execute("SELECT COUNT(*) n FROM places WHERE hidden=1" + mine).fetchone()["n"]
            me = None
            if AUTH:
                with db() as con:
                    row = con.execute("SELECT login FROM users WHERE id=?", (uid,)).fetchone()
                me = {"login": row["login"] if row else "", "owner": uid == 1,
                      "invite": global_setting("invite") if uid == 1 else "", "id": uid,
                      "google": bool(user_plan(uid)[2].get("google")) and bool(google_key()),
                      "google_info": google_info() if uid == 1 else None}
            self.reply(200, {"job": job, "rev": REV[0], "stats": stats, "settings": get_settings(uid), "me": me,
                             "categories": [[c[0], c[1]] for c in CATEGORIES], "statuses": STATUSES})
        elif url.path == "/api/places":
            q = {k: v[0] for k, v in query.items()}
            conds, args, base, base_args, order = list_filter(q, uid)
            offset = max(0, int(q.get("offset") or 0))
            limit = max(1, min(1000, int(q.get("limit") or 200)))
            inner = "(" + PLACE_SELECT + ")"
            where = (" WHERE " + " AND ".join(conds)) if conds else ""
            bwhere = (" WHERE " + " AND ".join(base)) if base else ""
            with db() as con:
                total = con.execute("SELECT COUNT(*) FROM " + inner + where, [uid] + args).fetchone()[0]
                rows = [dict(r) for r in con.execute("SELECT * FROM " + inner + where + " ORDER BY " + order +
                                                     " LIMIT ? OFFSET ?", [uid] + args + [limit, offset])]
                c = con.execute("SELECT SUM(status='new'), SUM(status<>'new') FROM " + inner + bwhere,
                                [uid] + base_args).fetchone()
                wider = 0
                if offset == 0 and q.get("fresh") in ("2", "g"):  # сколько найдётся, если ослабить «актуальность»
                    wc, wa = list_filter(dict(q, fresh="1"), uid)[:2]
                    wider = con.execute("SELECT COUNT(*) FROM " + inner + " WHERE " + " AND ".join(wc),
                                        [uid] + wa).fetchone()[0]
                cities = None
                if offset == 0:
                    cities = [[r[0], r[1]] for r in con.execute(
                        "SELECT city, COUNT(*) FROM places WHERE hidden=0 AND coalesce(city,'')<>''" +
                        my_cities_sql(uid) + " GROUP BY city ORDER BY COUNT(*) DESC LIMIT 500")]
            slim = []
            for r in rows:
                r["issues"] = json.loads(r["issues"] or "[]")
                r["site"] = r["website"] or r["found_site"] or ""
                r["map"] = map_link(r)
                slim.append({k: r[k] for k in LIST_FIELDS})
            body = json.dumps({"rev": REV[0], "places": slim, "total": total, "cities": cities, "wider": wider,
                               "counts": {"new": c[0] or 0, "base": c[1] or 0}},
                              ensure_ascii=False, separators=(",", ":"))
            self.reply(200, body.encode("utf-8"))
        elif url.path == "/api/draft":
            with db() as con:
                p = con.execute(PLACE_SELECT + "WHERE p.id=?", (uid, query.get("id", [""])[0])).fetchone()
            if not p:
                self.reply(404, {"error": "Заведение не найдено."})
            else:
                g = google_check_one(uid, p["id"])  # проверка в Google при первом открытии (если есть ключ)
                p = analyze_site_now(uid, p)  # сайт есть — смотрим, рабочий ли он и что в нём не так
                with db() as con:  # сколько похожих заведений в том же городе уже с сайтом
                    rivals = con.execute("SELECT count(*) FROM places WHERE kind=? AND city=? AND hidden=0 "
                                         "AND site_state IN ('site','found') AND id<>?",
                                         (p["kind"] or "", p["city"] or "", p["id"])).fetchone()[0] if p["kind"] and p["city"] else 0
                out = draft_variants(p, get_settings(uid), rivals)
                out["google"] = g or (p["g_status"] or "")
                with db() as con:
                    fresh = con.execute(PLACE_SELECT + "WHERE p.id=?", (uid, p["id"])).fetchone()
                if fresh:
                    out["contact"] = contact_line(fresh)
                    out["place"] = {k: fresh[k] for k in ("instagram", "socials", "phone", "mobile", "phone_kind", "email", "site_state", "found_site")}
                self.reply(200, out)
        elif url.path == "/api/members":
            self.reply(200, {"members": members_list(uid) if AUTH else []})
        elif url.path == "/api/avatar":
            try:
                aid = int(query.get("id", ["0"])[0])
            except ValueError:
                aid = 0
            with db() as con:
                row = con.execute("SELECT avatar, avatar_type FROM users WHERE id=?", (aid,)).fetchone()
            if not row or not row["avatar"] or row["avatar_type"] not in ("image/png", "image/jpeg", "image/webp"):
                self.reply(404, {"error": "нет аватара"})
            else:
                self.reply(200, bytes(row["avatar"]), row["avatar_type"],
                           {"Cache-Control": "private, max-age=31536000, immutable", "X-Content-Type-Options": "nosniff"})
        elif url.path == "/api/users":
            if not (AUTH and uid == 1):
                self.reply(403, {"error": "Только для владельца."})
            else:
                self.reply(200, {"users": users_list()})
        elif url.path == "/api/plans":
            self.reply(200, {"plans": plans_table(), "order": PLAN_ORDER, "mine": plan_info(uid) if AUTH else None})
        elif url.path == "/api/export.csv":
            if AUTH and not user_plan(uid)[2]["export"]:
                self.reply(403, {"error": "Выгрузки в CSV нет в вашем тарифе."})
                return
            self.reply(200, export_csv(None, uid), "text/csv; charset=utf-8",
                       {"Content-Disposition": 'attachment; filename="zorko.csv"'})
        else:
            self.reply(404, {"error": "not found"})

    def do_POST(self):
        if not self.local_only():
            return
        if self.headers.get("X-Zorko") != "1":  # запросы принимаются только от окна самой программы
            self.reply(403, {"error": "forbidden"})
            return
        try:
            length = min(int(self.headers.get("Content-Length") or 0), 2000000)
            data = json.loads(self.rfile.read(length).decode("utf-8") or "{}")
            path = urllib.parse.urlparse(self.path).path
            extra = {}
            if path in ("/api/login", "/api/register"):
                login, password = str(data.get("login", "")).strip(), str(data.get("password", ""))
                if path == "/api/login":
                    uid = login_user(login, password, self.client_ip())
                else:
                    uid = register_user(login, password, str(data.get("invite", "")), self.client_ip())
                self.reply(200, {"ok": True}, extra={"Set-Cookie": "zs=%s; Path=/; Max-Age=%d; HttpOnly; Secure; "
                                                     "SameSite=Lax" % (new_session(uid), SESSION_DAYS * 86400)})
                return
            uid = self.user()
            if uid is None:
                self.reply(401, {"error": "Войдите заново."})
                return
            if path == "/api/logout":
                with DB_LOCK, db() as con:
                    con.execute("DELETE FROM sessions WHERE token=?", (token_key(self.session_token()),))
                self.reply(200, {"ok": True},
                           extra={"Set-Cookie": "zs=; Path=/; Max-Age=0; HttpOnly; Secure; SameSite=Lax"})
                return
            if path == "/api/profile":
                if not AUTH:
                    raise ValueError("Профиль есть только в версии на сервере.")
                save_profile(uid, data)
                self.reply(200, {"ok": True})
                return
            if path in ("/api/grant", "/api/plans-save"):
                if not (AUTH and uid == 1):
                    raise ValueError("Подписками управляет только владелец.")
                if path == "/api/grant":
                    grant_plan(int(data.get("id") or 0), str(data.get("plan") or ""), int(data.get("days") or 0))
                else:
                    save_plans(data.get("plans"))
                self.reply(200, {"ok": True})
                return
            if path == "/api/closed":
                place_id = str(data.get("id", ""))
                with DB_LOCK, db() as con:
                    if data.get("closed"):
                        con.execute("UPDATE places SET hidden=1, hidden_why='закрыто (отметка)', alive=0 WHERE id=?", (place_id,))
                    else:
                        con.execute("UPDATE places SET hidden=0, hidden_why='' WHERE id=? AND hidden_why IN ('закрылось','закрыто (отметка)')", (place_id,))
                bump()
                self.reply(200, {"ok": True, "rev": REV[0]})
                return
            if path == "/api/user-block":
                if not (AUTH and uid == 1):
                    raise ValueError("Только владелец может закрывать доступ.")
                set_blocked(int(data.get("id") or 0), bool(data.get("block")))
                self.reply(200, {"ok": True})
                return
            if path == "/api/export":
                try:
                    need_feature(uid, "export", "Выгрузки в CSV")
                except ValueError as err:
                    self.reply(403, {"error": str(err)})
                    return
                filt = data.get("filters")
                ids = list_ids(uid, {k: str(v) for k, v in filt.items()}) if isinstance(filt, dict) else None
                self.reply(200, export_csv(ids, uid), "text/csv; charset=utf-8")
                return
            if path == "/api/scan":
                cities = [c.strip() for c in str(data.get("cities", "")).split(",") if c.strip()]
                if not cities:
                    raise ValueError("Введите город.")
                if len(cities) > MAX_CITIES:
                    raise ValueError("За один раз можно искать не больше %d городов." % MAX_CITIES)
                _k, _u, plan = user_plan(uid)
                if len(cities) > plan["cities"]:
                    raise ValueError("В тарифе %s за один поиск — до %d %s." % (
                        plan["title"], plan["cities"], "города" if plan["cities"] == 1 else "городов"))
                need_quota(uid, "scan", "scans_day", "поиски")
                cats = [str(c) for c in (data.get("cats") or [])]
                start_job(uid, "scan", run_scan, cities, cats, float(data.get("cell_km") or 5))
                count_use(uid, "scan")
            elif path == "/api/check":
                if data.get("insta"):
                    need_feature(uid, "insta", "Поиска Instagram")
                need_quota(uid, "check", "checks_day", "проверки сайтов")
                start_job(uid, "check", run_check, bool(data.get("deep")), bool(data.get("insta")))
                count_use(uid, "check")
            elif path == "/api/google-check":
                need_feature(uid, "google", "Проверки в Google")
                if not google_key():
                    raise ValueError("Ключ Google ещё не задан: владелец вписывает его в «Google-ключ».")
                start_job(uid, "google", run_google, uid, data.get("filters") if isinstance(data.get("filters"), dict) else {})
            elif path == "/api/google-key":
                if AUTH and uid != 1:
                    raise ValueError("Ключ Google задаёт только владелец.")
                with DB_LOCK, db() as con:
                    if "key" in data:
                        key = str(data.get("key") or "").strip()
                        if key and not re.match(r"^[A-Za-z0-9_\-]{20,80}$", key):
                            raise ValueError("Это не похоже на ключ Google (он начинается с AIza…).")
                        con.execute("INSERT INTO settings(key, value) VALUES('google_key', ?) "
                                    "ON CONFLICT(key) DO UPDATE SET value=excluded.value", (key,))
                    if data.get("det") not in (None, ""):
                        con.execute("INSERT INTO settings(key, value) VALUES('google_det_limit', ?) "
                                    "ON CONFLICT(key) DO UPDATE SET value=excluded.value",
                                    (str(max(0, min(32, int(data["det"])))),))
                    if data.get("auto") not in (None, ""):
                        con.execute("INSERT INTO settings(key, value) VALUES('google_auto', ?) "
                                    "ON CONFLICT(key) DO UPDATE SET value=excluded.value",
                                    (str(max(0, min(1000, int(data["auto"])))),))
                    if data.get("limit") not in (None, ""):
                        con.execute("INSERT INTO settings(key, value) VALUES('google_limit', ?) "
                                    "ON CONFLICT(key) DO UPDATE SET value=excluded.value",
                                    (str(max(0, min(1000, int(data["limit"])))),))
                extra["google"] = google_info()
            elif path == "/api/refresh":
                if AUTH and uid != 1:
                    raise ValueError("Обновлять всю базу может только владелец.")
                start_job(uid, "refresh", run_refresh)
            elif path == "/api/ping":
                start_job(uid, "ping", run_ping)
            elif path == "/api/stop":
                stop_job(uid)
            elif path == "/api/place":
                status = str(data.get("status", "new"))
                if status not in dict(STATUSES):
                    raise ValueError("Неизвестный статус.")
                with DB_LOCK, db() as con:
                    place_id = str(data.get("id", ""))
                    set_mark(con, uid, place_id, "status", status)
                    set_mark(con, uid, place_id, "note", str(data.get("note", ""))[:2000])
                bump()
            elif path == "/api/mark-site":
                place_id = str(data.get("id", ""))
                site = normalize_url(str(data.get("site", "")).strip())[:400]
                if site and not re.match(r"^https?://[^\s/]+\.[^\s/]+", site):
                    raise ValueError("Не похоже на адрес сайта. Пример: example.com")
                with DB_LOCK, db() as con:
                    row = con.execute("SELECT * FROM places WHERE id=?", (place_id,)).fetchone()
                    if not row:
                        raise ValueError("Заведение не найдено.")
                    state = "social" if (site and is_social(site)) else ("found" if site else row["site_state"])
                    con.execute("UPDATE places SET found_site=?, found_how=?, site_state=?, searched_at=?, "
                                "issues='[]', checked_at=NULL, score=? WHERE id=?",
                                (site, "нашли вручную" if site else "", state,
                                 datetime.datetime.now().isoformat(timespec="seconds"),
                                 score_place(dict(row, site_state=state, issues=[])), place_id))
                bump()
            elif path == "/api/hide":
                ids = [str(i) for i in (data.get("ids") or [])][:5000]
                hide = 1 if data.get("hide", True) else -1  # -1: «вернуть» даже то, что спрятано как повтор
                with DB_LOCK, db() as con:
                    for i in ids:
                        set_mark(con, uid, i, "hidden", hide)
                bump()
            elif path == "/api/settings":
                with DB_LOCK, db() as con:
                    for key in ("my_name", "offer", "ui", "lang"):
                        if key in data:
                            con.execute("INSERT INTO user_settings(uid, key, value) VALUES(?, ?, ?) "
                                        "ON CONFLICT(uid, key) DO UPDATE SET value=excluded.value",
                                        (uid, key, str(data[key])[:4000]))
            elif path == "/api/export-file":
                need_feature(uid, "export", "Выгрузки в CSV")
                filt = data.get("filters")
                extra["path"], extra["rows"] = save_csv_file(
                    list_ids(uid, {k: str(v) for k, v in filt.items()}) if isinstance(filt, dict) else None, uid)
            elif path == "/api/clear":
                if any(j["running"] for j in JOBS.values()):
                    raise ValueError("Сначала дождитесь, пока закончатся все поиски.")
                if AUTH and uid != 1:
                    raise ValueError("Очистить общую базу может только владелец.")
                with DB_LOCK, db() as con:
                    # то, с чем вы уже работали («База»), не удаляем никогда
                    con.execute("DELETE FROM marks WHERE status='new' AND coalesce(note,'')=''")
                    con.execute("DELETE FROM places WHERE id NOT IN (SELECT place_id FROM marks)")
                    con.execute("DELETE FROM place_areas WHERE place_id NOT IN (SELECT id FROM places)")
                bump()
            else:
                self.reply(404, {"error": "not found"})
                return
            self.reply(200, dict({"ok": True, "rev": REV[0]}, **extra))
        except ValueError as err:
            self.reply(400, {"error": str(err)})
        except Exception as err:
            self.reply(500, {"error": "Ошибка программы: %s" % err})


PAGE = r"""<!doctype html>
<html lang="ru">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Zorko</title>
<meta name="theme-color" content="#030303">
<style>
:root{
  color-scheme:dark;
  --bg:#030303;--card:rgba(9,9,11,.9);--card2:#0c0c0f;
  --ink:#F2F2F6;--ink2:#C6C7D2;--mute:#8E8FA0;
  --line:rgba(255,255,255,.08);--line2:rgba(255,255,255,.16);
  --acc:#FF8F8F;--acc2:#FF3030;--acc-rgb:255,120,120;--acc-ink:#1a0707;
  --good:#6FD39A;--warn:#FFCF70;--bad:#FF6B6B;
  --font:"Segoe UI Variable Text","Segoe UI",system-ui,-apple-system,Roboto,sans-serif;
  --disp:"Segoe UI Variable Display","Segoe UI Variable Text","Segoe UI",system-ui,sans-serif;
  --mono:"Cascadia Mono","Cascadia Code","JetBrains Mono",Consolas,ui-monospace,monospace;
  --e2:cubic-bezier(.16,1,.3,1);--e3:cubic-bezier(.77,0,.18,1);--eo:cubic-bezier(.23,1,.32,1);
  --r:8px;--gut:clamp(16px,4vw,56px)
}
*{box-sizing:border-box}
html{color-scheme:dark;scroll-behavior:smooth}
body{margin:0;background:var(--bg);color:var(--ink);font:15px/1.5 var(--font);-webkit-font-smoothing:antialiased;overflow-x:hidden}
::selection{background:rgba(var(--acc-rgb),.35);color:#fff}
.mono{font-family:var(--mono);font-size:11.5px;letter-spacing:.09em;text-transform:uppercase;color:var(--mute)}

/* фон: живая сетка + вуаль */
#bg{position:fixed;inset:0;width:100%;height:100%;display:block;z-index:0}
.veil{position:fixed;inset:0;z-index:0;pointer-events:none;
  background:linear-gradient(90deg,rgba(3,3,3,.92) 0,rgba(3,3,3,.82) 34%,rgba(3,3,3,.38) 68%,rgba(3,3,3,.14) 100%)}
.veil2{position:fixed;inset:0;z-index:0;pointer-events:none;background:rgba(3,3,3,.86);opacity:var(--vs,0);transition:opacity .2s linear}

/* прелоадер-счётчик */
#pre{position:fixed;inset:0;z-index:50;background:var(--bg);display:flex;align-items:flex-end;justify-content:space-between;
  padding:var(--gut);transition:transform 1.1s var(--e3)}
#pre .n{font:600 clamp(64px,12vw,160px)/.85 var(--disp);letter-spacing:-.04em;font-variant-numeric:tabular-nums}
#pre .l{position:absolute;left:0;bottom:0;height:2px;width:100%;background:linear-gradient(90deg,var(--acc2),var(--acc));transform-origin:left;transform:scaleX(var(--p,0));transition:transform .25s var(--eo);box-shadow:0 0 18px rgba(var(--acc-rgb),.6)}
body.ld #pre{transform:translateY(-100%)}
#pre[hidden]{display:none}

/* раскладка */
main{position:relative;z-index:1;max-width:1560px;margin:0 auto;padding:0 var(--gut) 40px;display:flex;flex-direction:column;gap:22px}
header{position:sticky;top:0;z-index:5;display:flex;flex-wrap:wrap;align-items:center;justify-content:space-between;gap:12px;
  padding:18px 0;margin:0 calc(-1 * var(--gut));padding-left:var(--gut);padding-right:var(--gut);
  transition:background .3s,backdrop-filter .3s,border-color .3s;border-bottom:1px solid transparent}
header.sc{background:rgba(5,5,7,.94);border-bottom-color:var(--line)}
.brand{display:flex;align-items:center;gap:10px;font-weight:650;font-size:15px;letter-spacing:-.005em}
.brand svg{color:var(--acc);transition:transform .6s var(--e2)}
.brand:hover svg{transform:rotate(90deg)}
#stats{font-family:var(--mono);font-size:11.5px;letter-spacing:.06em;color:var(--mute);text-align:right}

/* герой */
.hero{min-height:min(74svh,720px);display:flex;flex-direction:column;justify-content:flex-end;gap:18px;padding:8vh 0 12px}
.hero h1{font:650 clamp(38px,6.2vw,92px)/1.02 var(--disp);letter-spacing:-.035em;margin:0;max-width:13ch;text-wrap:balance}
.hero h1 .acc{color:var(--acc)}
.lead{font-size:clamp(15px,1.25vw,18px);color:var(--ink2);max-width:52ch;margin:0;text-wrap:pretty}
.wd{display:inline-block;overflow:hidden;vertical-align:top;padding-bottom:.08em;margin-bottom:-.08em}
.wd>span{display:inline-block;transform:translateY(115%);transition:transform 1.2s var(--e2)}
.in .wd>span{transform:none}
.tiles{display:grid;grid-template-columns:repeat(5,minmax(0,1fr));gap:1px;background:var(--line);border:1px solid var(--line);border-radius:12px;overflow:hidden;margin-top:18px}
.tile{background:rgba(7,7,9,.9);padding:16px 18px;display:flex;flex-direction:column;gap:6px;transition:background .3s}
.tile:hover{background:rgba(14,14,18,.9)}
.tile b{font:600 clamp(26px,2.6vw,38px)/1 var(--disp);letter-spacing:-.03em;font-variant-numeric:tabular-nums}
.tile.hot b{color:var(--acc)}
@media (max-width:760px){.tiles{grid-template-columns:repeat(2,minmax(0,1fr))}.tile:first-child{grid-column:1/-1}#stats{display:none}}

/* reveal */
[data-r]{opacity:0;transform:translateY(22px);transition:opacity .9s var(--e2),transform 1.1s var(--e2);transition-delay:var(--dl,0s)}
[data-r].in{opacity:1;transform:none}

/* секции */
.sec-h{display:flex;align-items:baseline;gap:14px;margin:0 0 14px;flex-wrap:wrap}
.sec-h h2{font:650 clamp(20px,1.8vw,26px)/1.1 var(--disp);letter-spacing:-.02em;margin:0}
.sec-h .hint{margin-left:auto;text-transform:none;letter-spacing:.02em}
.panel{position:relative;background:var(--card);contain:layout paint;border:1px solid var(--line);border-radius:14px;padding:20px}
.panel:before{content:"";position:absolute;inset:-1px;border-radius:inherit;pointer-events:none;padding:1px;
  background:radial-gradient(420px circle at var(--mx,50%) var(--my,-200px),rgba(var(--acc-rgb),.45),transparent 60%);
  -webkit-mask:linear-gradient(#000 0 0) content-box,linear-gradient(#000 0 0);-webkit-mask-composite:xor;mask-composite:exclude}
.row{display:flex;flex-wrap:wrap;gap:10px;align-items:end}
label{display:flex;flex-direction:column;gap:6px;font-family:var(--mono);font-size:11px;letter-spacing:.08em;text-transform:uppercase;color:var(--mute)}
input,select,textarea,button{font:inherit;font-family:var(--font);font-size:14px;letter-spacing:0;text-transform:none;color:var(--ink);
  background:rgba(255,255,255,.025);border:1px solid var(--line2);border-radius:var(--r);padding:9px 13px;min-height:44px;
  transition:border-color .2s,background-color .2s var(--eo),box-shadow .25s var(--eo),transform .16s var(--eo),opacity .2s}
input::placeholder,textarea::placeholder{color:#5d5e6b}
input:hover,select:hover,textarea:hover{border-color:rgba(255,255,255,.26)}
input:focus,select:focus,textarea:focus{outline:none;border-color:rgba(var(--acc-rgb),.7);box-shadow:0 0 0 4px rgba(var(--acc-rgb),.12);background:rgba(255,255,255,.04)}
select{appearance:none;padding-right:34px;background-image:linear-gradient(45deg,transparent 50%,var(--mute) 50%),linear-gradient(135deg,var(--mute) 50%,transparent 50%);
  background-position:calc(100% - 17px) 52%,calc(100% - 12px) 52%;background-size:5px 5px;background-repeat:no-repeat}
select option{background:#111114;color:var(--ink)}
button:focus-visible,a:focus-visible,.check:focus-within{outline:2px solid rgba(var(--acc-rgb),.8);outline-offset:2px}
button{cursor:pointer;white-space:nowrap;touch-action:manipulation}
button:hover{background:rgba(255,255,255,.06);border-color:rgba(255,255,255,.3)}
button:active{transform:scale(.97)}
button.main{background:var(--ink);color:#0a0a0c;border-color:var(--ink);font-weight:600}
button.main:hover{background:#fff;box-shadow:0 0 0 4px rgba(var(--acc-rgb),.16),0 10px 40px -10px rgba(var(--acc-rgb),.55)}
button:disabled{opacity:.4;cursor:default;transform:none;box-shadow:none}
#stop-btn:not(:disabled){border-color:rgba(var(--acc-rgb),.6);color:var(--acc)}
.grow{flex:1 1 220px}
.check{flex-direction:row;align-items:center;gap:9px;min-height:40px;font:14px var(--font);letter-spacing:0;text-transform:none;color:var(--ink2);
  padding:0 14px;border:1px solid var(--line2);border-radius:999px;cursor:pointer;user-select:none;transition:border-color .2s,background-color .2s,color .2s}
.check input{min-height:0;padding:0;width:15px;height:15px;accent-color:var(--acc2);margin:0}
.check:hover{border-color:rgba(255,255,255,.3);color:var(--ink)}
.check:has(input:checked){border-color:rgba(var(--acc-rgb),.55);background:rgba(var(--acc-rgb),.08);color:var(--ink)}
.cats{display:flex;flex-wrap:wrap;gap:8px;margin-top:14px}
.bar{position:relative;height:3px;border-radius:3px;background:var(--line);overflow:hidden}
.bar i{display:block;height:100%;width:0;background:linear-gradient(90deg,var(--acc2),var(--acc));box-shadow:0 0 14px rgba(var(--acc-rgb),.7);transition:width .5s var(--eo)}
body.busy .bar:after{content:"";position:absolute;inset:0;background:linear-gradient(90deg,transparent,rgba(255,255,255,.35),transparent);width:30%;animation:sweep 1.6s linear infinite}
@keyframes sweep{from{transform:translateX(-100%)}to{transform:translateX(400%)}}
.muted{color:var(--mute);font-size:13.5px}
.err{color:var(--bad)}
#job-msg{font-family:var(--mono);font-size:12px;letter-spacing:.02em}
.wrap{overflow:auto;max-height:78vh;border:1px solid var(--line);border-radius:12px;background:rgba(3,3,4,.55)}
table{width:100%;border-collapse:separate;border-spacing:0;min-width:1060px}
th{position:sticky;top:0;z-index:2;background:#0a0a0d;font-family:var(--mono);font-size:10.5px;letter-spacing:.1em;text-transform:uppercase;color:var(--mute);
  text-align:left;font-weight:500;padding:12px;border-bottom:1px solid var(--line2);white-space:nowrap}
td{padding:12px;border-bottom:1px solid var(--line);vertical-align:top;font-size:14px;transition:background-color .2s}
tr.dim td{opacity:.5}
tr.pick{cursor:pointer}
tr.pick:hover td{background:rgba(255,255,255,.028)}
tr.pick:hover td:first-child{box-shadow:inset 2px 0 0 var(--acc)}
tr.pick td:nth-child(2)>div:first-child{text-decoration:none!important;font-weight:600!important;transition:color .2s}
tr.pick:hover td:nth-child(2)>div:first-child{color:var(--acc)}
.score{display:inline-block;min-width:40px;text-align:center;padding:4px 6px;border-radius:6px;border:1px solid var(--line2);font:600 12.5px var(--mono);font-variant-numeric:tabular-nums}
.score.hi{background:var(--acc);color:var(--acc-ink);border-color:var(--acc);box-shadow:0 0 18px -4px rgba(var(--acc-rgb),.8)}
.tag{display:inline-block;margin:0 4px 4px 0;padding:2px 9px;border-radius:999px;border:1px solid var(--line2);font-size:12.5px;color:var(--ink2)}
.tag.none{border-color:rgba(var(--acc-rgb),.5);color:var(--acc);background:rgba(var(--acc-rgb),.08)}
.tag.bad{border-color:rgba(255,207,112,.45);color:var(--warn)}
.tag.ok{border-color:rgba(111,211,154,.45);color:var(--good)}
a{color:var(--ink);text-decoration-color:rgba(255,255,255,.25);text-underline-offset:3px;transition:color .2s,text-decoration-color .2s}
a:hover{color:var(--acc);text-decoration-color:currentColor}
td input{width:100%;min-width:150px;min-height:36px;padding:6px 9px}
td select,td button,td a.mini{min-height:34px;padding:6px 10px;font-size:13px}
a.mini{display:inline-block;border:1px solid var(--line2);border-radius:var(--r);text-decoration:none;text-align:center;font-size:13px;color:var(--ink2);
  transition:border-color .2s,color .2s,background-color .2s}
a.mini:hover{border-color:rgba(var(--acc-rgb),.6);color:var(--ink);background:rgba(var(--acc-rgb),.07)}
.hdr-r{display:flex;align-items:center;gap:14px}
.ph{margin-left:6px;font:10.5px var(--mono);letter-spacing:.04em;padding:1px 6px;border-radius:999px;border:1px solid var(--line2);color:var(--mute)}
.ph-mobile{color:var(--good);border-color:rgba(111,211,154,.45)}.ph-bad{color:var(--bad);border-color:rgba(255,107,107,.45)}
td button.warn{border-color:rgba(255,107,107,.4);color:var(--bad)}
a.mini.dead{text-decoration:line-through;opacity:.5;border-style:dashed}
a.mini.live:after{content:" ✓";color:var(--good)}
.pl{display:inline-block;font:700 10px/1 var(--mono);letter-spacing:.09em;padding:4px 7px;border-radius:5px;vertical-align:middle;margin-left:6px;border:0;min-height:0;white-space:nowrap}
.pl-free{border:1px solid var(--line2);color:var(--mute);background:transparent}
.pl-pro{background:linear-gradient(90deg,#5865F2,#00B0F4);color:#fff}
.pl-ultra{background:linear-gradient(90deg,#FF7A7A,#EB459E,#FAA61A);color:#fff;box-shadow:0 0 14px -2px rgba(235,69,158,.6)}
.pl-owner{background:#fff;color:#000}
#plan-btn{cursor:pointer;margin:0 2px;padding:6px 8px}
#plans-dlg{width:min(860px,96vw)}
.plans{display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:12px}
.plan-c{border:1px solid var(--line2);border-radius:14px;padding:16px;display:flex;flex-direction:column;gap:10px;background:rgba(255,255,255,.02)}
.plan-c.cur{border-color:rgba(var(--acc-rgb),.7);box-shadow:0 0 0 3px rgba(var(--acc-rgb),.12)}
.plan-h{display:flex;align-items:center;justify-content:space-between}.plan-h .pl{margin:0;font-size:12px;padding:6px 10px}
.plan-price{font:600 18px var(--disp)}input.plan-price{font:600 15px var(--font);min-height:38px}
.plan-f{display:flex;flex-direction:column;gap:6px}
.plan-row{display:flex;justify-content:space-between;align-items:center;gap:10px;font-size:13.5px;color:var(--ink2);border-top:1px solid var(--line);padding-top:6px}
.plan-row input[type=number]{width:90px;min-height:34px;padding:4px 8px}
.plan-row input[type=checkbox]{width:18px;height:18px;min-height:0;accent-color:var(--acc2)}
.u-grant{grid-column:1/-1;order:9;display:flex;flex-wrap:wrap;align-items:center;gap:8px}
.u-grant select{min-height:38px;font-size:13px;padding-top:4px;padding-bottom:4px}
.u-plan{display:inline-flex;align-items:center;gap:4px;margin-right:auto}.u-plan .pl{margin:0}
.card-name .pl{font-size:10px}
.mem-t b .pl{font-size:9px;padding:3px 5px}
@media (max-width:760px){.plans{grid-template-columns:1fr}}
/* участники и профиль */
.dock{position:fixed;left:16px;bottom:16px;z-index:40;width:270px;display:flex;flex-direction:column;gap:8px}
.dock-list,.dock-me{background:rgba(17,18,20,.97);border:1px solid var(--line2);border-radius:12px;box-shadow:0 18px 50px -12px rgba(0,0,0,.8)}
.dock-h{display:flex;align-items:baseline;gap:8px;padding:12px 14px 6px}.dock-h b{font:600 15px var(--disp)}
.dock-ul{display:flex;flex-direction:column;max-height:min(52vh,460px);overflow:auto;padding:4px 6px 8px}
.mem{display:flex;align-items:center;gap:10px;border:0;background:none;padding:7px 8px;border-radius:8px;min-height:48px;text-align:left;width:100%}
.mem:hover{background:rgba(255,255,255,.05)}.mem.off{opacity:.55}.mem.blk b{text-decoration:line-through}
.mem-t{display:flex;flex-direction:column;min-width:0}.mem-t b{font-size:14px;font-weight:600}
.mem-t span{font-size:12px;color:var(--mute);white-space:nowrap;overflow:hidden;text-overflow:ellipsis;max-width:180px}
.dock-me{display:flex;align-items:center;gap:4px;padding:6px}
.dock-tg{flex:1;display:flex;align-items:center;gap:10px;border:0;background:none;padding:4px 6px;min-height:46px;text-align:left;border-radius:8px;min-width:0}
.dock-tg:hover{background:rgba(255,255,255,.05)}
.dock-who{display:flex;flex-direction:column;min-width:0;flex:1}.dock-who b{font-size:14px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
#me-stat{font-size:12px;color:var(--mute);white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.dock .chev{width:8px;height:8px;border-right:2px solid var(--mute);border-bottom:2px solid var(--mute);transform:rotate(-135deg);margin:0 6px;transition:transform .3s var(--e2)}
.dock.open .chev{transform:rotate(45deg)}
.gear{min-height:40px;width:40px;padding:0;display:grid;place-items:center;border:0;background:none;color:var(--ink2)}
.gear:hover{background:rgba(255,255,255,.06);color:var(--ink)}
.av{position:relative;flex:none;display:inline-grid;place-items:center;border-radius:50%;color:#fff;font-weight:700;font-family:var(--disp)}
.av img{width:100%;height:100%;border-radius:50%;object-fit:cover}
.av>span{line-height:1}
.dot{position:absolute;right:-2px;bottom:-2px;width:34%;height:34%;min-width:10px;min-height:10px;border-radius:50%;border:3px solid #111214;box-sizing:content-box;background:#80848e}
.card-st .dot,.seg .dot{position:static;display:inline-block;width:10px;height:10px;border:0;min-width:0;min-height:0}
.s-online{background:#23a55a}.s-idle{background:#f0b232}.s-dnd{background:#f23f43}.s-offline,.s-invisible{background:#80848e}
.pcard{position:fixed;left:298px;bottom:16px;z-index:45;width:320px}
.card-p{background:#111214;border:1px solid var(--line2);border-radius:14px;overflow:hidden;box-shadow:0 24px 70px -14px rgba(0,0,0,.9)}
.card-ban{height:92px}
.card-head{padding:0 16px;margin-top:-40px}.card-head .av{border:6px solid #111214}
.card-head .dot{border-color:#111214}
.card-b{padding:8px 16px 16px;display:flex;flex-direction:column;gap:6px}
.card-name{font:700 20px var(--disp);letter-spacing:-.01em}
.card-st{display:flex;align-items:center;gap:8px;font-size:14px;color:var(--ink2)}
.card-sec{border-top:1px solid var(--line);padding-top:10px;margin-top:4px;display:flex;flex-direction:column;gap:4px;font-size:14px}
.card-bio{white-space:pre-wrap;overflow-wrap:anywhere;color:var(--ink2)}
.card-act{padding:0 16px 16px}.card-act button{width:100%}
.card-act button.warn{border-color:rgba(255,107,107,.45);color:var(--bad)}
#prof-dlg{width:min(760px,96vw)}
.prof-grid{display:grid;grid-template-columns:1.2fr 1fr;gap:20px;align-items:start}
.prof-form{display:flex;flex-direction:column;gap:14px}
.prof-form textarea{resize:vertical;min-height:70px}
.lbl{display:block;margin-bottom:6px}
.file-btn{flex-direction:row;align-items:center;justify-content:center;min-height:44px;padding:0 14px;border:1px solid var(--line2);border-radius:var(--r);cursor:pointer;font:14px var(--font);letter-spacing:0;text-transform:none;color:var(--ink)}
.file-btn:hover{border-color:rgba(255,255,255,.3);background:rgba(255,255,255,.04)}
.swatches{display:flex;flex-wrap:wrap;gap:8px}
.sw{width:34px;height:34px;min-height:0;padding:0;border-radius:50%;border:2px solid transparent;cursor:pointer}
.sw.on{border-color:#fff;box-shadow:0 0 0 2px rgba(255,255,255,.25)}
.sw-pick{display:grid;place-items:center;border:2px dashed var(--line2);background:conic-gradient(red,yellow,lime,cyan,blue,magenta,red);overflow:hidden;position:relative}
.sw-pick input{position:absolute;inset:0;opacity:0;cursor:pointer;width:100%;height:100%;min-height:0;padding:0;border:0}
.seg{display:grid;grid-template-columns:1fr 1fr;gap:6px}
.seg button{display:flex;align-items:center;gap:8px;justify-content:flex-start;min-height:40px;font-size:13px}
.seg button[aria-checked=true]{border-color:rgba(var(--acc-rgb),.7);background:rgba(var(--acc-rgb),.1)}
.prof-prev .card-p{box-shadow:none}
@media (max-width:760px){
  main{padding-bottom:96px}
  .dock{width:auto}
  .dock:not(.open) .dock-who,.dock:not(.open) .chev,.dock:not(.open) .gear{display:none}
  .dock:not(.open) .dock-me{border-radius:50%;padding:5px}
  .dock:not(.open) .dock-tg{padding:2px;min-height:0}
  .dock.open{right:16px}
  .pcard{left:16px;right:16px;width:auto;bottom:86px}
  .prof-grid{grid-template-columns:1fr}
  .prof-prev{order:-1}
}

.users{padding:0}
.users summary{list-style:none;display:flex;align-items:center;gap:12px;padding:16px 20px;cursor:pointer;user-select:none;min-height:56px}
.users summary::-webkit-details-marker{display:none}
.users summary b{font:600 18px var(--disp)}
.users summary .muted{margin-left:4px}
.users .chev{margin-left:auto;width:10px;height:10px;border-right:2px solid var(--mute);border-bottom:2px solid var(--mute);transform:rotate(45deg);transition:transform .3s var(--e2)}
.users[open] .chev{transform:rotate(-135deg)}
.ulist{display:flex;flex-direction:column;border-top:1px solid var(--line)}
.urow{display:grid;grid-template-columns:minmax(120px,1fr) 2fr auto;gap:8px 16px;align-items:center;padding:12px 20px;border-bottom:1px solid var(--line)}
.urow:last-child{border-bottom:0}
.urow.off .u-who b{color:var(--mute);text-decoration:line-through}
.u-who{display:flex;align-items:center;gap:8px;flex-wrap:wrap}.u-who .tag{margin:0}
.urow button{min-height:38px;font-size:13px}
.urow button.warn{border-color:rgba(255,107,107,.45);color:var(--bad)}
@media (max-width:760px){.urow{grid-template-columns:1fr auto}.u-meta{grid-column:1/-1;grid-row:2}.users summary{padding:14px}.urow{padding:12px 14px}}
.look{display:flex;align-items:center;gap:6px}
[hidden]{display:none!important}
.look select{min-height:36px;padding:6px 30px 6px 11px;font-size:13px}
#snd-wrap{position:relative}
#snd{min-height:36px;width:40px;padding:0;display:grid;place-items:center}
.mix{position:absolute;right:0;top:calc(100% + 8px);width:230px;padding:14px;border-radius:12px;background:rgba(12,12,16,.96);
  border:1px solid var(--line2);box-shadow:0 20px 60px -10px rgba(0,0,0,.8);display:flex;flex-direction:column;gap:12px;z-index:10}
.mix-h{display:flex;justify-content:space-between}
.mix #mute{min-height:38px;font-size:13px}
#vol{-webkit-appearance:none;appearance:none;width:100%;height:28px;padding:0;border:0;background:none;min-height:0;cursor:pointer}
#vol::-webkit-slider-runnable-track{height:4px;border-radius:4px;background:linear-gradient(90deg,var(--acc) var(--v,30%),var(--line2) var(--v,30%))}
#vol::-moz-range-track{height:4px;border-radius:4px;background:var(--line2)}
#vol::-moz-range-progress{height:4px;border-radius:4px;background:var(--acc)}
#vol::-webkit-slider-thumb{-webkit-appearance:none;width:22px;height:22px;margin-top:-9px;border-radius:50%;background:var(--ink);border:0;box-shadow:0 0 0 4px rgba(var(--acc-rgb),.25)}
#vol::-moz-range-thumb{width:22px;height:22px;border-radius:50%;background:var(--ink);border:0}
#snd .x{display:none}#snd.off .x{display:inline}#snd.off .w{display:none}#snd.off{color:var(--mute)}
.vh{position:absolute;width:1px;height:1px;overflow:hidden;clip:rect(0 0 0 0);white-space:nowrap}
html[data-theme=storm]{--acc:#A8CCFF;--acc2:#5B95FF;--acc-rgb:150,195,255;--acc-ink:#06101f}
html[data-theme=sakura]{--acc:#FFB0CA;--acc2:#FF6FA0;--acc-rgb:255,160,195;--acc-ink:#24060f}
html[data-theme=matrix]{--acc:#5CFF8A;--acc2:#00C853;--acc-rgb:80,255,140;--acc-ink:#021a09}
html[data-theme=mono]{--acc:#FFFFFF;--acc2:#8a8a8a;--acc-rgb:255,255,255;--acc-ink:#000;--mute:#8d8d8d;--line:rgba(255,255,255,.1);--line2:rgba(255,255,255,.2)}
#gl{position:fixed;inset:0;width:100%;height:100%;display:block;z-index:0}
html:not([data-theme=mono]) #gl{display:none}
html[data-theme=mono] #bg{visibility:hidden}
html[data-theme=mono] body{background:#000}
html[data-theme=mono] .veil{background:radial-gradient(130% 95% at 72% 42%,rgba(0,0,0,0) 0,rgba(0,0,0,.6) 72%),linear-gradient(90deg,rgba(0,0,0,.72) 0,rgba(0,0,0,.2) 55%,rgba(0,0,0,0) 100%)}
html[data-theme=mono] .hero h1 .acc{color:transparent;-webkit-text-stroke:1.6px #fff}
html[data-theme=mono] .panel,html[data-theme=mono] .tile{background:rgba(0,0,0,.86)}
html[data-theme=mono] .score.hi{background:#fff;color:#000;border-color:#fff;box-shadow:none}
html[data-theme=mono] .tag.none{border-color:rgba(255,255,255,.75);color:#fff;background:transparent}
html[data-theme=mono] .bar i{background:#fff;box-shadow:0 0 14px rgba(255,255,255,.55)}
html[data-theme=mono] button.main{background:#fff;color:#000;border-color:#fff}
html[data-theme=mono] button.main:hover{background:#000;color:#fff;box-shadow:0 0 0 1px #fff}
html[data-theme=mono] ::selection{background:#fff;color:#000}
html[data-theme=mono] .brand svg{color:#fff}
#cur{position:fixed;left:0;top:0;width:30px;height:30px;margin:-15px 0 0 -15px;border-radius:50%;background:#fff;mix-blend-mode:difference;
  pointer-events:none;z-index:9999;transition:width .35s var(--e2),height .35s var(--e2),margin .35s var(--e2)}
#cur.big{width:64px;height:64px;margin:-32px 0 0 -32px}
html[data-theme] .veil{background:linear-gradient(90deg,rgba(3,3,3,.72) 0,rgba(3,3,3,.5) 38%,rgba(3,3,3,.12) 75%,rgba(3,3,3,0) 100%)}
@media (max-width:760px){html[data-theme] .veil{background:rgba(3,3,3,.35)}}
#me{display:flex;align-items:center;gap:10px}#me button{min-height:36px;padding:6px 12px;font-size:13px}
.tabs2 button{min-width:140px}
/* телефон: таблица превращается в карточки, всё листается одной прокруткой страницы */
@media (max-width:760px){
  header{padding-top:12px;padding-bottom:12px}
  .hero{min-height:auto;padding:26px 0 4px;gap:12px}
  .hero h1{font-size:clamp(34px,10.5vw,50px)}
  .panel{padding:14px;border-radius:12px}
  .sec-h .hint{display:none}
  input,select,textarea{font-size:16px}
  #scan-form{display:grid;grid-template-columns:1fr 1fr;gap:8px}
  #scan-form>.grow,#scan-form>#scan-btn{grid-column:1/-1}
  #scan-form button{white-space:normal;min-height:48px;line-height:1.2}
  .cats .check{min-height:42px;padding:0 12px;font-size:14px}
  #filters{display:grid;grid-template-columns:1fr 1fr;gap:8px}
  #filters>label{min-width:0}#filters select,#filters input{width:100%}
  #filters>.grow{grid-column:1/-1}
  #filters>.check{justify-content:center}
  .tabs2{display:grid;grid-template-columns:1fr 1fr}.tabs2 button{min-width:0;min-height:48px}
  .wrap{max-height:none;overflow:visible;border:0;background:none;border-radius:0}
  table,tbody{display:block;min-width:0}
  thead{display:none}
  tr{content-visibility:auto;contain-intrinsic-size:auto 430px;
    display:grid;grid-template-columns:auto minmax(0,1fr);gap:10px 12px;padding:14px;margin-bottom:10px;
    border:1px solid var(--line2);border-radius:12px;background:rgba(10,10,13,.9)}
  td{display:block;padding:0;border:0;min-width:0;overflow-wrap:anywhere}
  td:nth-child(n+3){grid-column:1/-1}
  td[data-l]:before{content:attr(data-l);display:block;font:10.5px var(--mono);letter-spacing:.1em;text-transform:uppercase;color:var(--mute);margin-bottom:5px}
  td select,td input{width:100%;min-width:0;min-height:44px;font-size:16px}
  td a.mini,td button{min-height:42px;padding:9px 12px;font-size:14px}
  td:last-child>div{display:grid!important;grid-template-columns:1fr 1fr;min-width:0!important}
  tr.pick:hover td{background:none}tr.pick:hover td:first-child{box-shadow:none}
  dialog{width:100%;max-width:100%;max-height:92svh;margin:auto 0 0;border-radius:16px 16px 0 0;padding:18px 16px}
  #me-login{display:none}
}
dialog{background:var(--card2);color:var(--ink);border:1px solid var(--line2);border-radius:16px;padding:24px;width:min(680px,92vw);
  box-shadow:0 40px 120px -20px rgba(0,0,0,.9),0 0 0 1px rgba(var(--acc-rgb),.06)}
dialog[open]{animation:dlg .45s var(--e2)}
@keyframes dlg{from{opacity:0;transform:translateY(16px) scale(.98)}to{opacity:1;transform:none}}
dialog::backdrop{background:rgba(0,0,0,.62);backdrop-filter:blur(6px)}
dialog h2{font-family:var(--disp);letter-spacing:-.02em}
textarea{width:100%;min-height:240px;resize:vertical;line-height:1.55}
#draft-tabs button.main{background:var(--acc);border-color:var(--acc);color:var(--acc-ink)}
#toast{position:fixed;right:16px;bottom:16px;z-index:60;max-width:min(560px,90vw);padding:13px 16px 13px 18px;background:rgba(14,14,18,.97);
  color:var(--ink);border:1px solid var(--line2);border-radius:10px;font-size:14px;opacity:0;transform:translateY(12px);pointer-events:none;
  transition:opacity .3s var(--eo),transform .45s var(--e2);overflow-wrap:anywhere;box-shadow:inset 3px 0 0 var(--acc),0 20px 60px -20px #000}
#toast.on{opacity:1;transform:none}
.more{display:flex;justify-content:center;padding-top:14px}

/* подвал и вордмарк */
footer{position:relative;z-index:1;padding:30px var(--gut) 0;color:var(--mute);font-size:13px;display:flex;flex-direction:column;gap:6px;overflow:hidden}
footer .row2{display:flex;justify-content:space-between;gap:16px;flex-wrap:wrap}
.wm{display:flex;justify-content:space-between;font:700 10px/0.78 var(--disp);letter-spacing:-.05em;color:transparent;-webkit-text-stroke:1px rgba(255,255,255,.22);
  margin:28px 0 -0.06em;user-select:none;white-space:nowrap}
.wm span{display:inline-block;transform:translateY(var(--y,0px));transition:transform .5s var(--e2),color .5s,-webkit-text-stroke-color .5s}
.wm span.hot{color:rgba(var(--acc-rgb),.12);-webkit-text-stroke-color:rgba(var(--acc-rgb),.55)}
.mag{will-change:transform}

@media (prefers-reduced-motion:reduce){
  *,*:before,*:after{transition-duration:.01ms!important;animation:none!important}
  [data-r]{opacity:1;transform:none}.wd>span{transform:none}
}
</style>
</head>
<body>
<canvas id="bg" aria-hidden="true"></canvas>
<div class="veil" aria-hidden="true"></div>
<div class="veil2" aria-hidden="true"></div>
<div id="pre" aria-hidden="true"><span class="mono">Zorko · загрузка базы</span><span class="n">000</span><i class="l"></i></div>
<main>
<header>
  <div class="brand">
    <svg width="22" height="22" viewBox="0 0 32 32" aria-hidden="true" fill="currentColor"><circle cx="9" cy="5" r="2.7"/><circle cx="16.5" cy="5" r="2.7"/><circle cx="24" cy="5" r="2.7"/><circle cx="24" cy="10.5" r="2.7"/><circle cx="16.5" cy="16" r="2.7"/><circle cx="9" cy="21.5" r="2.7"/><circle cx="9" cy="27" r="2.7"/><circle cx="16.5" cy="27" r="2.7"/><circle cx="24" cy="27" r="2.7"/></svg>
    Zorko
  </div>
  <div class="hdr-r"><div id="stats">Заведений в базе: 0</div>
    <div class="look"><label class="vh" for="theme">Оформление</label>
      <select id="theme"><option value="grid">Сетка</option><option value="storm">Гроза</option><option value="sakura">Сакура</option><option value="matrix">Матрица</option><option value="mono">Монохром</option></select>
      <div id="snd-wrap" hidden><button type="button" id="snd" aria-expanded="false" aria-controls="mix" title="Громкость дождя"><svg width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M11 5 6 9H3v6h3l5 4V5z"/><path class="w" d="M15.5 8.5a5 5 0 0 1 0 7M18.5 5.5a9 9 0 0 1 0 13"/><path class="x" d="m16 9 6 6m0-6-6 6"/></svg></button>
        <div id="mix" class="mix" hidden role="group" aria-label="Звук дождя">
          <div class="mix-h"><span class="mono">Дождь</span><span class="mono" id="vol-n">30%</span></div>
          <input type="range" id="vol" min="0" max="100" step="1" value="30" aria-label="Громкость дождя">
          <button type="button" id="mute">Выключить</button>
        </div></div></div>
    <div id="me" hidden><span class="mono" id="me-login"></span><button type="button" id="logout-btn">Выйти</button></div></div>
</header>

<section class="hero" aria-label="Zorko">
  <div class="mono" data-r>Поиск заведений без сайта · OpenStreetMap</div>
  <h1>Заведения, которым <span class="acc">нужен сайт</span></h1>
  <p class="lead" data-r>Zorko проходит город по карте, сам ищет и проверяет сайты, а для каждого заведения собирает первое сообщение — под его вид, город и то, что нашлось.</p>
  <div class="tiles" data-r aria-label="База">
    <div class="tile"><span class="mono">В базе</span><b id="t-total">0</b></div>
    <div class="tile hot"><span class="mono">Без сайта</span><b id="t-none">0</b></div>
    <div class="tile"><span class="mono">Только соцсеть</span><b id="t-social">0</b></div>
    <div class="tile"><span class="mono">Сайт нашёлся</span><b id="t-found">0</b></div>
    <div class="tile"><span class="mono">Сайт в карте</span><b id="t-site">0</b></div>
  </div>
</section>

<section aria-label="Поиск заведений" data-r>
<div class="sec-h"><span class="mono">01 / 03</span><h2>Поиск</h2><span class="mono hint">категории, город — и Zorko пройдёт его квадратами</span></div>
<div class="panel">
  <form class="row" id="scan-form">
    <label class="grow">Город, можно несколько через запятую<input id="city" placeholder="Львов, Дрогобыч" required></label>
    <button class="main mag" id="scan-btn" type="submit">Найти заведения</button>
    <button class="mag" id="check-btn" type="button" title="Для тех, у кого сайт не указан в карте, Zorko попробует найти сайт сам, а найденные сайты проверит">Искать и проверять сайты</button>
    <button id="stop-btn" type="button" disabled>Остановить</button>
    <button id="google-btn" type="button" hidden title="Спросить у Google, работают ли заведения из списка ниже (сначала самые перспективные). Закрывшиеся спрячутся сами">Проверить в Google</button>
    <button id="gkey-btn" type="button" hidden title="Ключ Google Places и дневной лимит проверок">Google-ключ</button>
    <button id="refresh-btn" type="button" hidden title="Перепроверить все города базы: закрывшиеся спрячутся, контакты обновятся">Обновить базу</button>
    <button id="ping-btn" type="button" title="Покажет, отвечают ли серверы карт вашему компьютеру">Проверить связь</button>
  </form>
  <div class="cats" id="cats" role="group" aria-label="Категории заведений"></div>
  <div class="row" style="margin-top:12px">
    <label class="check"><input id="deep" type="checkbox"> Проверить всё заново, даже проверенное</label>
    <label class="check" title="Zorko подберёт имя аккаунта по названию и проверит, есть ли такой профиль. Ссылку из описания профиля Instagram отдаёт только в браузере, поэтому её смотрите сами по ссылке в строке."><input id="insta" type="checkbox"> Искать аккаунты в Instagram (медленно, до 300 заведений за раз)</label>
  </div>
  <div style="margin-top:14px;display:flex;flex-direction:column;gap:6px">
    <div class="bar" role="progressbar" aria-label="Ход задачи" aria-valuemin="0" aria-valuemax="100" id="bar"><i></i></div>
    <div class="muted" id="job-msg">Выберите категории, введите город и нажмите «Найти заведения».</div>
  </div>
</div>
</section>

<section aria-label="Ваши данные для черновиков" data-r>
<div class="sec-h"><span class="mono">02 / 03</span><h2>Подпись</h2><span class="mono hint">попадёт в каждый черновик</span></div>
<div class="panel">
  <div class="row">
    <label class="grow">Ваше имя, для черновика сообщения<input id="my-name" placeholder="Например: Андрей"></label>
    <label class="grow" style="flex-grow:3">Что вы предлагаете<input id="offer" placeholder="делаю сайты для местного бизнеса"></label>
    <label>Язык сообщений<select id="lang"><option value="ua">Українська</option><option value="ru">Русский</option></select></label>
  </div>
  <div class="muted" id="invite-line" style="margin-top:10px" hidden></div>
  <div class="muted" style="margin-top:10px">Текст собирается под каждое заведение отдельно: по его виду, городу и тому, что нашлось у его сайта.</div>
</div>
</section>

<section aria-label="Пользователи" id="users-sec" hidden>
<details class="panel users" id="users-box">
  <summary><span class="mono">Пользователи</span><b id="users-n">0</b><span class="muted" id="users-sum"></span><i class="chev" aria-hidden="true"></i></summary>
  <div id="users-list" class="ulist"></div>
</details>
</section>

<section aria-label="Заведения" data-r>
<div class="sec-h"><span class="mono">03 / 03</span><h2>Заведения</h2><span class="mono hint">нажмите на строку — соберётся текст</span></div>
<div class="panel">
  <div class="row tabs2" style="margin-bottom:12px" role="group" aria-label="Вкладки">
    <button type="button" id="tab-new" class="main">Новые</button>
    <button type="button" id="tab-base">База</button>
  </div>
  <div class="row" id="filters" style="margin-bottom:12px">
    <label>Сайт<select id="f-site">
      <option value="lead">Кому нужен сайт</option>
      <option value="none">Сайта нет совсем</option>
      <option value="social">Только соцсеть</option>
      <option value="bad">Сайт с проблемами</option>
      <option value="found">Сайт нашёлся сам</option>
      <option value="site">Сайт есть в карте</option>
      <option value="all">Все</option>
    </select></label>
    <label>Город<select id="f-city"><option value="">Все города</option></select></label>
    <label>Статус<select id="f-status"><option value="">Любой</option></select></label>
    <label>Сортировка<select id="f-sort">
      <option value="score">По приоритету</option>
      <option value="name">По названию</option>
      <option value="city">По городу</option>
      <option value="new">Сначала новые</option>
    </select></label>
    <label class="grow">Поиск по названию и адресу<input id="f-text" type="search"></label>
    <label title="Многие заведения в старой карте уже закрылись. «Подтверждённые» — те, что есть и в свежей базе Overture">Актуальность<select id="f-fresh"><option value="g">Работают по Google</option><option value="2">Самые надёжные</option><option value="1">Подтверждённые</option><option value="">Все, вкл. старые</option></select></label>
    <label>Ниша<select id="f-cat"><option value="">Как в поиске</option><option value="all">Все ниши</option></select></label>
    <label>Контакты<select id="f-contact"><option value="msg">Есть Telegram / Viber / WhatsApp</option><option value="">Любые</option><option value="any">Есть хоть какой-то</option><option value="phone">Есть телефон</option><option value="insta">Есть Instagram</option></select></label>
    <label class="check"><input id="f-chain" type="checkbox" checked> Скрыть сети</label>
    <label class="check"><input id="f-hidden" type="checkbox"> Показать скрытые</label>
  </div>
  <div class="row" style="margin-bottom:12px">
    <button type="button" id="csv-btn">Сохранить в CSV</button>
    <button type="button" id="clear-btn">Очистить базу</button>
    <span class="muted" id="count" style="align-self:center"></span>
    <button type="button" id="wider-btn" hidden title="Заведения из свежей базы Overture, которые Google ещё не проверил. Проверка идёт каждую ночь, лучшие из них станут «надёжными»">Ещё</button>
  </div>
  <div class="wrap">
    <table>
      <thead><tr><th>Приоритет</th><th>Заведение</th><th>Контакты</th><th>Сайт</th><th>Статус</th><th>Заметка</th><th>Действия</th></tr></thead>
      <tbody id="rows"></tbody>
    </table>
  </div>
  <div class="more"><button type="button" id="more-btn" hidden>Показать ещё</button></div>
</div>
</section>

</main>
<footer>
  <div class="row2"><span>Данные: © участники OpenStreetMap, Overture Maps Foundation. Zorko ничего никому не отправляет: писать заведениям решаете и пишете вы сами.</span><span class="mono">Zorko · база хранится у вас</span></div>
  <div class="wm" aria-hidden="true">ZORKO</div>
</footer>

<dialog id="draft-dlg" aria-labelledby="draft-title">
  <h2 id="draft-title" style="margin:0 0 4px;font-size:20px">Черновик сообщения</h2>
  <div class="muted" id="draft-contact"></div>
  <div id="draft-analysis" style="margin-top:6px;font-size:14px"></div>
  <div class="row" id="draft-links" style="margin:10px 0 12px;gap:8px"></div>
  <div class="row" id="draft-tabs" role="group" aria-label="Вид сообщения" style="margin-bottom:12px"></div>
  <textarea id="draft-text" aria-label="Текст черновика"></textarea>
  <div class="row" style="margin-top:12px;justify-content:flex-end">
    <span class="muted" id="copy-msg" style="margin-right:auto"></span>
    <button type="button" id="sent-btn" title="Перенести заведение в «Базу» со статусом «Написал»">Отправил ✓</button>
    <button type="button" id="copy-btn" class="main">Скопировать</button>
    <button type="button" id="close-btn">Закрыть</button>
  </div>
</dialog>

<dialog id="site-dlg" aria-labelledby="site-title">
  <h2 id="site-title" style="margin:0 0 12px;font-size:20px">У них есть сайт</h2>
  <p class="muted" id="site-hint" style="margin:0 0 12px">Нашли сайт в описании профиля или в поиске? Впишите его: заведение уйдёт из списка, а адрес останется в базе и в выгрузке.</p>
  <label>Адрес сайта<input id="site-input" type="text" placeholder="example.com" style="width:100%"></label>
  <p class="err" id="site-msg" style="margin:10px 0 0" hidden></p>
  <div class="row" style="margin-top:12px;justify-content:flex-end">
    <button type="button" id="site-save" class="main">Сохранить</button>
    <button type="button" id="site-cancel">Отмена</button>
  </div>
</dialog>

<dialog id="gkey-dlg" aria-labelledby="gkey-title">
  <h2 id="gkey-title" style="margin:0 0 12px;font-size:20px">Проверка в Google</h2>
  <p class="muted" id="gkey-state" style="margin:0 0 12px"></p>
  <label>Ключ Google Places API<input id="gkey-input" type="password" autocomplete="off" placeholder="AIza…" style="width:100%"></label>
  <label style="margin-top:10px;display:block">Проверок в день (160 ≈ 4800 в месяц — в пределах бесплатных 5000)<input id="gkey-limit" type="number" min="0" max="1000" style="width:100%"></label>
  <label style="margin-top:10px;display:block">Из них каждую ночь сам проверять по всем нишам (остальное — на кнопку и «Написать»)<input id="gkey-auto" type="number" min="0" max="1000" style="width:100%"></label>
  <label style="margin-top:10px;display:block">Контакты из Google в день: Instagram, сайт, телефон (до 32 — в пределах бесплатных 1000 в месяц)<input id="gkey-det" type="number" min="0" max="32" style="width:100%"></label>
  <p class="muted" id="gkey-last" style="margin:10px 0 0"></p>
  <p class="err" id="gkey-msg" style="margin:10px 0 0" hidden></p>
  <div class="row" style="margin-top:12px;justify-content:flex-end">
    <button type="button" id="gkey-del">Удалить ключ</button>
    <button type="button" id="gkey-save" class="main">Сохранить</button>
    <button type="button" id="gkey-cancel">Закрыть</button>
  </div>
</dialog>

<dialog id="clear-dlg" aria-labelledby="clear-title">
  <h2 id="clear-title" style="margin:0 0 12px;font-size:20px">Очистить базу?</h2>
  <p class="muted">Будут удалены все найденные заведения вместе со статусами, заметками и найденными сайтами. Вернуть их нельзя.</p>
  <div class="row" style="margin-top:12px;justify-content:flex-end">
    <button type="button" id="clear-yes" class="main">Удалить всё</button>
    <button type="button" id="clear-no">Отмена</button>
  </div>
</dialog>
<div id="toast" role="status" aria-live="polite"></div>

<aside id="dock" class="dock" hidden aria-label="Участники">
  <div class="dock-list" id="dock-list-wrap" hidden>
    <div class="dock-h"><span class="mono">Участники</span><b id="dock-n">0</b><span class="muted" id="dock-on"></span></div>
    <div id="dock-list" class="dock-ul" role="list"></div>
  </div>
  <div class="dock-me">
    <button type="button" id="dock-toggle" class="dock-tg" aria-expanded="false" aria-controls="dock-list-wrap" title="Участники">
      <span id="me-av"></span>
      <span class="dock-who"><b id="me-name"></b><span id="me-stat"></span></span>
      <i class="chev" aria-hidden="true"></i>
    </button>
    <button type="button" id="plan-btn" class="pl pl-free" title="Подписка">FREE</button>
    <button type="button" id="prof-btn" class="gear" title="Мой профиль" aria-label="Мой профиль"><svg width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><circle cx="12" cy="12" r="3"/><path d="M19.4 15a1.7 1.7 0 0 0 .3 1.8l.1.1a2 2 0 1 1-2.8 2.8l-.1-.1a1.7 1.7 0 0 0-1.8-.3 1.7 1.7 0 0 0-1 1.5V21a2 2 0 1 1-4 0v-.1a1.7 1.7 0 0 0-1.1-1.5 1.7 1.7 0 0 0-1.8.3l-.1.1a2 2 0 1 1-2.8-2.8l.1-.1a1.7 1.7 0 0 0 .3-1.8 1.7 1.7 0 0 0-1.5-1H3a2 2 0 1 1 0-4h.1a1.7 1.7 0 0 0 1.5-1.1 1.7 1.7 0 0 0-.3-1.8l-.1-.1a2 2 0 1 1 2.8-2.8l.1.1a1.7 1.7 0 0 0 1.8.3H9a1.7 1.7 0 0 0 1-1.5V3a2 2 0 1 1 4 0v.1a1.7 1.7 0 0 0 1 1.5 1.7 1.7 0 0 0 1.8-.3l.1-.1a2 2 0 1 1 2.8 2.8l-.1.1a1.7 1.7 0 0 0-.3 1.8V9a1.7 1.7 0 0 0 1.5 1H21a2 2 0 1 1 0 4h-.1a1.7 1.7 0 0 0-1.5 1z"/></svg></button>
  </div>
</aside>
<div id="pcard" class="pcard" hidden role="dialog" aria-label="Профиль"></div>

<dialog id="plans-dlg" aria-labelledby="plans-h">
  <div class="row" style="justify-content:space-between;align-items:center;margin-bottom:6px">
    <h3 id="plans-h" style="margin:0">Подписки</h3>
    <button type="button" id="plans-close">Закрыть</button>
  </div>
  <div class="muted" id="plans-mine" style="margin-bottom:16px"></div>
  <div class="plans" id="plans-grid"></div>
  <div class="row" style="justify-content:space-between;align-items:center;margin-top:14px">
    <span class="muted" id="plans-note">Подписку выдаёт владелец Zorko — напишите ему.</span>
    <button type="button" id="plans-save" class="main" hidden>Сохранить тарифы</button>
  </div>
</dialog>

<dialog id="prof-dlg" aria-labelledby="prof-h">
  <h3 id="prof-h" style="margin:0 0 4px">Мой профиль</h3>
  <div class="muted" style="margin-bottom:16px">Так тебя видят другие участники Zorko.</div>
  <div class="prof-grid">
    <div class="prof-form">
      <div class="row" style="align-items:center">
        <span id="pe-av"></span>
        <label class="file-btn"><input type="file" id="pe-file" accept="image/png,image/jpeg,image/webp,image/gif" hidden>Загрузить аватар</label>
        <button type="button" id="pe-noav">Убрать</button>
      </div>
      <label>Отображаемое имя<input id="pe-name" maxlength="32" autocomplete="nickname"></label>
      <div><span class="lbl mono">Цвет баннера</span><div class="swatches" id="pe-colors"></div></div>
      <div><span class="lbl mono">Статус</span><div class="seg" id="pe-status" role="radiogroup"></div></div>
      <label>Свой статус<input id="pe-st" maxlength="80" placeholder="Например: ищу кофейни во Львове 🔍"></label>
      <label>О себе<textarea id="pe-bio" maxlength="300" rows="3" placeholder="Пара слов о себе"></textarea></label>
      <div class="muted" id="pe-msg" role="alert"></div>
    </div>
    <div class="prof-prev"><span class="lbl mono">Превью</span><div id="pe-preview"></div></div>
  </div>
  <div class="row" style="justify-content:flex-end;margin-top:16px">
    <button type="button" id="pe-cancel">Отмена</button>
    <button type="button" id="pe-save" class="main">Сохранить</button>
  </div>
</dialog>

<script>
const $ = (s) => document.querySelector(s);
const PAGE_SIZE = 200;
function el(tag, props, ...kids) {
  const n = document.createElement(tag);
  for (const k in (props || {})) {
    if (k === 'class') n.className = props[k];
    else if (k === 'text') n.textContent = props[k];
    else if (k.startsWith('on')) n.addEventListener(k.slice(2), props[k]);
    else if (props[k] !== null && props[k] !== undefined) n.setAttribute(k, props[k]);
  }
  for (const c of kids) if (c != null) n.append(c);
  return n;
}
async function api(path, body) {
  const opt = body ? { method: 'POST', headers: { 'Content-Type': 'application/json', 'X-Zorko': '1' }, body: JSON.stringify(body) } : {};
  const r = await fetch(path, opt);
  if (r.status === 401) { location.reload(); throw new Error('Войдите заново.'); }
  const j = await r.json();
  if (!r.ok) throw new Error(j.error || ('Ошибка ' + r.status));
  return j;
}
let lastScrollAt = 0, lastLoadAt = 0;
addEventListener('scroll', () => { lastScrollAt = performance.now(); }, { passive: true });
let me = null, tab = 'new', draftPlace = null, places = [], rev = -1, statuses = [], cats = [], ready = false, shown = PAGE_SIZE, toastTimer = 0;

function toast(text) {
  const n = $('#toast'); n.textContent = text; n.classList.add('on');
  clearTimeout(toastTimer); toastTimer = setTimeout(() => n.classList.remove('on'), 4500);
}
function showError(e) { const m = $('#job-msg'); m.className = 'err'; m.textContent = e.message || String(e); toast(m.textContent); }

function uiState() {
  return {
    cats: [...document.querySelectorAll('[data-cat]')].filter((c) => c.checked).map((c) => c.dataset.cat),
    city: $('#city').value, site: $('#f-site').value, sort: $('#f-sort').value,
    contact: $('#f-contact').value, msgDefault: true, chain: $('#f-chain').checked, tab, niche: $('#f-cat').value, fresh2: $('#f-fresh').value
  };
}
function saveUi() { api('/api/settings', { ui: JSON.stringify(uiState()) }).catch(() => {}); }

function filterParams() {
  return { tab, site: $('#f-site').value, status: $('#f-status').value, city: $('#f-city').value,
    text: $('#f-text').value.trim(), contact: $('#f-contact').value, chain: $('#f-chain').checked ? 1 : 0,
    hidden: $('#f-hidden').checked ? 1 : 0, sort: $('#f-sort').value, cats: nicheParam(), fresh: $('#f-fresh').value };
}
// Какие ниши показывать: «как в поиске» — отмеченные галочками в поиске, или выбранная одна / все.
function nicheParam() {
  const v = $('#f-cat').value;
  if (v) return v;
  const on = [...document.querySelectorAll('[data-cat]')].filter((c) => c.checked).map((c) => c.dataset.cat);
  return on.length ? on.join(',') : 'all';
}
function safeLink(url) {
  const u = /^https?:\/\//i.test(url) ? url : 'http://' + url;
  try { const p = new URL(u); return (p.protocol === 'http:' || p.protocol === 'https:') ? p.href : null; } catch (e) { return null; }
}
const NET = {
  instagram: ['Instagram', 'https://instagram.com/'], facebook: ['Facebook', 'https://facebook.com/'],
  telegram: ['Telegram', 'https://t.me/'], tiktok: ['TikTok', 'https://tiktok.com/@'],
  vk: ['VK', 'https://vk.com/'], youtube: ['YouTube', 'https://youtube.com/']
};
function handleOf(value) {
  const v = String(value || '').trim().replace(/^@/, '');
  if (!v) return null;
  if (/^https?:\/\//i.test(v)) {
    const u = safeLink(v);
    return u ? { url: u, name: '' } : null;
  }
  return { url: '', name: v.replace(/^.*\//, '') };
}
function digitsOf(value) {
  return String(value || '').split(/[;,]/)[0].replace(/\D/g, '');
}
// Ссылки, по которым можно написать заведению в один клик.
function linksFor(p) {
  const out = [], seen = new Set();
  let sc = {};
  try { sc = JSON.parse(p.social_check || '{}') || {}; } catch (e) {}
  const add = (title, url, state) => { if (url && !seen.has(title)) { seen.add(title); out.push({ title, url, state }); } };
  for (const part of String(p.socials || '').split(';')) {
    const text = part.trim(); if (!text) continue;
    const i = text.indexOf(':'); if (i < 0) continue;
    const key = text.slice(0, i).trim().toLowerCase(), value = text.slice(i + 1).trim();
    if (key === 'whatsapp') { const d = digitsOf(value); if (d.length >= 9) add('WhatsApp', 'https://wa.me/' + d); continue; }
    if (key === 'viber') { const d = digitsOf(value); if (d.length >= 9) add('Viber', 'viber://chat?number=%2B' + d); continue; }
    const h = handleOf(value); if (!h) continue;
    const net = NET[key];
    if (sc[key] === 'dead' && key === 'telegram') continue;  // аккаунта нет — пусть будет Telegram по номеру
    if (key === 'facebook' || key === 'fb.com' || key === 'www.fb.com') continue;  // заброшенные страницы только мешают
    if (net) add(net[0], h.url || (net[1] + h.name), sc[key]);
    else if (h.url) add(key, h.url, sc[key]);
  }
  if (p.site) {
    const host = (p.site.match(/^(?:https?:\/\/)?([^\/]+)/i) || [])[1] || '';
    for (const key in NET) if (host.toLowerCase().includes(key)) add(NET[key][0], safeLink(p.site));
  }
  if (p.instagram) add('Instagram', 'https://instagram.com/' + p.instagram);
  else if (!seen.has('Instagram')) {
    // аккаунт неизвестен: «!ducky» сразу перекидывает на первый найденный профиль, без страницы поиска.
    // Простой запрос без кавычек и фильтров — на проверке нужный профиль был первым.
    const q = 'site:instagram.com ' + String(p.name || '').replace(/[^0-9A-Za-zА-Яа-яЁёІіЇїЄєҐґ']+/g, ' ').trim() + ' ' + (p.city || '');
    add('Instagram', 'https://duckduckgo.com/?q=' + encodeURIComponent('!ducky ' + q));
    add('другие', 'https://duckduckgo.com/?q=' + encodeURIComponent(q));  // если первый профиль не тот — список
  }
  // мессенджеры — только на мобильный: на городской номер их не бывает
  const m = p.mobile || '';
  if (m) { add('Telegram', 'https://t.me/+' + m); add('Viber', 'viber://chat?number=%2B' + m); add('WhatsApp', 'https://wa.me/' + m); }
  const d = digitsOf(p.phone);
  if (d.length >= 9 && p.phone_kind !== 'bad') add('Позвонить', 'tel:+' + (d.length === 10 && d[0] === '0' ? '38' + d : d));
  if (p.email) add('Почта', 'mailto:' + p.email);
  // известный аккаунт на телефоне открываем сразу в приложении Instagram, а не во вкладке браузера
  for (const l of out) {
    const h = l.title === 'Instagram' && (l.url.match(/^https?:\/\/(?:www\.)?instagram\.com\/([A-Za-z0-9_.]{1,30})\/?$/) || [])[1];
    if (h && IS_ANDROID) l.url = 'intent://instagram.com/_u/' + h + '/#Intent;package=com.instagram.android;scheme=https;S.browser_fallback_url=' + encodeURIComponent('https://instagram.com/' + h) + ';end';
    else if (h && IS_IOS) l.url = 'instagram://user?username=' + h;
  }
  return out;
}
const IS_ANDROID = /Android/i.test(navigator.userAgent), IS_IOS = /iPhone|iPad|iPod/i.test(navigator.userAgent);
function linkRow(p, cls) {
  const box = el('div', { style: 'display:flex;flex-wrap:wrap;gap:6px;margin-top:6px' });
  for (const l of linksFor(p)) box.append(el('a', { class: (cls || 'mini') + (l.state === 'dead' ? ' dead' : l.state === 'ok' ? ' live' : ''),
    href: l.url, target: '_blank', rel: 'noopener noreferrer', text: l.title,
    title: l.state === 'dead' ? 'Ссылка не работает — аккаунт или страница удалены' : l.state === 'ok' ? 'Проверено: работает' : null }));
  return box.childNodes.length ? box : null;
}
function siteCell(p) {
  const td = el('td', { 'data-l': 'Сайт' });
  if (p.site_state === 'none') td.append(el('span', { class: 'tag none', text: p.searched_at ? 'сайта нет, искали' : 'сайта нет в карте' }));
  else if (p.site_state === 'social') td.append(el('span', { class: 'tag none', text: 'только соцсеть' }));
  else if (p.site_state === 'found') td.append(el('span', { class: 'tag', text: 'сайт нашёлся: ' + (p.found_how || '') }));
  else if (!p.checked_at) td.append(el('span', { class: 'tag', text: 'сайт не проверен' }));
  else if (!p.issues.length) td.append(el('span', { class: 'tag ok', text: 'проблем не найдено' }));
  for (const i of p.issues) td.append(el('span', { class: 'tag bad', text: i }));
  const href = p.site && safeLink(p.site);
  if (href) td.append(el('div', null, el('a', { href, target: '_blank', rel: 'noopener noreferrer', text: p.site.replace(/^https?:\/\//i, '').slice(0, 44) })));
  if (p.instagram && p.site_state === 'none') td.append(el('div', null, el('a', { href: 'https://instagram.com/' + p.instagram, target: '_blank', rel: 'noopener noreferrer', text: 'Instagram: @' + p.instagram })));
  if (p.hidden) td.append(el('div', { class: 'muted', text: p.hidden_why || 'скрыто' }));
  return td;
}
function save(p) { api('/api/place', { id: p.id, status: p.status, note: p.note }).then((j) => { rev = j.rev; toast('Сохранено'); }).catch(showError); }
async function hide(ids, on) {
  try { const j = await api('/api/hide', { ids, hide: on }); rev = j.rev; await loadPlaces(false); toast(on ? 'Скрыто' : 'Возвращено'); }
  catch (e) { showError(e); }
}
const isClosed = (p) => p.hidden_why === 'закрылось' || p.hidden_why === 'закрыто (отметка)';
async function markClosed(p, on) {
  try {
    await api('/api/closed', { id: p.id, closed: on });
    toast(on ? '«' + p.name + '» отмечено закрытым — у всех уберётся из «Новых»' : '«' + p.name + '» снова в работе');
    await loadPlaces(false);
  } catch (e) { showError(e); }
}
function render() {
  const list = places, body = $('#rows');
  body.replaceChildren();
  for (const p of list) {
    const sel = el('select', { 'aria-label': 'Статус: ' + p.name, onchange: (e) => moveTo(p, e.target.value) });
    for (const [v, t] of statuses) { const o = el('option', { value: v, text: t }); if (v === p.status) o.selected = true; sel.append(o); }
    const note = el('input', { value: p.note || '', 'aria-label': 'Заметка: ' + p.name, placeholder: 'заметка', onchange: (e) => { p.note = e.target.value; save(p); } });
    const contacts = el('td', { 'data-l': 'Контакты' });
    const soc = String(p.socials || '').split(';').map((x) => x.trim()).filter((x) => x && !/^(facebook|fb[.:]|www[.]fb)/i.test(x)).join('; ');
    if (p.phone) contacts.append(el('div', null, el('span', { text: p.phone }),
      p.phone_kind ? el('span', { class: 'ph ph-' + p.phone_kind, text: { mobile: 'моб.', landline: 'городской', bad: 'неверный номер' }[p.phone_kind] || '' }) : null));
    for (const c of [p.email, soc]) if (c) contacts.append(el('div', { text: c }));
    if (!contacts.childNodes.length) contacts.append(el('span', { class: 'muted', text: 'контактов на карте нет' }));
    const links = linkRow(p);
    if (links) contacts.append(links);
    const q = encodeURIComponent(p.name + ' ' + (p.city || '') + ' ' + (p.address || ''));
    const row = el('tr', {
      'data-id': p.id, class: (p.hidden ? 'dim ' : '') + 'pick',
      title: 'Нажмите на строку, чтобы собрать текст для этого заведения',
      onclick: (e) => { if (!e.target.closest('a, button, select, input, textarea')) openDraft(p); }
    },
      el('td', null, el('span', { class: 'score' + (p.score >= 70 ? ' hi' : ''), text: String(p.score) })),
      el('td', null,
        el('div', { text: p.name, style: 'font-weight:700;text-decoration:underline;text-underline-offset:3px' }),
        el('div', { class: 'muted', text: [p.kind, p.address, p.city].filter(Boolean).join(' · ') }),
        p.chain ? el('span', { class: 'tag', text: 'сеть' }) : null,
        isClosed(p) ? el('span', { class: 'tag bad', text: p.hidden_why === 'закрылось' ? 'закрылось' : 'отмечено: закрыто' }) : null,
        !isClosed(p) ? el('span', { class: 'tag ' + ((p.alive || 0) >= .7 ? 'ok' : ''), title: 'Насколько вероятно, что заведение работает: свежая база Overture, проверка на месте по карте' + (p.osm_check ? ' (' + p.osm_check + ')' : '') + ', живые соцсети',
          text: (p.alive || 0) < .05 ? 'не подтверждено' : 'работает ' + Math.round(p.alive * 100) + '%' }) : null,
        p.g_status && p.g_status !== 'CLOSED_PERMANENTLY' ? el('span', { class: 'tag ' + (p.g_status === 'OPERATIONAL' ? 'ok' : 'bad'),
          title: 'Проверено в Google' + (p.g_at ? ' ' + p.g_at.slice(0, 10) : ''),
          text: { OPERATIONAL: 'Google ✓', CLOSED_TEMPORARILY: 'Google: временно закрыто', NOT_FOUND: 'нет в Google' }[p.g_status] || '' }) : null,
        p.status !== 'new' && p.marked_at ? el('div', { class: 'muted', style: 'font-size:12px', text: 'в базе с ' + new Date(p.marked_at).toLocaleDateString('ru-RU', { day: 'numeric', month: 'short' }) }) : null),
      contacts, siteCell(p), el('td', { 'data-l': 'Статус' }, sel), el('td', { 'data-l': 'Заметка' }, note),
      el('td', null, el('div', { style: 'display:flex;flex-direction:column;gap:6px;min-width:146px' },
        el('button', { type: 'button', class: 'main', title: 'Текст под это заведение + куда отправить', text: 'Написать', onclick: () => openDraft(p) }),
        el('a', { class: 'mini', href: 'https://www.google.com/search?q=' + q, target: '_blank', rel: 'noopener noreferrer', text: 'Найти в Google' }),
        el('a', { class: 'mini', href: p.map || ('https://www.openstreetmap.org/' + encodeURI(p.id)), target: '_blank', rel: 'noopener noreferrer', text: 'На карте' }),
        el('button', { type: 'button', text: 'У них есть сайт', onclick: () => askSite(p) }),
        el('button', { type: 'button', text: p.hidden ? 'Вернуть' : 'Скрыть', onclick: () => hide([p.id], !p.hidden) }),
        el('button', { type: 'button', class: isClosed(p) ? '' : 'warn', title: 'Заведение больше не работает — уберётся из «Новых» у всех',
          text: isClosed(p) ? 'Работает' : 'Закрылось', onclick: () => markClosed(p, !isClosed(p)) }))));
    body.append(row);
  }
  updTabs();
  $('#count').textContent = 'Показано ' + list.length.toLocaleString('ru-RU') + ' из ' + total.toLocaleString('ru-RU');
  // строгая «актуальность» прячет почти всё вне кафе: там заведения из страниц Facebook, пока Google их не проверил
  const wb = $('#wider-btn');
  wb.hidden = !(wider > total);
  wb.textContent = 'Ещё ' + (wider - total).toLocaleString('ru-RU') + ' в «Подтверждённых» — показать';
  $('#more-btn').hidden = list.length >= total;
}
let draftPick = 'short';
async function openDraft(p) {
  try {
    draftPlace = p;
    const hasSite = p.site_state === 'site' || p.site_state === 'found';
    if (hasSite) toast('Проверяю их сайт…');
    const j = await api('/api/draft?id=' + encodeURIComponent(p.id));
    const tabs = $('#draft-tabs');
    tabs.replaceChildren();
    const show = (v) => {
      draftPick = v.key; $('#draft-text').value = v.text; $('#copy-msg').textContent = '';
      for (const b of tabs.children) {
        const on = b.dataset.key === v.key;
        b.classList.toggle('main', on); b.setAttribute('aria-pressed', String(on));
      }
    };
    for (const v of j.variants) tabs.append(el('button', { type: 'button', 'data-key': v.key, text: v.title, onclick: () => show(v) }));
    show(j.variants.find((v) => v.key === draftPick) || j.variants[0]);
    $('#draft-title').textContent = 'Черновик для «' + j.name + '»';
    $('#draft-contact').textContent = (j.contact ? ('Куда писать: ' + j.contact) : 'Контактов в карте нет: ищите через «Найти в Google»') +
      ({ OPERATIONAL: ' · Google: работает ✓', CLOSED_PERMANENTLY: ' · Google: ЗАКРЫТО НАВСЕГДА', CLOSED_TEMPORARILY: ' · Google: временно закрыто',
         NOT_FOUND: ' · Google: нет на картах' }[j.google] || '');
    const an = j.analysis || {}, iss = (an.issues || []).join(', ');
    $('#draft-analysis').textContent = 'Анализ: ' + ({
      none: '🔴 сайта нет — текст про то, что даст сайт',
      social: '🔴 только соцсети, своего сайта нет — текст про то, что даст сайт',
      broken: '⚫ сайт не работает (' + iss + ') — текст про новый рабочий сайт',
      bad: '🟠 плохой сайт: ' + iss + ' — текст про переделку',
      ok: '🟢 сайт в порядке — продать сложнее, может, лучше пропустить',
      unchecked: '⚪ сайт не удалось проверить' }[an.verdict] || '—');
    if (j.google && j.google !== p.g_status) { p.g_status = j.google; }
    if (j.place) Object.assign(p, j.place);  // Google мог добавить Instagram или телефон
    const box = $('#draft-links');
    box.replaceChildren();
    for (const l of linksFor(p)) {
      const a = el('a', { class: 'mini', style: 'padding:9px 14px', href: l.url, target: '_blank', rel: 'noopener noreferrer', text: l.title,
        title: 'Скопирует текст и откроет ' + l.title });
      a.addEventListener('click', () => {
        const text = $('#draft-text').value;
        // WhatsApp умеет подставить текст сам, остальным — вставить из буфера
        if (l.title === 'WhatsApp' && /^https:\/\/wa\.me\/\d+$/.test(l.url)) a.href = l.url + '?text=' + encodeURIComponent(text);
        if (navigator.clipboard) navigator.clipboard.writeText(text).catch(() => {});
        $('#copy-msg').textContent = 'Текст скопирован — вставьте его в чат и отправьте';
        $('#sent-btn').hidden = false;
      });
      box.append(a);
    }
    $('#sent-btn').hidden = p.status === 'written' || p.status === 'replied';
    if (!box.childNodes.length) box.append(el('a', { class: 'mini', style: 'padding:9px 14px', href: 'https://www.google.com/search?q=' + encodeURIComponent(p.name + ' ' + (p.city || '')), target: '_blank', rel: 'noopener noreferrer', text: 'Найти в Google' }));
    $('#draft-dlg').showModal();
  } catch (e) { showError(e); }
}
// Список приходит с сервера страницами по 200: фильтры и сортировку считает сервер,
// поэтому даже база на сотни тысяч заведений не грузит телефон.
let total = 0, counts = { new: 0, base: 0 }, loadSeq = 0, wider = 0;
async function loadPlaces(more) {
  const seq = ++loadSeq, q = new URLSearchParams(filterParams());
  q.set('offset', more ? places.length : 0);
  q.set('limit', more ? PAGE_SIZE : Math.min(1000, Math.max(PAGE_SIZE, places.length)));
  const j = await api('/api/places?' + q);
  if (seq !== loadSeq) return;  // пока ждали, фильтр уже поменяли
  places = more ? places.concat(j.places) : j.places; rev = j.rev; total = j.total; counts = j.counts;
  if (!more) wider = j.wider || 0;
  if (j.cities) {
    const sel = $('#f-city'), cur = sel.value;
    sel.replaceChildren(el('option', { value: '', text: 'Все города' }));
    const names = j.cities.map((c) => c[0]).sort((a, b) => a.localeCompare(b, 'ru'));
    const n = Object.fromEntries(j.cities);
    for (const c of names) sel.append(el('option', { value: c, text: c + ' · ' + n[c] }));
    if (cur && !n[cur]) sel.append(el('option', { value: cur, text: cur }));
    sel.value = cur;
  }
  render();
}
function reload() { loadPlaces(false).catch(showError); }
// ---------- участники и профиль (как в Discord) ----------
const ST_LABEL = { online: 'В сети', idle: 'Не на месте', dnd: 'Не беспокоить', invisible: 'Невидимка', offline: 'Не в сети' };
const COLORS = ['#5865F2', '#FF8F8F', '#3BA55C', '#FAA61A', '#EB459E', '#00B0F4', '#9B59B6', '#2B2D31'];
let members = [], meU = null;
function avatarEl(u, size, withDot) {
  const box = el('span', { class: 'av', style: 'width:' + size + 'px;height:' + size + 'px;font-size:' + Math.round(size * .42) + 'px;background:' + (u.color || '#3a3c43') });
  if (u.avatar) box.append(el('img', { src: u.avatar, alt: '', loading: 'lazy' }));
  else box.append(el('span', { text: (u.name || u.login || '?').trim().slice(0, 1).toUpperCase() }));
  if (withDot) box.append(el('i', { class: 'dot s-' + u.status, title: ST_LABEL[u.status] || '' }));
  return box;
}
function cardEl(u) {
  const card = el('div', { class: 'card-p' });
  card.append(el('div', { class: 'card-ban', style: 'background:' + (u.color || '#2b2d31') }));
  const head = el('div', { class: 'card-head' }, avatarEl(u, 76, true));
  card.append(head);
  const body = el('div', { class: 'card-b' },
    el('div', { class: 'card-name' }, el('span', { text: u.name || u.login }), planBadge(u.plan)),
    el('div', { class: 'muted', text: '@' + u.login + (u.owner ? ' · владелец' : '') }));
  body.append(el('div', { class: 'card-st' }, el('i', { class: 'dot s-' + u.status }), el('span', { text: u.status_text || ST_LABEL[u.status] || '' })));
  if (u.bio) body.append(el('div', { class: 'card-sec' }, el('div', { class: 'mono', text: 'О себе' }), el('div', { class: 'card-bio', text: u.bio })));
  body.append(el('div', { class: 'card-sec' }, el('div', { class: 'mono', text: 'В Zorko' }),
    el('div', { text: 'с ' + new Date(u.created || Date.now()).toLocaleDateString('ru-RU', { day: 'numeric', month: 'long', year: 'numeric' }) + (u.worked != null ? ' · в работе: ' + u.worked : '') })));
  card.append(body);
  return card;
}
function renderDock() {
  meU = members.find((u) => u.me) || meU;
  if (meU) {
    $('#me-av').replaceChildren(avatarEl(meU, 34, true));
    $('#me-name').textContent = meU.name;
    $('#me-stat').textContent = meU.status_text || ST_LABEL[meU.status];
    const pb = $('#plan-btn'); pb.className = 'pl pl-' + (meU.plan || 'free'); pb.textContent = (PL_TITLE[meU.plan] || 'Free').toUpperCase();
  }
  const vis = members.filter((u) => !u.blocked || (me && me.owner));
  $('#dock-n').textContent = vis.length;
  const on = vis.filter((u) => u.status !== 'offline' && u.status !== 'invisible').length;
  $('#dock-on').textContent = on ? 'в сети: ' + on : '';
  const list = $('#dock-list');
  list.replaceChildren();
  for (const u of vis) {
    list.append(el('button', { type: 'button', role: 'listitem', class: 'mem' + (u.status === 'offline' ? ' off' : '') + (u.blocked ? ' blk' : ''),
      onclick: (e) => { e.stopPropagation(); showCard(u); } },
      avatarEl(u, 32, true),
      el('span', { class: 'mem-t' }, el('b', null, el('span', { text: u.name }), u.plan && u.plan !== 'free' ? planBadge(u.plan) : null), el('span', { text: u.blocked ? 'доступ закрыт' : (u.status_text || ST_LABEL[u.status]) }))));
  }
}
async function loadMembers() {
  if (!me) return;
  try { const j = await api('/api/members'); members = j.members; renderDock(); } catch (e) {}
}
function showCard(u) {
  const c = $('#pcard');
  c.replaceChildren(cardEl(u));
  if (me && me.owner && !u.owner) {
    c.firstChild.append(el('div', { class: 'card-act' }, el('button', { type: 'button', class: u.blocked ? '' : 'warn', text: u.blocked ? 'Открыть доступ' : 'Закрыть доступ',
      onclick: () => act(async () => { await api('/api/user-block', { id: u.id, block: !u.blocked }); toast(u.blocked ? 'Доступ открыт' : 'Доступ закрыт'); c.hidden = true; await loadMembers(); if ($('#users-box')) loadUsers().catch(() => {}); }) })));
  }
  if (u.me) c.firstChild.append(el('div', { class: 'card-act' }, el('button', { type: 'button', text: 'Изменить профиль', onclick: () => { c.hidden = true; openProfile(); } })));
  c.hidden = false;
}
document.addEventListener('click', (e) => { if (!e.target.closest('#pcard')) $('#pcard').hidden = true; });
document.addEventListener('keydown', (e) => { if (e.key === 'Escape') $('#pcard').hidden = true; });
function setDock(open) {
  $('#dock-list-wrap').hidden = !open; $('#dock').classList.toggle('open', open);
  $('#dock-toggle').setAttribute('aria-expanded', String(open));
  try { localStorage.setItem('zorko-dock-open', open ? '1' : '0'); } catch (e) {}
  if (open) loadMembers();
}
$('#dock-toggle').addEventListener('click', (e) => { e.stopPropagation(); setDock($('#dock-list-wrap').hidden); });
$('#prof-btn').addEventListener('click', () => openProfile());

// редактор профиля с живым превью
let draft = null;
function previewProfile() {
  const u = Object.assign({}, meU || {}, draft, { status: draft.status === 'invisible' ? 'invisible' : draft.status });
  $('#pe-preview').replaceChildren(cardEl(u));
  $('#pe-av').replaceChildren(avatarEl(u, 56, false));
  for (const b of $('#pe-status').children) b.setAttribute('aria-checked', String(b.dataset.v === draft.status));
  for (const b of $('#pe-colors').children) if (b.dataset.c) b.classList.toggle('on', b.dataset.c.toLowerCase() === (draft.color || '').toLowerCase());
}
function openProfile() {
  if (!meU) return;
  draft = { name: meU.name, color: meU.color || COLORS[0], status: meU.my_status || 'online', status_text: meU.status_text, bio: meU.bio, avatar: meU.avatar, newAvatar: null };
  $('#pe-name').value = draft.name; $('#pe-st').value = draft.status_text || ''; $('#pe-bio').value = draft.bio || ''; $('#pe-msg').textContent = '';
  const sw = $('#pe-colors'); sw.replaceChildren();
  for (const c of COLORS) sw.append(el('button', { type: 'button', class: 'sw', 'data-c': c, style: 'background:' + c, 'aria-label': 'Цвет ' + c, onclick: () => { draft.color = c; previewProfile(); } }));
  const pick = el('input', { type: 'color', value: draft.color, 'aria-label': 'Свой цвет', oninput: (e) => { draft.color = e.target.value; previewProfile(); } });
  sw.append(el('label', { class: 'sw sw-pick', title: 'Свой цвет' }, pick));
  const seg = $('#pe-status'); seg.replaceChildren();
  for (const v of ['online', 'idle', 'dnd', 'invisible']) seg.append(el('button', { type: 'button', role: 'radio', 'data-v': v, onclick: () => { draft.status = v; previewProfile(); } }, el('i', { class: 'dot s-' + v }), el('span', { text: ST_LABEL[v] })));
  previewProfile();
  $('#prof-dlg').showModal();
}
$('#pe-name').addEventListener('input', (e) => { draft.name = e.target.value.trim() || meU.login; previewProfile(); });
$('#pe-st').addEventListener('input', (e) => { draft.status_text = e.target.value; previewProfile(); });
$('#pe-bio').addEventListener('input', (e) => { draft.bio = e.target.value; previewProfile(); });
$('#pe-noav').addEventListener('click', () => { draft.avatar = ''; draft.newAvatar = ''; previewProfile(); });
$('#pe-file').addEventListener('change', async (e) => {
  const f = e.target.files[0]; e.target.value = '';
  if (!f) return;
  try {
    const img = await createImageBitmap(f), side = Math.min(img.width, img.height), N = 192;
    const cv = document.createElement('canvas'); cv.width = cv.height = N;
    cv.getContext('2d').drawImage(img, (img.width - side) / 2, (img.height - side) / 2, side, side, 0, 0, N, N);
    let url = cv.toDataURL('image/webp', .86);
    if (!url.startsWith('data:image/webp')) url = cv.toDataURL('image/jpeg', .86);
    draft.avatar = url; draft.newAvatar = url; previewProfile();
  } catch (err) { $('#pe-msg').textContent = 'Эту картинку не получилось открыть.'; }
});
$('#pe-cancel').addEventListener('click', () => $('#prof-dlg').close());
$('#pe-save').addEventListener('click', async () => {
  const body = { name: $('#pe-name').value, color: draft.color, status: draft.status, status_text: $('#pe-st').value, bio: $('#pe-bio').value };
  if (draft.newAvatar !== null) body.avatar = draft.newAvatar;
  try { await api('/api/profile', body); $('#prof-dlg').close(); toast('Профиль сохранён'); await loadMembers(); }
  catch (err) { $('#pe-msg').textContent = err.message; }
});

// ---------- подписки ----------
const PL_FEAT = [['scans_day', 'Поисков в день'], ['cities', 'Городов за поиск'], ['checks_day', 'Проверок сайтов в день'],
  ['overture', 'Большая база Overture'], ['export', 'Выгрузка в CSV'], ['insta', 'Поиск Instagram'], ['google', 'Проверка в Google']];
const PL_TITLE = { free: 'Free', pro: 'Pro', ultra: 'Ultra', owner: 'Владелец' };
function planBadge(key) { return el('span', { class: 'pl pl-' + (key || 'free'), text: (PL_TITLE[key] || 'Free').toUpperCase() }); }
let plansData = null;
const limText = (v) => v === true ? 'да' : v === false ? '—' : v < 0 ? 'без лимита' : String(v);
async function openPlans() {
  plansData = await api('/api/plans');
  const mine = plansData.mine, grid = $('#plans-grid'), editable = !!(me && me.owner);
  if (mine) {
    const L = mine.limits, left = (used, lim) => lim < 0 ? 'без лимита' : Math.max(0, lim - used) + ' из ' + lim;
    $('#plans-mine').textContent = (mine.plan === 'owner' ? 'Вы владелец — всё без ограничений.' :
      'Ваш тариф: ' + PL_TITLE[mine.plan] + (mine.until ? ' до ' + new Date(mine.until).toLocaleDateString('ru-RU', { day: 'numeric', month: 'long' }) : mine.plan === 'free' ? '' : ' навсегда') +
      '. Сегодня осталось поисков: ' + left(mine.used.scan, L.scans_day) + ', проверок сайтов: ' + left(mine.used.check, L.checks_day) + '.');
  }
  grid.replaceChildren();
  for (const key of plansData.order) {
    const P = plansData.plans[key], card = el('div', { class: 'plan-c' + (mine && mine.plan === key ? ' cur' : ''), 'data-k': key });
    card.append(el('div', { class: 'plan-h' }, planBadge(key), mine && mine.plan === key ? el('span', { class: 'muted', text: 'ваш' }) : null));
    card.append(editable ? el('input', { class: 'plan-price', 'data-f': 'price', value: P.price, 'aria-label': 'Цена ' + P.title }) : el('div', { class: 'plan-price', text: P.price }));
    const ul = el('div', { class: 'plan-f' });
    for (const [f, t] of PL_FEAT) {
      let val;
      if (!editable) val = el('b', { text: limText(P[f]) });
      else if (typeof P[f] === 'boolean') val = el('input', { type: 'checkbox', 'data-f': f, 'aria-label': t, ...(P[f] ? { checked: '' } : {}) });
      else val = el('input', { type: 'number', min: '-1', max: f === 'cities' ? '20' : '100000', 'data-f': f, value: P[f], 'aria-label': t, title: '-1 — без лимита' });
      ul.append(el('div', { class: 'plan-row' }, el('span', { text: t }), val));
    }
    card.append(ul);
    grid.append(card);
  }
  $('#plans-save').hidden = !editable;
  $('#plans-note').textContent = editable ? '-1 — без лимита. Выдавать подписки — в блоке «Пользователи».' : 'Подписку выдаёт владелец Zorko — напишите ему.';
  $('#plans-dlg').showModal();
}
$('#plan-btn').addEventListener('click', () => openPlans().catch(showError));
$('#plans-close').addEventListener('click', () => $('#plans-dlg').close());
$('#plans-save').addEventListener('click', () => act(async () => {
  const out = {};
  for (const card of $('#plans-grid').children) {
    const o = out[card.dataset.k] = {};
    for (const inp of card.querySelectorAll('[data-f]')) o[inp.dataset.f] = inp.type === 'checkbox' ? inp.checked : inp.type === 'number' ? Number(inp.value) : inp.value;
  }
  await api('/api/plans-save', { plans: out }); toast('Тарифы сохранены'); $('#plans-dlg').close();
}));

function initDock() {
  $('#dock').hidden = false;
  let open = false;
  try { open = localStorage.getItem('zorko-dock-open') === '1'; } catch (e) {}
  setDock(open);
  loadMembers();
  setInterval(() => { if (!document.hidden) loadMembers(); }, 20000);
}

// Пользователи (видит только владелец): свернуть/развернуть, закрыть или открыть доступ.
function whenText(iso) {
  if (!iso) return 'ещё не заходил';
  const d = new Date(iso), mins = Math.round((Date.now() - d) / 60000);
  if (mins < 3) return 'сейчас в сети';
  if (mins < 60) return mins + ' мин назад';
  if (mins < 1440) return Math.round(mins / 60) + ' ч назад';
  return d.toLocaleDateString('ru-RU', { day: 'numeric', month: 'short' });
}
async function loadUsers() {
  const j = await api('/api/users'), box = $('#users-list');
  $('#users-n').textContent = j.users.length;
  const online = j.users.filter((u) => !u.blocked && u.last_seen && Date.now() - new Date(u.last_seen) < 180000).length;
  $('#users-sum').textContent = online ? 'в сети: ' + online : '';
  box.replaceChildren();
  for (const u of j.users) {
    box.append(el('div', { class: 'urow' + (u.blocked ? ' off' : '') },
      el('div', { class: 'u-who' },
        el('b', { text: u.login }),
        u.id === 1 ? el('span', { class: 'tag', text: 'владелец' }) : null,
        u.blocked ? el('span', { class: 'tag bad', text: 'доступ закрыт' }) : null),
      el('div', { class: 'muted u-meta', text: 'с ' + new Date(u.created).toLocaleDateString('ru-RU') + ' · ' + whenText(u.last_seen) + ' · в работе: ' + u.worked }),
      u.id === 1 ? el('span') : grantBox(u),
      u.id === 1 ? el('span') : el('button', { type: 'button', class: u.blocked ? '' : 'warn', text: u.blocked ? 'Открыть доступ' : 'Закрыть доступ',
        onclick: () => act(async () => {
          await api('/api/user-block', { id: u.id, block: !u.blocked });
          toast(u.blocked ? 'Доступ для ' + u.login + ' открыт' : 'Доступ для ' + u.login + ' закрыт');
          await loadUsers();
        }) })));
  }
}
function grantBox(u) {
  const plan = el('select', { 'aria-label': 'Тариф для ' + u.login },
    ...['free', 'pro', 'ultra'].map((k) => { const o = el('option', { value: k, text: PL_TITLE[k] }); if (k === u.plan) o.selected = true; return o; }));
  const days = el('select', { 'aria-label': 'Срок' },
    ...[[7, '7 дней'], [30, '30 дней'], [90, '90 дней'], [365, 'год'], [0, 'навсегда']].map(([v, t]) => { const o = el('option', { value: v, text: t }); if (v === 30) o.selected = true; return o; }));
  const now = el('span', { class: 'u-plan' }, planBadge(u.plan),
    el('span', { class: 'muted', text: u.plan_until ? ' до ' + new Date(u.plan_until).toLocaleDateString('ru-RU') : (u.plan === 'free' ? '' : ' навсегда') }));
  return el('div', { class: 'u-grant' }, now, plan, days, el('button', { type: 'button', text: 'Выдать',
    onclick: () => act(async () => {
      await api('/api/grant', { id: u.id, plan: plan.value, days: Number(days.value) });
      toast(PL_TITLE[plan.value] + ' для ' + u.login + (plan.value === 'free' ? '' : Number(days.value) ? ' на ' + days.selectedOptions[0].text : ' навсегда'));
      await loadUsers(); loadMembers();
    }) }));
}
function initUsers() {
  $('#users-sec').hidden = false;
  const box = $('#users-box');
  try { box.open = localStorage.getItem('zorko-users-open') === '1'; } catch (e) {}
  box.addEventListener('toggle', () => {
    try { localStorage.setItem('zorko-users-open', box.open ? '1' : '0'); } catch (e) {}
    if (box.open) loadUsers().catch(showError);
  });
  loadUsers().catch(showError);
}
let textTimer = 0;
function minutes(sec) { return sec < 90 ? 'меньше двух минут' : 'примерно ' + Math.round(sec / 60) + ' мин'; }
function buildCats(list, saved) {
  const fc = $('#f-cat');
  if (fc.options.length <= 2) for (const [key, title] of list) fc.append(el('option', { value: key, text: title }));
  const box = $('#cats');
  box.replaceChildren();
  for (const [key, title] of list) {
    const input = el('input', { type: 'checkbox', 'data-cat': key, onchange: () => { saveUi(); if (!$('#f-cat').value) { places = []; reload(); } } });
    if (saved && saved.length ? saved.includes(key) : true) input.checked = true;
    box.append(el('label', { class: 'check' }, input, el('span', { text: title })));
  }
  box.append(el('label', { class: 'check' }, el('input', {
    type: 'checkbox', onchange: (e) => { for (const c of document.querySelectorAll('[data-cat]')) c.checked = e.target.checked; saveUi(); if (!$('#f-cat').value) { places = []; reload(); } }
  }), el('span', { text: 'Выбрать все' })));
}
async function refresh() {
  const s = await api('/api/state');
  if (!ready) {
    ready = true; statuses = s.statuses; cats = s.categories; me = s.me;
    if (me) {
      $('#me').hidden = false; $('#me-login').textContent = me.login;
      if (me.owner) { initUsers(); $('#refresh-btn').hidden = false; $('#gkey-btn').hidden = false; gInfo = me.google_info; }
      $('#google-btn').hidden = !me.google;
      initDock();
      if (me.owner && me.invite) { $('#invite-line').hidden = false; $('#invite-line').textContent = 'Код приглашения для друзей: ' + me.invite; }
      $('#job-msg').textContent = 'Выберите категории, введите город и нажмите «Найти заведения».';
    }
    let saved = null;
    try { saved = JSON.parse(s.settings.ui || 'null'); } catch (e) {}
    buildCats(cats, saved && saved.cats);
    for (const [v, t] of s.statuses) $('#f-status').append(el('option', { value: v, text: t }));
    $('#my-name').value = s.settings.my_name || ''; $('#offer').value = s.settings.offer || '';
    $('#lang').value = s.settings.lang === 'ru' ? 'ru' : 'ua';
    if (saved) {
      $('#city').value = saved.city || '';
      $('#f-site').value = saved.site || 'lead'; $('#f-sort').value = saved.sort || 'score';
      // один раз переводим всех на «есть мессенджер»: работаем через Telegram/Viber/WhatsApp, одна Instagram не нужна
      $('#f-contact').value = saved.msgDefault ? (saved.contact || '') : 'msg'; $('#f-chain').checked = saved.chain !== false;
      tab = saved.tab === 'base' ? 'base' : 'new';
      if (saved.niche) $('#f-cat').value = saved.niche;
      if (saved.fresh2 !== undefined) $('#f-fresh').value = saved.fresh2;
    }
  }
  const j = s.job, pct = j.total ? Math.round(100 * j.done / j.total) : 0;
  $('#bar').firstElementChild.style.width = pct + '%';
  $('#bar').setAttribute('aria-valuenow', String(pct));
  const msg = $('#job-msg');
  let text = j.error || j.msg || '';
  if (!j.error && j.kind === 'ping' && !j.running && j.msg) { msg.className = 'muted'; msg.textContent = j.msg; }
  if (!j.error && j.running && j.kind === 'scan') text += '. Найдено на карте: ' + j.found + ', новых: ' + j.added;
  if (!j.error && j.running && j.kind === 'check' && j.found) text += '. Сайтов нашлось: ' + j.found;
  if (!j.error && j.running && j.eta) text += '. Осталось ' + minutes(j.eta);
  if (!j.error && !j.running && j.msg === 'Остановлено' && j.total) text += ' на ' + j.done + ' из ' + j.total + '. Найденное сохранено.';
  msg.className = j.error ? 'err' : 'muted';
  if (text) msg.textContent = text;
  $('#scan-btn').disabled = $('#check-btn').disabled = $('#clear-btn').disabled = $('#ping-btn').disabled = j.running;
  $('#stop-btn').disabled = !j.running;
  const st = s.stats, total = (st.none || 0) + (st.social || 0) + (st.site || 0) + (st.found || 0);
  $('#stats').textContent = 'В базе: ' + total + ' · без сайта: ' + (st.none || 0) + ' · только соцсеть: ' +
    (st.social || 0) + ' · сайт нашёлся: ' + (st.found || 0) + ' · сайт в карте: ' + (st.site || 0) +
    (st.hidden ? ' · скрыто: ' + st.hidden : '');
  if (window.setTiles) window.setTiles(st, j);
  const editing = document.activeElement && document.activeElement.closest('#rows');
  const now = performance.now(), calm = now - lastScrollAt > 1500;
  if (s.rev !== rev && !editing && (rev < 0 || (calm && (!j.running || now - lastLoadAt > 10000)))) {
    lastLoadAt = now; await loadPlaces();
  }
}
async function tick() {
  try { await refresh(); }
  catch (e) { $('#job-msg').className = 'err'; $('#job-msg').textContent = 'Нет связи с программой. Проверьте, что чёрное окно Zorko не закрыто.'; }
  setTimeout(tick, 1000);
}
async function act(fn) { try { await fn(); await refresh(); } catch (e) { showError(e); } }
$('#scan-form').addEventListener('submit', (e) => {
  e.preventDefault();
  act(async () => {
    const chosen = [...document.querySelectorAll('[data-cat]')].filter((c) => c.checked).map((c) => c.dataset.cat);
    if (!chosen.length) throw new Error('Выберите хотя бы одну категорию.');
    await api('/api/scan', { cities: $('#city').value, cats: chosen });
    saveUi(); $('#f-site').value = 'lead'; toast('Поиск запущен');
  });
});
$('#check-btn').addEventListener('click', () => act(async () => {
  await api('/api/check', { deep: $('#deep').checked, insta: $('#insta').checked });
  toast('Ищу сайты и проверяю их. Это самая долгая часть, можно остановить в любой момент.');
}));
$('#stop-btn').addEventListener('click', () => act(async () => { await api('/api/stop', {}); toast('Остановлено'); }));
let gInfo = null;
function showGInfo() {
  const g = gInfo || {};
  $('#gkey-state').textContent = g.has_key ? ('Ключ сохранён (…' + g.tail + '). Сегодня проверено ' + g.used + ' из ' + g.limit + '.')
    : 'Ключа пока нет. Вставьте ключ Google Places API — он хранится только на сервере и сюда больше не выводится.';
  $('#gkey-limit').value = g.limit || 160;
  $('#gkey-auto').value = g.auto != null ? g.auto : 100;
  $('#gkey-det').value = g.det_limit != null ? g.det_limit : 30;
  if (g.has_key) $('#gkey-state').textContent += ' Контактов сегодня: ' + (g.det_used || 0) + ' из ' + (g.det_limit || 0) + '.';
  const st = (g.last && g.last.stat) || {}, names = Object.fromEntries((cats || []).map((c) => [c[0], c[1]]));
  const parts = Object.entries(st).map(([k, v]) => (names[k] || k) + ': ✓' + (v.OPERATIONAL || 0) + ' ✗' + ((v.CLOSED_PERMANENTLY || 0) + (v.NOT_FOUND || 0)) +
    (v['+Instagram'] ? ' +Instagram ' + v['+Instagram'] : '') + (v['+телефон'] ? ' +тел. ' + v['+телефон'] : '') + (v['+сайт'] ? ' (у ' + v['+сайт'] + ' нашёлся сайт)' : ''));
  $('#gkey-last').textContent = g.last && g.last.day ? ('Ночная проверка ' + g.last.day + ' (✓ работают, ✗ закрыты или нет на картах) — ' + (parts.join(' · ') || 'нечего было проверять')) : 'Ночная проверка ещё не запускалась: первая пройдёт этой ночью (2:00–6:00).';
}
$('#gkey-btn').addEventListener('click', () => { $('#gkey-input').value = ''; $('#gkey-msg').hidden = true; showGInfo(); $('#gkey-dlg').showModal(); });
$('#gkey-cancel').addEventListener('click', () => $('#gkey-dlg').close());
async function saveGKey(body) {
  try {
    const j = await api('/api/google-key', body);
    gInfo = j.google; showGInfo(); $('#gkey-input').value = '';
    $('#google-btn').hidden = !gInfo.has_key;
    toast(gInfo.has_key ? 'Ключ Google сохранён' : 'Ключ Google удалён');
  } catch (e) { $('#gkey-msg').textContent = e.message; $('#gkey-msg').hidden = false; }
}
$('#gkey-save').addEventListener('click', () => {
  const body = { limit: $('#gkey-limit').value, auto: $('#gkey-auto').value, det: $('#gkey-det').value };
  if ($('#gkey-input').value.trim()) body.key = $('#gkey-input').value.trim();
  saveGKey(body);
});
$('#gkey-del').addEventListener('click', () => saveGKey({ key: '' }));
$('#google-btn').addEventListener('click', () => act(async () => {
  await api('/api/google-check', { filters: filterParams() });
  toast('Проверяю в Google заведения из списка');
}));
$('#refresh-btn').addEventListener('click', () => act(async () => { await api('/api/refresh', {}); toast('Обновляю базу: перепроверяю все города'); }));
$('#ping-btn').addEventListener('click', () => act(async () => { await api('/api/ping', {}); toast('Проверяю связь с серверами карт'); }));
$('#csv-btn').addEventListener('click', () => act(async () => {
  if (!total) throw new Error('Показывать нечего: измените фильтры.');
  const filters = filterParams();
  if (me) {  // на сервере файл скачивается в телефон или браузер
    const r = await fetch('/api/export', { method: 'POST', headers: { 'Content-Type': 'application/json', 'X-Zorko': '1' }, body: JSON.stringify({ filters }) });
    if (!r.ok) throw new Error('Не получилось выгрузить.');
    const a = el('a', { href: URL.createObjectURL(await r.blob()), download: 'zorko.csv' });
    document.body.append(a); a.click(); a.remove();
    toast('Скачано строк: ' + total);
    return;
  }
  const j = await api('/api/export-file', { filters });
  toast('Сохранено строк: ' + j.rows + '. Файл: ' + j.path);
}));
let sitePlace = null;
function askSite(p) {
  sitePlace = p;
  $('#site-msg').hidden = true;
  $('#site-input').value = p.site || '';
  $('#site-title').textContent = 'Сайт для «' + p.name + '»';
  $('#site-dlg').showModal();
  $('#site-input').focus();
}
$('#site-cancel').addEventListener('click', () => $('#site-dlg').close());
$('#site-save').addEventListener('click', async () => {
  const value = $('#site-input').value.trim(), msg = $('#site-msg');
  if (!value) { msg.hidden = false; msg.textContent = 'Впишите адрес сайта или нажмите «Отмена».'; return; }
  try {
    const j = await api('/api/mark-site', { id: sitePlace.id, site: value });
    rev = j.rev; $('#site-dlg').close(); await loadPlaces();
    toast('Записано: у «' + sitePlace.name + '» есть сайт');
  } catch (e) { msg.hidden = false; msg.textContent = e.message; }
});
$('#site-input').addEventListener('keydown', (e) => { if (e.key === 'Enter') { e.preventDefault(); $('#site-save').click(); } });
$('#clear-btn').addEventListener('click', () => $('#clear-dlg').showModal());
$('#clear-no').addEventListener('click', () => $('#clear-dlg').close());
$('#clear-yes').addEventListener('click', () => act(async () => { await api('/api/clear', {}); $('#clear-dlg').close(); toast('База очищена'); }));
$('#more-btn').addEventListener('click', () => { loadPlaces(true).catch(showError); });
$('#logout-btn').addEventListener('click', () => act(async () => { await api('/api/logout', {}); location.reload(); }));
// Перешли по любой ссылке заведения — оно уходит из «Новых» во вкладку «База».
function moveTo(p, status) {
  const was = p.status;
  p.status = status; save(p);
  if ((was === 'new') === (status === 'new')) return;
  counts[was === 'new' ? 'new' : 'base']--; counts[status === 'new' ? 'new' : 'base']++;
  updTabs();
  if (!$('#f-status').value) {  // заведение ушло в другую вкладку — убираем из этой
    setTimeout(() => { places = places.filter((x) => x !== p); total = Math.max(0, total - 1); render(); }, 400);
  }
}
function toBase(p) {
  if (!p || p.status !== 'new') return;
  moveTo(p, 'base');
}
$('#rows').addEventListener('click', (e) => {
  const a = e.target.closest('a'), tr = e.target.closest('tr');
  if (a && tr) toBase(places.find((x) => x.id === tr.dataset.id));
});
$('#draft-links').addEventListener('click', (e) => { if (e.target.closest('a')) toBase(draftPlace); });
$('#draft-dlg').addEventListener('close', () => render());
function updTabs() {
  const n = counts.new.toLocaleString('ru-RU'), b = counts.base.toLocaleString('ru-RU');
  $('#tab-new').textContent = 'Новые · ' + n; $('#tab-base').textContent = 'База · ' + b;
  for (const [id, k] of [['#tab-new', 'new'], ['#tab-base', 'base']]) { $(id).classList.toggle('main', tab === k); $(id).setAttribute('aria-pressed', String(tab === k)); }
}
for (const [id, k] of [['#tab-new', 'new'], ['#tab-base', 'base']]) $(id).addEventListener('click', () => { tab = k; places = []; updTabs(); reload(); saveUi(); });
$('#wider-btn').onclick = () => { const f = $('#f-fresh'); f.value = '1'; f.dispatchEvent(new Event('change')); };
for (const id of ['#f-site', '#f-status', '#f-chain', '#f-city', '#f-sort', '#f-contact', '#f-hidden', '#f-cat', '#f-fresh']) {
  $(id).addEventListener('change', () => { places = []; reload(); saveUi(); });
}
$('#f-text').addEventListener('input', () => { clearTimeout(textTimer); textTimer = setTimeout(() => { places = []; reload(); }, 300); });
$('#city').addEventListener('change', saveUi);
$('#my-name').addEventListener('change', (e) => act(async () => { await api('/api/settings', { my_name: e.target.value }); toast('Сохранено'); }));
$('#offer').addEventListener('change', (e) => act(async () => { await api('/api/settings', { offer: e.target.value }); toast('Сохранено'); }));
$('#lang').addEventListener('change', (e) => act(async () => { await api('/api/settings', { lang: e.target.value }); toast('Язык сообщений сохранён'); }));
$('#close-btn').addEventListener('click', () => $('#draft-dlg').close());
$('#sent-btn').addEventListener('click', () => {
  if (!draftPlace) return;
  moveTo(draftPlace, 'written');
  toast('«' + draftPlace.name + '» — отмечено «Написал»');
  $('#draft-dlg').close();
});
$('#copy-btn').addEventListener('click', async () => {
  const t = $('#draft-text');
  try { await navigator.clipboard.writeText(t.value); $('#copy-msg').textContent = 'Скопировано'; toast('Скопировано'); }
  catch (e) { t.select(); $('#copy-msg').textContent = 'Нажмите Ctrl+C, чтобы скопировать'; }
});
tick();
</script>
<script>
// ---------- оформление: фон-сетка, прелоадер, появление, счётчики ----------
(() => {
  const RM = matchMedia('(prefers-reduced-motion: reduce)').matches;
  const FINE = matchMedia('(hover: hover) and (pointer: fine)').matches;
  const clamp = (v, a, b) => Math.max(a, Math.min(b, v));

  // Живая сетка: высокие клетки, яркость от медленного шума. Пока Zorko работает,
  // по сетке ходит луч радара, а у курсора клетки подсвечиваются.
  const cv = document.getElementById('bg'), cx = cv.getContext('2d', { alpha: false });
  let W = 0, H = 0, DPR = 1, mx = -9999, my = -9999, sx = -9999, sy = -9999, last = 0, t0 = performance.now();
  const CW = 7, CH = 22, GAP = 2;
  function size() {
    DPR = Math.min(innerWidth < 760 ? 1 : 1.5, window.devicePixelRatio || 1);  // на телефоне фон в обычном разрешении
    W = innerWidth; H = innerHeight;
    cv.width = Math.round(W * DPR); cv.height = Math.round(H * DPR);
    cx.setTransform(DPR, 0, 0, DPR, 0, 0);
    if (typeof themeResize === 'function' && THEME !== 'grid') themeResize();
  }
  function hash(i, j) {
    let h = (i * 374761393 + j * 668265263) | 0;
    h = Math.imul(h ^ (h >>> 13), 1274126177);
    return ((h ^ (h >>> 16)) >>> 0) / 4294967295;
  }
  function noise(x, y) {
    const ix = Math.floor(x), iy = Math.floor(y), fx = x - ix, fy = y - iy;
    const u = fx * fx * (3 - 2 * fx), v = fy * fy * (3 - 2 * fy);
    const a = hash(ix, iy), b = hash(ix + 1, iy), c = hash(ix, iy + 1), d = hash(ix + 1, iy + 1);
    return a + (b - a) * u + (c - a) * v + (a - b - c + d) * u * v;
  }
  function frame(now) {
    if (!RM) requestAnimationFrame(frame);
    // Пока человек листает — фон почти не трогаем, вся сила уходит на прокрутку.
    // Под списком фон закрыт вуалью, там хватает 15 кадров.
    const deep = scrollY > innerHeight * 1.1, scrolling = now - scrollAt < 200;
    const gap = scrolling ? (deep ? 1e9 : 50) : deep ? 66 : THEME === 'grid' ? 33 : 16;
    if (document.hidden || now - last < gap - 1) return;
    if (THEME !== 'grid') { last = now; drawTheme(now); return; }
    last = now;
    const busy = document.body.classList.contains('busy');
    const t = (now - t0) / 1000 * (busy ? 2.2 : 1);
    sx += (mx - sx) * .12; sy += (my - sy) * .12;
    cx.fillStyle = '#030303'; cx.fillRect(0, 0, W, H);
    const cols = Math.ceil(W / (CW + GAP)), rows = Math.ceil(H / (CH + GAP));
    const sweep = busy ? ((t * .09) % 1.3 - .15) * W : -1e9;
    const hot = [];
    cx.fillStyle = '#fff';
    for (let j = 0; j < rows; j++) {
      const y = j * (CH + GAP);
      for (let i = 0; i < cols; i++) {
        const x = i * (CW + GAP);
        let n = noise(i * .055 + t * .05, j * .16 - t * .035) * .7 + noise(i * .14 - t * .08, j * .4 + t * .03) * .3;
        let v = clamp((n - .38) / .5, 0, 1); v = v * v * .42 + .035;
        v *= .55 + .45 * (x / W); // справа светлее, слева спокойнее — там текст
        const dx = x - sx, dy = (y - sy) * .7, d2 = dx * dx + dy * dy;
        if (d2 < 90000) v += Math.exp(-d2 / 14000) * .32;
        if (busy) { const ds = x - sweep; if (ds < 0 && ds > -260) v += Math.exp(ds / 70) * .3; }
        if (v > .3) hot.push(x, y, v);
        cx.globalAlpha = Math.min(.85, v);
        cx.fillRect(x, y, CW, CH);
      }
    }
    // самые яркие клетки слегка краснеют — акцент Zorko
    cx.fillStyle = '#ff4a4a';
    for (let k = 0; k < hot.length; k += 3) {
      cx.globalAlpha = Math.min(.5, (hot[k + 2] - .3) * 1.6);
      cx.fillRect(hot[k], hot[k + 1], CW, CH);
    }
    cx.globalAlpha = 1;
  }
  // ---------- оформление на выбор: сетка, гроза, сакура ----------
  let scrollAt = 0;
  addEventListener('scroll', () => { scrollAt = performance.now(); }, { passive: true });
  let THEME = 'grid';
  try { THEME = localStorage.getItem('zorko-theme') || 'grid'; } catch (e) {}
  if (!['grid', 'storm', 'sakura', 'matrix', 'mono'].includes(THEME)) THEME = 'grid';
  let px = -9999, py = -9999, ppx = -9999, ppy = -9999, pAt = 0, lastT = 0;
  const onPtr = (e) => { px = e.clientX; py = e.clientY; pAt = performance.now(); };
  addEventListener('pointermove', onPtr, { passive: true });
  addEventListener('pointerdown', onPtr, { passive: true });
  const rnd = (a, b) => a + Math.random() * (b - a);
  function pnoise(x, y, P) {  // шум, повторяющийся по горизонтали через P клеток — туман без шва
    const ix = Math.floor(x), iy = Math.floor(y), fx = x - ix, fy = y - iy;
    const u = fx * fx * (3 - 2 * fx), v = fy * fy * (3 - 2 * fy), w = (i) => ((i % P) + P) % P;
    const a = hash(w(ix), iy), b = hash(w(ix + 1), iy), c = hash(w(ix), iy + 1), d = hash(w(ix + 1), iy + 1);
    return a + (b - a) * u + (c - a) * v + (a - b - c + d) * u * v;
  }

  // Гроза: ливень, молнии, туман, который расходится под курсором или пальцем.
  let skyS = null, skyH = 0, skyK = null, glowK = null, skyKW = '';
  let drops = [], bolt = null, flash = 0, nextBolt = 0, fogTex = null, fogCv = null, fogCx = null, clr = null, clrCx = null;
  const FS = 6;  // туман считаем в 6 раз мельче экрана — это быстро и всё равно мягко
  function newDrop(anywhere) {
    const z = Math.random();
    return { x: rnd(-120, W + 40), y: anywhere ? rnd(-H, H) : rnd(-160, -20), z, l: 9 + z * 24, v: 560 + z * 760 };
  }
  function makeRain() { drops = Array.from({ length: Math.round(Math.min(560, W * H / 2400)) }, () => newDrop(true)); }
  function makeFog() {
    if (!fogTex) {
      const tw = 160, th = 90, g = (fogTex = document.createElement('canvas')).getContext('2d');
      fogTex.width = tw; fogTex.height = th;
      const img = g.createImageData(tw, th);
      for (let y = 0; y < th; y++) for (let x = 0; x < tw; x++) {
        const n = pnoise(x / 20, y / 20, 8) * .6 + pnoise(x / 8, y / 8, 20) * .3 + pnoise(x / 4, y / 4, 40) * .1;
        const a = clamp((n - .28) / .55, 0, 1), k = (y * tw + x) * 4;
        img.data[k] = 196; img.data[k + 1] = 206; img.data[k + 2] = 222; img.data[k + 3] = a * a * 255;
      }
      g.putImageData(img, 0, 0);
    }
    const fw = Math.ceil(W / FS), fh = Math.ceil(H / FS);
    if (!fogCv) { fogCv = document.createElement('canvas'); fogCx = fogCv.getContext('2d'); clr = document.createElement('canvas'); clrCx = clr.getContext('2d'); }
    if (fogCv.width !== fw || fogCv.height !== fh) { fogCv.width = clr.width = fw; fogCv.height = clr.height = fh; }
  }
  function makeBolt() {
    const pts = [], branches = [];
    let x = rnd(W * .25, W * .95), y = -10;
    const end = rnd(H * .45, H * .85);
    pts.push([x, y]);
    while (y < end) {
      y += rnd(14, 38); x += rnd(-34, 34); pts.push([x, y]);
      if (Math.random() < .12 && branches.length < 4) {
        const b = [[x, y]]; let bx = x, by = y, dir = Math.random() < .5 ? -1 : 1;
        for (let k = 0, n = 3 + (Math.random() * 6 | 0); k < n; k++) { by += rnd(12, 30); bx += dir * rnd(6, 30); b.push([bx, by]); }
        branches.push(b);
      }
    }
    return { pts, branches, at: performance.now() };
  }
  function strokePath(pts) { cx.beginPath(); cx.moveTo(pts[0][0], pts[0][1]); for (let i = 1; i < pts.length; i++) cx.lineTo(pts[i][0], pts[i][1]); cx.stroke(); }
  function drawStorm(now, dt) {
    const busy = document.body.classList.contains('busy');
    // небо
    if (!skyS || skyH !== H) { skyS = cx.createLinearGradient(0, 0, 0, H); skyS.addColorStop(0, '#04060b'); skyS.addColorStop(1, '#0b111b'); skyH = H; skyK = null; }
    cx.globalAlpha = 1; cx.fillStyle = skyS; cx.fillRect(0, 0, W, H);
    // молния: вспышка неба + ветвистый разряд (если человек не просил убрать анимации)
    if (!RM) {
      if (!nextBolt) nextBolt = now + rnd(2500, 6000);
      if (now > nextBolt) { bolt = makeBolt(); flash = 1; nextBolt = now + rnd(6000, 15000); thunder(); }
      if (bolt && now - bolt.at > 110 && now - bolt.at < 140) flash = Math.max(flash, .65);  // второй, слабый проблеск
    }
    if (flash > 0) {
      cx.fillStyle = 'rgba(175,195,255,' + (flash * .22) + ')'; cx.fillRect(0, 0, W, H);
      flash = Math.max(0, flash - dt * 2.6);
    }
    if (bolt && now - bolt.at < 260) {
      const a = 1 - (now - bolt.at) / 260;
      cx.lineCap = 'round'; cx.lineJoin = 'round';
      cx.strokeStyle = 'rgba(150,180,255,' + (a * .35) + ')'; cx.lineWidth = 7; strokePath(bolt.pts);
      cx.lineWidth = 3; bolt.branches.forEach(strokePath);
      cx.strokeStyle = 'rgba(240,246,255,' + a + ')'; cx.lineWidth = 1.6; strokePath(bolt.pts);
      cx.lineWidth = .8; bolt.branches.forEach(strokePath);
    }
    // дождь
    const wind = -.2, sp = busy ? 1.25 : 1;
    cx.lineCap = 'butt';
    for (let layer = 0; layer < 3; layer++) {  // три слоя глубины — три мазка кистью на весь дождь
      const z = (layer + .5) / 3;
      cx.strokeStyle = 'rgba(175,195,225,' + (.12 + z * .38 + flash * .3) + ')';
      cx.lineWidth = .6 + z * .9;
      cx.beginPath();
      for (const d of drops) {
        if ((d.z * 3 | 0) !== layer) continue;
        d.y += d.v * dt * sp; d.x += d.v * dt * sp * wind;
        if (d.y - d.l > H || d.x < -140) Object.assign(d, newDrop(false));
        cx.moveTo(d.x, d.y); cx.lineTo(d.x - d.l * wind, d.y - d.l);
      }
      cx.stroke();
    }
    // туман: медленно плывёт; где прошёл курсор или палец — расходится и потом снова затягивается
    const fw = fogCv.width, fh = fogCv.height;
    clrCx.globalCompositeOperation = 'destination-out';
    clrCx.fillStyle = 'rgba(0,0,0,' + Math.min(1, dt * .22) + ')'; clrCx.fillRect(0, 0, fw, fh);
    clrCx.globalCompositeOperation = 'source-over';
    if (now - pAt < 160) {
      const steps = ppx < -999 ? 1 : Math.max(1, Math.ceil(Math.hypot(px - ppx, py - ppy) / 18));
      for (let k = 1; k <= steps; k++) {
        const qx = (ppx < -999 ? px : ppx + (px - ppx) * k / steps) / FS, qy = (ppy < -999 ? py : ppy + (py - ppy) * k / steps) / FS;
        const r = 150 / FS, g = clrCx.createRadialGradient(qx, qy, 0, qx, qy, r);
        g.addColorStop(0, 'rgba(0,0,0,.55)'); g.addColorStop(1, 'rgba(0,0,0,0)');
        clrCx.fillStyle = g; clrCx.fillRect(qx - r, qy - r, r * 2, r * 2);
      }
      ppx = px; ppy = py;
    } else { ppx = ppy = -9999; }
    fogCx.globalCompositeOperation = 'source-over'; fogCx.clearRect(0, 0, fw, fh);
    const t = now / 1000, o1 = (t * 2.2) % fw, o2 = (t * 1.1) % fw;
    fogCx.globalAlpha = 1; fogCx.drawImage(fogTex, -o1, 0, fw, fh); fogCx.drawImage(fogTex, fw - o1, 0, fw, fh);
    fogCx.globalAlpha = .55; fogCx.drawImage(fogTex, o2 - fw, fh * .25, fw, fh * .9); fogCx.drawImage(fogTex, o2, fh * .25, fw, fh * .9);
    fogCx.globalAlpha = 1; fogCx.globalCompositeOperation = 'destination-out'; fogCx.drawImage(clr, 0, 0);
    cx.globalAlpha = .5 + flash * .25; cx.drawImage(fogCv, 0, 0, W, H); cx.globalAlpha = 1;
  }

  // Звук дождя: шум, собранный прямо в браузере (без файлов). Тихий, выключается кнопкой.
  let AC = null, rainGain = null, brownBuf = null, vol = .3;
  try {
    const v = localStorage.getItem('zorko-vol');
    vol = v !== null ? clamp(+v || 0, 0, 1) : (localStorage.getItem('zorko-sound') === 'off' ? 0 : .3);
  } catch (e) {}
  const loud = () => vol * vol;  // ухо слышит громкость не линейно: так ползунок ощущается ровнее
  function noiseBuf(kind) {
    const len = AC.sampleRate * 4, b = AC.createBuffer(1, len, AC.sampleRate), d = b.getChannelData(0);
    let last = 0, b0 = 0, b1 = 0, b2 = 0, b3 = 0, b4 = 0, b5 = 0, b6 = 0;
    for (let i = 0; i < len; i++) {
      const w = Math.random() * 2 - 1;
      if (kind === 'brown') { last = (last + .02 * w) / 1.02; d[i] = last * 3.5; continue; }
      // розовый шум: мягче белого, без резкого шипения
      b0 = .99886 * b0 + w * .0555179; b1 = .99332 * b1 + w * .0750759; b2 = .969 * b2 + w * .153852;
      b3 = .8665 * b3 + w * .3104856; b4 = .55 * b4 + w * .5329522; b5 = -.7616 * b5 - w * .016898;
      d[i] = (b0 + b1 + b2 + b3 + b4 + b5 + b6 + w * .5362) * .11; b6 = w * .115926;
    }
    return b;
  }
  // Настоящий дождь — это не ровный шум, а тысячи отдельных капель: короткие щелчки
  // ударов, иногда «буль» капли о воду, и всё это разбросано по левому и правому уху.
  // Собираем такой дождь один раз в стерео-запись на несколько секунд и крутим по кругу.
  function rainBuf(sec, rate, seedShift) {
    const sr = AC.sampleRate, len = Math.floor(sr * sec), b = AC.createBuffer(2, len, sr);
    const ch = [b.getChannelData(0), b.getChannelData(1)];
    for (const d of ch) {  // тихая «подложка» — розовый шум, у каждого уха свой
      let b0 = 0, b1 = 0, b2 = 0, b3 = 0, b4 = 0, b5 = 0, b6 = 0;
      for (let i = 0; i < len; i++) {
        const w = Math.random() * 2 - 1;
        b0 = .99886 * b0 + w * .0555179; b1 = .99332 * b1 + w * .0750759; b2 = .969 * b2 + w * .153852;
        b3 = .8665 * b3 + w * .3104856; b4 = .55 * b4 + w * .5329522; b5 = -.7616 * b5 - w * .016898;
        d[i] = (b0 + b1 + b2 + b3 + b4 + b5 + b6 + w * .5362) * .03; b6 = w * .115926;
      }
    }
    const L = ch[0], R = ch[1], n = Math.floor(sec * rate);
    for (let k = 0; k < n; k++) {
      const t0 = Math.floor(Math.random() * len), pan = Math.random();
      const amp = Math.pow(Math.random(), 2.6) * .8 + .015;  // много тихих далёких капель и редкие близкие
      const gl = Math.sqrt(1 - pan) * amp, gr = Math.sqrt(pan) * amp;
      if (Math.random() < .86) {
        // удар капли: очень короткий щелчок с мгновенным затуханием
        const tau = sr * rnd(.00025, .0018), m = Math.ceil(tau * 6);
        let prev = 0, lp = 0;
        const bright = rnd(.35, .8);
        for (let i = 0; i < m; i++) {
          const w = Math.random() * 2 - 1, hp = w - prev; prev = w;
          lp += (hp - lp) * bright;
          const v = lp * Math.exp(-i / tau) * .55, j = (t0 + i) % len;
          L[j] += v * gl; R[j] += v * gr;
        }
      } else {
        // капля в лужу: тон, который чуть поднимается вверх и гаснет за несколько миллисекунд
        const f0 = rnd(900, 3800), tau = sr * rnd(.0025, .009), m = Math.ceil(tau * 5), up = rnd(8000, 30000);
        let ph = 0;
        for (let i = 0; i < m; i++) {
          ph += 6.2832 * (f0 + up * i / sr) / sr;
          const v = Math.sin(ph) * Math.exp(-i / tau) * .16 * (1 - Math.exp(-i / 12)), j = (t0 + i) % len;
          L[j] += v * gl; R[j] += v * gr;
        }
      }
    }
    return b;
  }
  function audioInit() {
    if (AC) return;
    const C = window.AudioContext || window.webkitAudioContext; if (!C) return;
    AC = new C(); rainGain = AC.createGain(); rainGain.gain.value = 0; rainGain.connect(AC.destination);
    brownBuf = noiseBuf('brown');
    // общий «тон» дождя: убираем самый низ и самые резкие верха
    const hp = AC.createBiquadFilter(); hp.type = 'highpass'; hp.frequency.value = 140;
    const lp = AC.createBiquadFilter(); lp.type = 'lowpass'; lp.frequency.value = 7500; lp.Q.value = .5;
    hp.connect(lp); lp.connect(rainGain);
    // два слоя капель разной длины: вместе они повторяются очень нескоро
    for (const [sec, rate, gain, speed] of [[9.3, 420, .9, 1], [12.7, 260, .65, .94]]) {
      const src = AC.createBufferSource(); src.buffer = rainBuf(sec, rate); src.loop = true; src.playbackRate.value = speed;
      const g = AC.createGain(); g.gain.value = gain;
      src.connect(g); g.connect(hp); src.start(0, rnd(0, sec));
    }
    // далёкий низкий гул ливня, совсем тихо
    const body = AC.createBufferSource(); body.buffer = brownBuf; body.loop = true;
    const lp2 = AC.createBiquadFilter(); lp2.type = 'lowpass'; lp2.frequency.value = 380;
    const g2 = AC.createGain(); g2.gain.value = .22;
    body.connect(lp2); lp2.connect(g2); g2.connect(rainGain); body.start();
  }
  function audioSync() {
    const want = THEME === 'storm' && vol > 0 && !document.hidden;
    if (want) audioInit();
    if (!AC) return;
    if (want && AC.state === 'suspended') AC.resume().catch(() => {});
    rainGain.gain.setTargetAtTime(want ? .32 * loud() : 0, AC.currentTime, .5);
  }
  function thunder() {
    if (!AC || THEME !== 'storm' || !vol || AC.state !== 'running') return;
    const at = AC.currentTime + rnd(.5, 1.8);
    const src = AC.createBufferSource(); src.buffer = brownBuf;
    const lp = AC.createBiquadFilter(); lp.type = 'lowpass'; lp.frequency.value = 120;
    const g = AC.createGain(); g.gain.setValueAtTime(0, at);
    g.gain.linearRampToValueAtTime(.1 * loud() + .0001, at + .6); g.gain.exponentialRampToValueAtTime(.0001, at + 4);
    src.connect(lp); lp.connect(g); g.connect(AC.destination);
    src.start(at, rnd(0, 2)); src.stop(at + 4.1);
  }
  addEventListener('pointerdown', audioSync, { passive: true });  // браузер разрешает звук только после касания
  addEventListener('keydown', audioSync);
  document.addEventListener('visibilitychange', audioSync);

  // Сакура: бело-розовые лепестки кружатся и падают, от курсора разлетаются.
  let petals = [], bokeh = [];
  const PINK = ['#ffffff', '#fff1f5', '#ffe0ea', '#ffcadb', '#ffb3cb', '#ff9fbe'];
  function newPetal(anywhere) {
    const z = Math.random();
    return { x: rnd(-40, W + 40), y: anywhere ? rnd(-H * .1, H) : rnd(-60, -15), z, s: 5 + z * 9,
      vx: rnd(14, 38), vy: 26 + z * 46, rot: rnd(0, 6.28), vr: rnd(-1.6, 1.6), flip: rnd(0, 6.28), vf: rnd(1.2, 3.2),
      sw: rnd(0, 6.28), c: PINK[(Math.random() * PINK.length) | 0], ex: 0, ey: 0 };
  }
  function makeSakura() {
    petals = Array.from({ length: Math.round(Math.min(90, W * H / 15000)) }, () => newPetal(true));
    bokeh = Array.from({ length: 9 }, () => ({ x: rnd(0, W), y: rnd(0, H), r: rnd(40, 140), v: rnd(4, 12), a: rnd(.025, .06) }));
  }
  function drawSakura(now, dt) {
    if (!skyK || skyKW !== W + 'x' + H) {
      skyK = cx.createLinearGradient(0, 0, 0, H); skyK.addColorStop(0, '#0a0610'); skyK.addColorStop(1, '#130a12');
      glowK = cx.createRadialGradient(W * .85, H * .05, 0, W * .85, H * .05, Math.max(W, H) * .7);
      glowK.addColorStop(0, 'rgba(255,150,190,.13)'); glowK.addColorStop(1, 'rgba(255,150,190,0)');
      skyKW = W + 'x' + H;
    }
    cx.globalAlpha = 1; cx.fillStyle = skyK; cx.fillRect(0, 0, W, H);
    cx.fillStyle = glowK; cx.fillRect(0, 0, W, H);
    for (const b of bokeh) {
      b.y -= b.v * dt; if (b.y < -b.r) { b.y = H + b.r; b.x = rnd(0, W); }
      const g = cx.createRadialGradient(b.x, b.y, 0, b.x, b.y, b.r);
      g.addColorStop(0, 'rgba(255,190,215,' + b.a + ')'); g.addColorStop(1, 'rgba(255,190,215,0)');
      cx.fillStyle = g; cx.fillRect(b.x - b.r, b.y - b.r, b.r * 2, b.r * 2);
    }
    const near = now - pAt < 1500;
    for (const q of petals) {
      q.sw += dt * 1.3; q.rot += q.vr * dt; q.flip += q.vf * dt;
      if (near) {
        const dx = q.x - px, dy = q.y - py, d2 = dx * dx + dy * dy;
        if (d2 < 16000) { const d = Math.sqrt(d2) || 1, f = (1 - d / 126) * 900 * dt; q.ex += dx / d * f; q.ey += dy / d * f; }
      }
      q.ex *= Math.pow(.15, dt); q.ey *= Math.pow(.15, dt);
      q.x += (q.vx + Math.sin(q.sw) * 30 + q.ex) * dt; q.y += (q.vy + q.ey) * dt;
      if (q.y > H + 30 || q.x > W + 60) Object.assign(q, newPetal(false), q.x > W + 60 ? { x: rnd(-60, W * .6) } : {});
      const s = q.s, sx2 = Math.cos(q.flip);
      const sc = Math.abs(sx2) * .8 + .2, co = Math.cos(q.rot), si = Math.sin(q.rot);
      cx.setTransform(DPR * co * sc, DPR * si * sc, -DPR * si, DPR * co, DPR * q.x, DPR * q.y);
      cx.globalAlpha = .55 + q.z * .4;
      cx.fillStyle = q.c;
      cx.beginPath();
      cx.moveTo(0, s);
      cx.bezierCurveTo(s * .95, s * .35, s * .75, -s * .75, s * .28, -s);
      cx.lineTo(0, -s * .72);
      cx.lineTo(-s * .28, -s);
      cx.bezierCurveTo(-s * .75, -s * .75, -s * .95, s * .35, 0, s);
      cx.fill();
      cx.globalAlpha *= .35; cx.fillStyle = '#ff8fb3';
      cx.beginPath(); cx.ellipse(0, s * .55, s * .16, s * .38, 0, 0, 6.28); cx.fill();
    }
    cx.setTransform(DPR, 0, 0, DPR, 0, 0);
    {
    }
    cx.globalAlpha = 1;
  }

  // Матрица: зелёный цифровой дождь. След не перерисовываем — каждый кадр слегка
  // затемняем экран и дописываем только новые символы, поэтому это почти бесплатно.
  let mCols = [], mFont = 16, mCleared = false;
  const MGLYPH = 'アイウエオカキクケコサシスセソタチツテトナニヌネノハヒフヘホマミムメモヤユヨラリルレロワン0123456789ZORKO:.=*+<>¦';
  const glyph = () => MGLYPH[(Math.random() * MGLYPH.length) | 0];
  function newCol(anywhere) { return { y: anywhere ? rnd(-H / mFont, H / mFont) : rnd(-30, -1), v: rnd(7, 20), head: '' }; }
  function makeMatrix() {
    mFont = W < 760 ? 14 : 16;
    mCols = Array.from({ length: Math.ceil(W / mFont) }, () => newCol(true));
    mCleared = false;
  }
  function drawMatrix(now, dt) {
    if (!mCleared) { cx.globalAlpha = 1; cx.fillStyle = '#000'; cx.fillRect(0, 0, W, H); mCleared = true; }
    cx.globalAlpha = 1;
    cx.fillStyle = 'rgba(0,0,0,' + Math.min(1, dt * 3.2) + ')';  // хвосты гаснут примерно за секунду
    cx.fillRect(0, 0, W, H);
    cx.font = mFont + 'px "MS Gothic","Yu Gothic","Hiragino Kaku Gothic Pro",ui-monospace,monospace';
    cx.textBaseline = 'top';
    const busy = document.body.classList.contains('busy') ? 1.4 : 1, near = now - pAt < 1200;
    for (let i = 0; i < mCols.length; i++) {
      const c = mCols[i], x = i * mFont;
      const boost = near && Math.abs(x - px) < 110 ? 2.3 : 1;  // у курсора поток ускоряется
      const from = Math.floor(c.y);
      c.y += c.v * dt * busy * boost;
      const to = Math.floor(c.y);
      for (let k = from; k < to; k++) {
        const yy = k * mFont;
        if (yy < -mFont || yy > H) continue;
        cx.fillStyle = '#000'; cx.fillRect(x, yy, mFont, mFont);  // бывшая голова становится зелёной
        cx.fillStyle = 'rgba(70,255,140,.85)'; cx.fillText(c.head || glyph(), x, yy);
      }
      if (to !== from) {
        const yy = to * mFont;
        c.head = glyph();
        if (yy >= -mFont && yy <= H) { cx.fillStyle = '#e8ffef'; cx.fillText(c.head, x, yy); }
      }
      if (to * mFont > H + rnd(0, H * .5)) Object.assign(mCols[i], newCol(false));
    }
    // редкое мерцание: случайные символы на экране меняются
    cx.fillStyle = 'rgba(60,220,120,.55)';
    for (let k = 0; k < 4; k++) {
      const i = (Math.random() * mCols.length) | 0, yy = ((Math.random() * H / mFont) | 0) * mFont;
      cx.fillText(glyph(), i * mFont, yy);
    }
  }

  // Монохром: «жидкий металл». Полноэкранный шейдер: поверхность из закрученного шума
  // отражает студийный свет — получается чёрный хром с белыми бликами. Курсор продавливает
  // поверхность и пускает круги, клик — большую волну, прокрутка — течение вслед за страницей.
  const MONO_VS = 'attribute vec2 p; void main() { gl_Position = vec4(p, 0., 1.); }';
  const MONO_FS = `
precision highp float;
uniform vec2 uRes, uM; uniform float uT, uScroll, uFade, uK; uniform vec4 uRP[16];
float h21(vec2 p) { p = fract(p * vec2(123.34, 456.21)); p += dot(p, p + 45.32); return fract(p.x * p.y); }
float n2(vec2 p) {
  vec2 i = floor(p), f = fract(p), u = f * f * (3. - 2. * f);
  return mix(mix(h21(i), h21(i + vec2(1., 0.)), u.x), mix(h21(i + vec2(0., 1.)), h21(i + vec2(1., 1.)), u.x), u.y);
}
float fbm(vec2 p) {
  float s = 0., a = .5; mat2 m = mat2(1.6, 1.2, -1.2, 1.6);
  for (int i = 0; i < 3; i++) { s += a * n2(p); p = m * p; a *= .42; }
  return s;
}
float height(vec2 p) {
  float t = uT * .02;  // медленно: жидкость должна течь, а не дрожать
  vec2 q = vec2(fbm(p + vec2(0., t)), fbm(p + vec2(5.2, 1.3) - t));
  vec2 r = vec2(fbm(p + 1.7 * q + vec2(1.7, 9.2) + t * .7), fbm(p + 1.7 * q + vec2(8.3, 2.8) - t * .6));
  float h = fbm(p * .9 + 1.5 * r);
  // круги как от капли в ртуть: пакет из нескольких колец разбегается, растягивается,
  // становится ниже с расстоянием и плавно гаснет
  for (int i = 0; i < 16; i++) {
    vec4 R = uRP[i]; float age = uT - R.z;
    if (R.w > 0. && age > 0. && age < 6.) {
      float d = length(p - R.xy), front = age * .32, x = d - front;
      float wl = 18. / (1. + age * .6);                       // волны со временем длиннее
      float pack = exp(-x * x * (14. / (1. + age * 1.5)));     // и пакет шире
      float grow = smoothstep(0., .12, age);                   // волна рождается, а не появляется
      h += R.w * .1 * grow * sin(x * wl * 3.) * pack * exp(-age * .55) / (1. + d * 3.);
    }
  }
  float dm = length(p - uM);
  h -= .17 * exp(-dm * dm * 10.);
  return h;
}
float env(vec3 r) {
  float top = smoothstep(.45, .95, r.y);
  float s1 = smoothstep(.16, .0, abs(r.x * .85 + r.y * .4 - .3));
  float s2 = smoothstep(.10, .0, abs(r.x * .45 - r.y * .9 + .5)) * .6;
  float rim = smoothstep(.75, 1., abs(r.x)) * .35;
  return .03 + top * 1.1 + s1 * .95 + s2 + rim;
}
void main() {
  vec2 uv = gl_FragCoord.xy / uRes; float asp = uRes.x / uRes.y;
  vec2 p = (uv - .5) * vec2(asp, 1.) * 1.15 + vec2(0., uScroll);
  float e = 2.6 / uRes.y;
  float h = height(p), hx = height(p + vec2(e, 0.)), hy = height(p + vec2(0., e));
  vec3 n = normalize(vec3((h - hx) / e * uK, (h - hy) / e * uK, 1.));
  vec3 r = reflect(vec3(0., 0., -1.), n);
  float fres = pow(1. - n.z, 2.);
  float c = env(r) * (.6 + .6 * fres) + fres * .15;
  c *= .6 + .8 * smoothstep(.15, .85, h);
  float vig = smoothstep(1.5, .3, length((uv - .5) * vec2(asp, 1.)));
  c *= mix(.35, 1., vig) * uFade;
  c = pow(clamp(c, 0., 1.4), 1.2);
  gl_FragColor = vec4(vec3(c), 1.);
}`;
  let gl = null, glc = null, glProg = null, glU = {}, glFail = false, glScale = .6;
  let mScroll = 0, mx2 = 0, my2 = -3, fadeNow = 1, rp = new Float32Array(64), rpI = 0, rpLast = 0, rpX = -9, rpY = -9;
  function monoSize() {
    if (!gl) return;
    glScale = W < 760 ? .42 : .6;  // жидкость гладкая — считаем в меньшем разрешении, браузер растянет
    glc.width = Math.round(W * glScale); glc.height = Math.round(H * glScale);
    gl.viewport(0, 0, glc.width, glc.height);
  }
  function monoInit() {
    if (gl || glFail) { monoSize(); return; }
    try {
      glc = document.createElement('canvas'); glc.id = 'gl'; glc.setAttribute('aria-hidden', 'true');
      document.body.prepend(glc);
      gl = glc.getContext('webgl', { antialias: false, alpha: false, depth: false });
      if (!gl) throw new Error('no webgl');
      const sh = (type, src) => {
        const o = gl.createShader(type); gl.shaderSource(o, src); gl.compileShader(o);
        if (!gl.getShaderParameter(o, gl.COMPILE_STATUS)) throw new Error(gl.getShaderInfoLog(o));
        return o;
      };
      glProg = gl.createProgram();
      gl.attachShader(glProg, sh(gl.VERTEX_SHADER, MONO_VS)); gl.attachShader(glProg, sh(gl.FRAGMENT_SHADER, MONO_FS));
      gl.linkProgram(glProg); gl.useProgram(glProg);
      for (const n of ['uRes', 'uM', 'uT', 'uScroll', 'uFade', 'uK', 'uRP']) glU[n] = gl.getUniformLocation(glProg, n);
      const buf = gl.createBuffer(); gl.bindBuffer(gl.ARRAY_BUFFER, buf);
      gl.bufferData(gl.ARRAY_BUFFER, new Float32Array([-1, -1, 3, -1, -1, 3]), gl.STATIC_DRAW);
      const loc = gl.getAttribLocation(glProg, 'p'); gl.enableVertexAttribArray(loc); gl.vertexAttribPointer(loc, 2, gl.FLOAT, false, 0, 0);
      monoSize();
    } catch (e) {
      console.warn('zorko mono:', e && e.message);
      glFail = true; if (glc) glc.remove(); glc = null; gl = null;  // без WebGL — просто чёрный фон
    }
  }
  function surf(x, y) {  // экранная точка -> координата на поверхности жидкости
    const asp = W / H;
    return [(x / W - .5) * asp * 1.15, (.5 - y / H) * 1.15 + mScroll];
  }
  function ripple(x, y, power) {
    const q = surf(x, y), k = (rpI++ % 16) * 4;
    rp[k] = q[0]; rp[k + 1] = q[1]; rp[k + 2] = performance.now() / 1000; rp[k + 3] = power;
  }
  addEventListener('pointermove', (e) => {
    if (THEME !== 'mono') return;
    const now = performance.now();
    if (now - rpLast > 130 && Math.hypot(e.clientX - rpX, e.clientY - rpY) > 40) {  // след ряби за курсором
      rpLast = now; rpX = e.clientX; rpY = e.clientY; ripple(e.clientX, e.clientY, .6);
    }
  }, { passive: true });
  addEventListener('pointerdown', (e) => { if (THEME === 'mono') ripple(e.clientX, e.clientY, 2); }, { passive: true });
  function drawMono(now) {
    if (!gl) { cx.globalAlpha = 1; cx.fillStyle = '#000'; cx.fillRect(0, 0, W, H); return; }
    const deep = scrollY > innerHeight * 1.6;
    fadeNow += ((deep ? .5 : 1) - fadeNow) * .05;
    // всё сглаживаем: прокрутка и курсор догоняют цель плавно, без рывков
    mScroll += (scrollY / H * .25 - mScroll) * .06;
    const hasP = px > -999 && now - pAt < 4000, tgt = hasP ? surf(px, py) : [mx2, my2 - 3];
    mx2 += (tgt[0] - mx2) * .07; my2 += (tgt[1] - my2) * .07;
    const m = [mx2, my2];
    const busy = document.body.classList.contains('busy') ? 2.2 : 1;
    gl.useProgram(glProg);
    gl.uniform2f(glU.uRes, glc.width, glc.height);
    gl.uniform2f(glU.uM, m[0], m[1]);
    gl.uniform1f(glU.uT, now / 1000);
    gl.uniform1f(glU.uScroll, mScroll);
    gl.uniform1f(glU.uFade, fadeNow);
    gl.uniform1f(glU.uK, .4);
    gl.uniform4fv(glU.uRP, rp);
    gl.drawArrays(gl.TRIANGLES, 0, 3);
  }
  // курсор-инверсия: белый круг с mix-blend-mode: difference догоняет мышь
  let curEl = null, curX = -100, curY = -100;
  function monoCursor(on) {
    if (on && FINE && !RM && !curEl) {
      curEl = document.createElement('div'); curEl.id = 'cur'; curEl.setAttribute('aria-hidden', 'true');
      document.body.append(curEl); requestAnimationFrame(curLoop);
    }
    if (!on && curEl) { curEl.remove(); curEl = null; }
  }
  function curLoop() {
    if (!curEl) return;
    requestAnimationFrame(curLoop);
    curX += (px - curX) * .2; curY += (py - curY) * .2;
    curEl.style.transform = 'translate3d(' + curX + 'px,' + curY + 'px,0)';
  }
  document.addEventListener('pointerover', (e) => {
    if (curEl) curEl.classList.toggle('big', !!(e.target.closest && e.target.closest('a,button,select,input,textarea,label,summary,tr.pick,.mem')));
  }, { passive: true });

  function themeResize() {
    if (THEME === 'storm') { makeRain(); makeFog(); }
    if (THEME === 'sakura') makeSakura();
    if (THEME === 'matrix') makeMatrix();
    if (THEME === 'mono') monoInit();
  }
  function drawTheme(now) {
    const dt = Math.min(.05, lastT ? (now - lastT) / 1000 : .016); lastT = now;
    if (THEME === 'storm') drawStorm(now, dt); else if (THEME === 'matrix') drawMatrix(now, dt);
    else if (THEME === 'mono') drawMono(now); else drawSakura(now, dt);
  }
  function setTheme(v) {
    THEME = ['grid', 'storm', 'sakura', 'matrix', 'mono'].includes(v) ? v : 'grid';
    if (THEME === 'grid') document.documentElement.removeAttribute('data-theme');
    else document.documentElement.dataset.theme = THEME;
    try { localStorage.setItem('zorko-theme', THEME); } catch (e) {}
    const sel = document.getElementById('theme'), snd = document.getElementById('snd');
    if (sel) sel.value = THEME;
    const sw = document.getElementById('snd-wrap');
    if (sw) sw.hidden = THEME !== 'storm';
    if (THEME !== 'storm') openMix(false);
    lastT = 0; nextBolt = 0; flash = 0; bolt = null;
    monoCursor(THEME === 'mono');
    if (W) themeResize();
    audioSync();
    if (RM) requestAnimationFrame(frame);
  }
  // Микшер: кнопка с динамиком открывает ползунок громкости, 0 — тишина.
  let lastVol = vol || .3;
  function setVol(v) {
    vol = clamp(v, 0, 1);
    if (vol > 0) lastVol = vol;
    try { localStorage.setItem('zorko-vol', String(vol)); } catch (e) {}
    const b = document.getElementById('snd'), r = document.getElementById('vol'), n = document.getElementById('vol-n');
    b.classList.toggle('off', vol === 0);
    r.value = Math.round(vol * 100); r.style.setProperty('--v', Math.round(vol * 100) + '%');
    n.textContent = vol === 0 ? 'выкл' : Math.round(vol * 100) + '%';
    document.getElementById('mute').textContent = vol === 0 ? 'Включить' : 'Выключить';
    audioSync();
  }
  function openMix(on) {
    const m = document.getElementById('mix'), b = document.getElementById('snd');
    if (!m) return;
    m.hidden = !on; b.setAttribute('aria-expanded', String(on));
  }
  document.getElementById('theme').addEventListener('change', (e) => setTheme(e.target.value));
  document.getElementById('snd').addEventListener('click', (e) => { e.stopPropagation(); openMix(document.getElementById('mix').hidden); audioSync(); });
  document.getElementById('vol').addEventListener('input', (e) => setVol(e.target.value / 100));
  document.getElementById('mute').addEventListener('click', () => setVol(vol === 0 ? lastVol : 0));
  document.addEventListener('click', (e) => { if (!e.target.closest('#snd-wrap')) openMix(false); });
  document.addEventListener('keydown', (e) => { if (e.key === 'Escape') openMix(false); });
  setVol(vol);
  setTheme(THEME);

  try { size(); addEventListener('resize', size); requestAnimationFrame(frame); if (RM) frame(performance.now() + 99); } catch (e) {}
  if (FINE) addEventListener('pointermove', (e) => { mx = e.clientX; my = e.clientY; }, { passive: true });
  document.addEventListener('pointerleave', () => { mx = my = -9999; });

  // Прелоадер-счётчик: до 90 сам, до 100 — когда программа ответила.
  const pre = document.getElementById('pre'), num = pre.querySelector('.n');
  let p = 0, ready = false, done = false;
  const step = setInterval(() => {
    p = Math.min(ready ? 100 : 90, p + (ready ? 12 : 2 + Math.random() * 7));
    num.textContent = String(Math.floor(p)).padStart(3, '0');
    pre.style.setProperty('--p', p / 100);
    if (p >= 100 && !done) { done = true; clearInterval(step); setTimeout(open, 120); }
  }, RM ? 10 : 40);
  function open() {
    document.body.classList.add('ld');
    setTimeout(() => { document.querySelector('.hero h1').classList.add('in'); }, 250);
    setTimeout(() => { pre.hidden = true; }, 1300);
  }
  window.zorkoReady = () => { ready = true; };
  setTimeout(() => { ready = true; }, 2500); // если программа молчит, всё равно открываемся

  // Заголовок по словам.
  const h1 = document.querySelector('.hero h1');
  const parts = [];
  h1.childNodes.forEach((node) => {
    const cls = node.nodeType === 1 ? node.className : '';
    for (const w of node.textContent.split(/\s+/).filter(Boolean)) parts.push([w, cls]);
  });
  h1.replaceChildren();
  parts.forEach(([w, cls], k) => {
    const outer = document.createElement('span'); outer.className = 'wd';
    const inner = document.createElement('span'); inner.textContent = w;
    if (cls) inner.className = cls;
    inner.style.transitionDelay = (k * .07) + 's';
    outer.append(inner); h1.append(outer, ' ');
  });

  // Появление блоков при прокрутке.
  const io = new IntersectionObserver((list) => {
    for (const e of list) if (e.isIntersecting) { e.target.classList.add('in'); io.unobserve(e.target); }
  }, { rootMargin: '0px 0px -8% 0px' });
  document.querySelectorAll('[data-r]').forEach((n, k) => { n.style.setProperty('--dl', ((k % 4) * .06) + 's'); io.observe(n); });

  // Шапка темнеет при прокрутке, фон приглушается под таблицей.
  const head = document.querySelector('header'), veil = document.querySelector('.veil2');
  const onScroll = () => {
    head.classList.toggle('sc', scrollY > 40);
    veil.style.setProperty('--vs', clamp((scrollY - innerHeight * .35) / (innerHeight * .9), 0, 1) * .75);
  };
  addEventListener('scroll', onScroll, { passive: true }); onScroll();

  // Подсветка рамки панели у курсора и магнитные кнопки.
  if (FINE && !RM) {
    document.addEventListener('pointermove', (e) => {
      const pnl = e.target.closest && e.target.closest('.panel');
      if (!pnl) return;
      const r = pnl.getBoundingClientRect();
      pnl.style.setProperty('--mx', (e.clientX - r.left) + 'px'); pnl.style.setProperty('--my', (e.clientY - r.top) + 'px');
    }, { passive: true });
    document.querySelectorAll('.mag').forEach((b) => {
      b.addEventListener('pointermove', (e) => {
        if (b.disabled) return;
        const r = b.getBoundingClientRect();
        b.style.transform = `translate(${(e.clientX - r.left - r.width / 2) * .22}px,${(e.clientY - r.top - r.height / 2) * .3}px)`;
      });
      b.addEventListener('pointerleave', () => { b.style.transform = ''; });
    });
  }

  // Счётчики в плитках: плавно докручиваются до нового числа.
  const shown = {};
  function count(id, to) {
    const n = document.getElementById(id); if (!n) return;
    const from = shown[id] || 0; shown[id] = to;
    if (from === to) { n.textContent = to.toLocaleString('ru-RU'); return; }
    const t1 = performance.now(), dur = RM ? 1 : 1400;
    const go = (now) => {
      const k = clamp((now - t1) / dur, 0, 1), e = 1 - Math.pow(1 - k, 4);
      n.textContent = Math.round(from + (to - from) * e).toLocaleString('ru-RU');
      if (k < 1) requestAnimationFrame(go);
    };
    requestAnimationFrame(go);
  }
  window.setTiles = (st, job) => {
    const total = (st.none || 0) + (st.social || 0) + (st.site || 0) + (st.found || 0);
    count('t-total', total); count('t-none', st.none || 0); count('t-social', st.social || 0);
    count('t-found', st.found || 0); count('t-site', st.site || 0);
    document.body.classList.toggle('busy', !!(job && job.running));
    if (window.zorkoReady) window.zorkoReady();
  };

  // Вордмарк в подвале: на всю ширину, буквы поднимаются к курсору.
  const wm = document.querySelector('.wm');
  const fit = () => {
    wm.style.fontSize = '100px'; wm.style.width = 'max-content';
    const natural = wm.getBoundingClientRect().width; wm.style.width = '';
    wm.style.fontSize = (100 * (wm.parentElement.clientWidth - 64) / natural) + 'px';
  };
  wm.replaceChildren(...'ZORKO'.split('').map((ch) => { const s = document.createElement('span'); s.textContent = ch; return s; }));
  fit(); addEventListener('resize', fit); document.fonts && document.fonts.ready.then(fit);
  if (FINE && !RM) {
    addEventListener('pointermove', (e) => {
      const r = wm.getBoundingClientRect();
      if (e.clientY < r.top - 300 || e.clientY > r.bottom + 50) return;
      for (const s of wm.children) {
        const b = s.getBoundingClientRect(), d = Math.hypot(e.clientX - (b.left + b.width / 2), e.clientY - (b.top + b.height / 2));
        const k = Math.max(0, 1 - d / (b.height * 1.1));
        s.style.setProperty('--y', (-k * b.height * .14) + 'px'); s.classList.toggle('hot', k > .35);
      }
    }, { passive: true });
  }
})();
</script>
</body>
</html>
"""


LOGIN_PAGE = r"""<!doctype html>
<html lang="ru"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1,viewport-fit=cover">
<meta name="theme-color" content="#030303"><title>Zorko — вход</title>
<style>
:root{color-scheme:dark;--bg:#030303;--ink:#F2F2F6;--ink2:#C6C7D2;--mute:#8E8FA0;--line:rgba(255,255,255,.08);--line2:rgba(255,255,255,.16);
  --acc:#FF8F8F;--acc2:#FF3030;--acc-rgb:255,120,120;--bad:#FF6B6B;--font:"Segoe UI Variable Text","Segoe UI",system-ui,-apple-system,Roboto,sans-serif;
  --mono:"Cascadia Mono","JetBrains Mono",Consolas,ui-monospace,monospace}
*{box-sizing:border-box}
body{margin:0;min-height:100svh;display:grid;place-items:center;padding:24px 16px;color:var(--ink);font:15px/1.5 var(--font);
  background:radial-gradient(900px 600px at 85% 10%,rgba(var(--acc-rgb),.10),transparent 60%),
  repeating-linear-gradient(90deg,rgba(255,255,255,.035) 0 7px,transparent 7px 9px),var(--bg)}
.card{width:min(420px,100%);background:rgba(9,9,11,.9);backdrop-filter:blur(16px);border:1px solid var(--line);border-radius:16px;padding:26px 22px}
.brand{display:flex;align-items:center;gap:10px;font-weight:650;margin-bottom:22px}.brand svg{color:var(--acc)}
h1{font:650 30px/1.05 var(--font);letter-spacing:-.03em;margin:0 0 6px}.sub{color:var(--mute);margin:0 0 20px;font-size:14px}
.tabs{display:grid;grid-template-columns:1fr 1fr;gap:6px;margin-bottom:18px;padding:4px;border:1px solid var(--line);border-radius:10px}
.tabs button{border:0;background:none;color:var(--mute);min-height:40px;border-radius:7px;font:600 14px var(--font);cursor:pointer}
.tabs button[aria-pressed=true]{background:var(--ink);color:#0a0a0c}
label{display:flex;flex-direction:column;gap:6px;margin-bottom:12px;font:11px var(--mono);letter-spacing:.08em;text-transform:uppercase;color:var(--mute)}
input{font:16px var(--font);color:var(--ink);background:rgba(255,255,255,.03);border:1px solid var(--line2);border-radius:8px;padding:11px 13px;min-height:48px;width:100%}
input:focus{outline:none;border-color:rgba(var(--acc-rgb),.7);box-shadow:0 0 0 4px rgba(var(--acc-rgb),.12)}
.go{width:100%;min-height:50px;margin-top:6px;border:0;border-radius:8px;background:var(--ink);color:#0a0a0c;font:650 15px var(--font);cursor:pointer}
.go:disabled{opacity:.5}.err{color:var(--bad);font-size:14px;min-height:20px;margin-top:10px}
[hidden]{display:none!important}
</style></head><body>
<main class="card">
  <div class="brand"><svg width="22" height="22" viewBox="0 0 32 32" fill="currentColor" aria-hidden="true"><circle cx="9" cy="5" r="2.7"/><circle cx="16.5" cy="5" r="2.7"/><circle cx="24" cy="5" r="2.7"/><circle cx="24" cy="10.5" r="2.7"/><circle cx="16.5" cy="16" r="2.7"/><circle cx="9" cy="21.5" r="2.7"/><circle cx="9" cy="27" r="2.7"/><circle cx="16.5" cy="27" r="2.7"/><circle cx="24" cy="27" r="2.7"/></svg>Zorko</div>
  <h1 id="h">Вход</h1><p class="sub" id="sub">Заведения без сайта — по городам.</p>
  <div class="tabs" role="group"><button type="button" id="t-in" aria-pressed="true">Вход</button><button type="button" id="t-up" aria-pressed="false">Регистрация</button></div>
  <form id="f" autocomplete="on">
    <label>Логин<input id="login" name="username" autocomplete="username" autocapitalize="none" spellcheck="false" required></label>
    <label>Пароль<input id="password" name="password" type="password" autocomplete="current-password" required></label>
    <label id="inv-l" hidden>Код приглашения<input id="invite" autocomplete="off" autocapitalize="none" spellcheck="false"></label>
    <button class="go" id="go" type="submit">Войти</button>
    <div class="err" id="err" role="alert"></div>
  </form>
</main>
<script>
let mode = 'in';
const $ = (q) => document.querySelector(q);
function setMode(m) {
  mode = m;
  $('#t-in').setAttribute('aria-pressed', m === 'in'); $('#t-up').setAttribute('aria-pressed', m === 'up');
  $('#inv-l').hidden = m === 'in'; $('#invite').required = m === 'up';
  $('#h').textContent = m === 'in' ? 'Вход' : 'Регистрация';
  $('#sub').textContent = m === 'in' ? 'Заведения без сайта — по городам.' : 'Код приглашения даёт владелец Zorko. Пароль — от 8 символов.';
  $('#go').textContent = m === 'in' ? 'Войти' : 'Создать аккаунт';
  $('#password').autocomplete = m === 'in' ? 'current-password' : 'new-password';
  $('#err').textContent = '';
}
$('#t-in').onclick = () => setMode('in'); $('#t-up').onclick = () => setMode('up');
$('#f').onsubmit = async (e) => {
  e.preventDefault(); $('#go').disabled = true; $('#err').textContent = '';
  try {
    const r = await fetch(mode === 'in' ? '/api/login' : '/api/register', { method: 'POST',
      headers: { 'Content-Type': 'application/json', 'X-Zorko': '1' },
      body: JSON.stringify({ login: $('#login').value, password: $('#password').value, invite: $('#invite').value }) });
    const j = await r.json();
    if (!r.ok) throw new Error(j.error || ('Ошибка ' + r.status));
    location.reload();
  } catch (err) { $('#err').textContent = err.message; $('#go').disabled = false; }
};
</script>
</body></html>
"""


def fill_cats():
    """Один раз размечает нишей заведения, найденные до появления ниш."""
    with DB_LOCK, db() as con:
        rows = con.execute("SELECT id, kind FROM places WHERE coalesce(cat,'')=''").fetchall()
        con.executemany("UPDATE places SET cat=? WHERE id=?", [(guess_cat(r["kind"], r["id"]), r["id"]) for r in rows])
        con.execute("CREATE INDEX IF NOT EXISTS places_cat ON places(cat)")


def main():
    init_db()
    fill_cats()
    rescore()
    dedupe()
    try:
        server = ThreadingHTTPServer((HOST, PORT), Handler)
    except OSError:
        print("Порт %d занят. Возможно, Zorko уже запущен: откройте http://%s:%d" % (PORT, HOST, PORT))
        webbrowser.open("http://%s:%d" % (HOST, PORT))
        return 1
    url = "http://%s:%d" % (HOST, PORT)
    print("Zorko запущен: %s" % url)
    print("Не закрывайте это окно, пока работаете. Чтобы выйти, нажмите Ctrl+C или закройте окно.")
    if AUTH:
        threading.Thread(target=auto_refresh, daemon=True).start()
    if "--no-browser" not in sys.argv:
        threading.Timer(0.8, webbrowser.open, args=(url,)).start()
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
    return 0


if __name__ == "__main__":
    sys.exit(main())
