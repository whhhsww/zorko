"""Выгрузка заведений Украины из открытого набора Overture Maps (лицензия CDLA-Permissive-2.0)
в SQLite для Zorko.
  python ov_export.py               — взять самый свежий выпуск, если он новее уже загруженного
  python ov_export.py 2026-11-18.0  — взять конкретный выпуск"""
import duckdb, sqlite3, sys, time, os, re, urllib.request

OUT = "/srv/ov/ov.db"
TMP = OUT + ".new"
BUCKET = "https://overturemaps-us-west-2.s3.amazonaws.com/?list-type=2&prefix=release/&delimiter=/"


def latest_release():
    xml = urllib.request.urlopen(BUCKET, timeout=60).read().decode()
    rel = sorted(re.findall(r"<Prefix>release/(\d{4}-\d\d-\d\d\.\d+)/</Prefix>", xml))
    return rel[-1]


def loaded_release():
    try:
        c = sqlite3.connect("file:%s?mode=ro" % OUT, uri=True)
        return c.execute("SELECT value FROM meta WHERE key='release'").fetchone()[0]
    except Exception:
        return ""


REL = sys.argv[1] if len(sys.argv) > 1 else latest_release()
if len(sys.argv) == 1 and REL == loaded_release():
    print("already", REL)
    sys.exit(0)
t = time.time()
c = duckdb.connect()
c.execute("INSTALL httpfs; LOAD httpfs; SET s3_region='us-west-2'; SET threads=6;")
src = "s3://overturemaps-us-west-2/release/%s/theme=places/type=place/*" % REL
rows = c.execute("""
  SELECT id, names."primary" AS name, basic_category AS cat, taxonomy."primary" AS tax,
         array_to_string(taxonomy.hierarchy, '>') AS hier, confidence,
         array_to_string(websites, '|') AS websites, array_to_string(socials, '|') AS socials,
         array_to_string(emails, '|') AS emails, array_to_string(phones, '|') AS phones,
         brand.names."primary" AS brand,
         addresses[1].freeform AS addr, addresses[1].locality AS locality, addresses[1].region AS region,
         addresses[1].country AS country, bbox.xmin AS lon, bbox.ymin AS lat, operating_status AS status,
         list_max([x.update_time FOR x IN sources]) AS upd,
         array_to_string(list_sort(list_distinct(list_filter([x.dataset FOR x IN sources], lambda d: d <> 'Overture'))), '|') AS ds
  FROM read_parquet(?, hive_partitioning=1)
  WHERE bbox.xmin BETWEEN 22.1 AND 40.25 AND bbox.ymin BETWEEN 44.35 AND 52.4
    AND names."primary" IS NOT NULL
    AND coalesce(operating_status, 'open') NOT IN ('permanently_closed', 'closed')
""", [src]).fetchall()
print("fetched", len(rows), "in %.0fs" % (time.time() - t), flush=True)
if os.path.exists(TMP):
    os.remove(TMP)
s = sqlite3.connect(TMP)
s.execute("""CREATE TABLE ov(id TEXT PRIMARY KEY, name TEXT, cat TEXT, tax TEXT, hier TEXT, confidence REAL,
  websites TEXT, socials TEXT, emails TEXT, phones TEXT, brand TEXT, addr TEXT, locality TEXT, region TEXT,
  country TEXT, lon REAL, lat REAL, status TEXT, upd TEXT, ds TEXT)""")
s.executemany("INSERT OR IGNORE INTO ov VALUES(%s)" % ",".join("?" * 20), rows)
s.execute("CREATE INDEX ov_lat ON ov(lat, lon)")
s.execute("CREATE TABLE meta(key TEXT PRIMARY KEY, value TEXT)")
s.execute("INSERT INTO meta VALUES('release', ?), ('loaded_at', ?)", (REL, time.strftime("%Y-%m-%d %H:%M")))
s.commit()
s.close()
os.replace(TMP, OUT)
print("done", REL, len(rows), "in %.0fs" % (time.time() - t), flush=True)
