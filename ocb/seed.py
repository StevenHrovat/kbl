#!/usr/bin/env python3
"""OCB intake: seed the Ordinality Corrected Bibliography (SQLite) from saved rd dumps.

OCB is the "knowing" layer under the KBL umbrella; PDL is the "asking/doing" layer
(Steven, t2691u). This module is the OCB intake graduated from the drafts PoC
(Steven, t2697u: the recommendations "can be commited"). See ocb/README.md and
ocb/OCB-QUERY-LANGUAGE.md, and D-014 in docs/DECISIONS.md.

Reads SAVED files only. It never calls og (OpenGoat is paused) and never writes
outside the database path it is given. The dumps live outside this repository
(default: /workspace/og-fleet-share/drafts/rd-synthesis/work/); no fleet data is
stored in the repository, and the generated ocb.db is gitignored.

One row per passed rd hand-in (live/passed-claims.json), joined to the hub verdict
and hand-in id in live/mine-all.txt through pdl.bridge's own parsers (read-only).

Rules applied (Steven, t2688u to t2697u):
  sign        stated -> '+', not_stated -> '-' (scoped to the paper),
              stated_differently -> '?'; no stated value -> '?' and flagged
              no_stated_value = 1 (kept, counted in coverage, left out of sign math).
  proof_type  'gg' if the record carries at least one quote span, else 'im-only'.
  magnitude   RAW reader agreement = readers_agree / readers_total, first round,
              kept as history. One FINAL verdict per DISTINCT reader: a verdict
              event is matched to the submission it judges by the shared
              timestamp 'at', and the submission's account names the reader.
              NULL where no saved timeline with verdicts exists (not invented).
  gate        two-tier, strict: settled if 6*agree > 5*total (strictly above 5/6);
              investigate if not; unknown if there are no counts (needs data).
              0.8334 is only a human-readable display floor, never the gate.
  current_agreement  settled: magnitude; investigate: NULL (reset for fresh
              readers); unknown: NULL.
  verb_synset NULL: the verb senses are not signed off (open).

Idempotent upsert: tables are created if missing; rows are inserted or updated by
id. Investigation state is never overwritten by a reseed: status, current_agreement
and the investigation columns of a row that is (or was) under investigation are
kept, and the tables investigations, investigation_piqs and reader_rounds are
never touched by the seeder.
"""
from __future__ import annotations

import argparse
import collections
import datetime
import glob
import json
import os
import sqlite3
import sys

sys.dont_write_bytecode = True
_REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if _REPO not in sys.path:
    sys.path.insert(0, _REPO)
from pdl import bridge  # noqa: E402  read-only use of the bridge's parsers and label reader

HERE = os.path.dirname(os.path.abspath(__file__))

# External default locations of the saved dumps (not in this repository).
DEFAULT_DUMPS = "/workspace/og-fleet-share/drafts/rd-synthesis/work/"
DEFAULT_TIMELINE_DIRS = [DEFAULT_DUMPS, "/workspace/rd-hurdle/"]
DEFAULT_DB = os.path.join(HERE, "ocb.db")

SIGN_RULE = {"stated": "+", "not_stated": "-", "stated_differently": "?"}
DISPLAY_FLOOR = 0.8334   # display only (t2697u); the gate is the integer test below
EK = "rd"                # every seeded row is an rd hand-in
SCHEMA_VERSION = "ocb/1"


def clears_gate(agree, total):
    """Strict two-tier hurdle: True if 6*agree > 5*total, False if not, None if unknown.

    Strictly greater than 5/6 (Steven, t2697u): at exactly 5/6 a maximal reader
    error of -1/3 lands exactly on the 0.5 axis (5/6 - 2/6 = 1/2), which is
    ambiguous; strict > 5/6 keeps the worst case above the axis.
    """
    if agree is None or total is None or total <= 0:
        return None
    return 6 * agree > 5 * total


def two_tier(agree, total):
    """(status, current_agreement) from first-round raw reader agreement."""
    c = clears_gate(agree, total)
    if c is None:
        return "unknown", None
    if c:
        return "settled", agree / total
    return "investigate", None


SCHEMA = """
CREATE TABLE IF NOT EXISTS ocb (
  id          TEXT PRIMARY KEY,  -- 'rd-' + task id (+ '-p<n>' for a whole-paper pair)
  ek          TEXT NOT NULL,     -- Hyper-Layer the row belongs to ('rd')
  a_id        TEXT,
  a_label     TEXT,
  b_id        TEXT,
  b_label     TEXT,
  relation    TEXT,              -- relation WORD the paper states (query by this word)
  relation_class TEXT,           -- 'verb' when the paper states a relation word, else NULL
  ask_relation TEXT,             -- relation word of the ask
  ask_relation_class TEXT,       -- 'ask' when ask_relation is present: ask words are their own class, not verbs
  stated      TEXT,
  no_stated_value INTEGER NOT NULL DEFAULT 0,  -- 1: no stated value; kept, counted in coverage, excluded from sign math
  verdict     TEXT,              -- hub verdict, kept unchanged (the hub's own business)
  paper_id    TEXT,
  task_id     TEXT NOT NULL,
  handin_id   TEXT,
  quote       TEXT,
  kind        TEXT,
  organism    TEXT,
  study       TEXT,
  effect      TEXT,
  -- derived columns: see ocb_meta
  sign        TEXT,              -- derived: + | - | ?
  magnitude   REAL,              -- derived: first-round RAW reader agreement, history; NULL if unknown
  readers_agree INTEGER,         -- derived: distinct readers whose final verdict is 'passed'
  readers_total INTEGER,         -- derived: distinct readers with a final verdict
  reader_unit TEXT,              -- 'distinct-reader' | 'unseparated' (flag) | NULL (no counts)
  reader_flag TEXT,              -- why readers could not be separated, if so
  clears_barrier INTEGER,        -- derived: 1 if 6*agree > 5*total, 0 if not, NULL if unknown
  magnitude_source TEXT,
  magnitude_note TEXT,
  -- two-tier gate; live state, preserved across reseeds once under investigation
  status      TEXT NOT NULL CHECK (status IN ('settled', 'investigate', 'unknown')),
  current_agreement REAL,
  proof_type  TEXT,              -- derived: gg | im-only
  verb_synset TEXT,              -- NULL: verb senses not signed off (open)
  derived_note TEXT
);
CREATE INDEX IF NOT EXISTS ocb_a ON ocb(a_id);
CREATE INDEX IF NOT EXISTS ocb_b ON ocb(b_id);
CREATE INDEX IF NOT EXISTS ocb_ek ON ocb(ek);
CREATE INDEX IF NOT EXISTS ocb_status ON ocb(status);
CREATE TABLE IF NOT EXISTS ocb_meta (key TEXT PRIMARY KEY, value TEXT);

-- Ranking ordinals declared PER Ek (Steven, t2694u). rd declares reader-agreement
-- magnitude only; difficulty/cost/reuse stay candidates, added lazily per use-case.
CREATE TABLE IF NOT EXISTS ek_ordinals (
  ek          TEXT NOT NULL,
  ordinal     TEXT NOT NULL,
  column_name TEXT,
  definition  TEXT,
  direction   TEXT,
  position    INTEGER,
  status      TEXT,              -- declared | candidate
  declared_by TEXT,
  PRIMARY KEY (ek, ordinal)
);

-- Investigate tier (Steven, t2695u, t2696u). LIGHT: the boundary only.
-- A row below the hurdle is flagged; the in-house agents scope the investigation
-- by a holistic view of the WHOLE paper and post a new investigation task, which
-- yields one or more new PIQs handed out as new tasks. How they scope is theirs.
CREATE TABLE IF NOT EXISTS investigations (
  id                  TEXT PRIMARY KEY,
  paper_id            TEXT,      -- the paper looked at holistically (may be NULL if the row has no paper id)
  flagged_rows        TEXT,      -- row ids whose first round did not clear the hurdle
  investigation_task  TEXT,      -- the new investigation task posted by the in-house agents
  scoped_by           TEXT,
  opened_at           TEXT,
  note                TEXT
);
-- New PIQs generated by scoping. Each PIQ runs as a normal task through the same
-- gate. Close rule (t2696u): resolved by a NEW link or a fixed broken chain ->
-- close with '!' carrying a GG self-contained proof; fresh readers simply
-- converge and clear -> close as a settled '.'. '!' + GG only when a new
-- connection is introduced.
CREATE TABLE IF NOT EXISTS investigation_piqs (
  investigation_id TEXT NOT NULL REFERENCES investigations(id),
  piq_task_id      TEXT NOT NULL,
  close_action     TEXT CHECK (close_action IS NULL OR close_action IN ('.', '!')),
  gg_proof         TEXT,
  note             TEXT,
  PRIMARY KEY (investigation_id, piq_task_id),
  CHECK (close_action IS NOT '!' OR gg_proof IS NOT NULL)
);

-- Reader rounds. Round 1 is the original round (history). A fresh reader is any
-- reader not in the original round; the reset round assigns new readers, and the
-- original round does not vote again. Reader ids are stored only in the local db.
CREATE TABLE IF NOT EXISTS reader_rounds (
  task_id   TEXT NOT NULL,
  round     INTEGER NOT NULL,
  reader    TEXT NOT NULL,
  verdict   TEXT,
  PRIMARY KEY (task_id, round, reader)
);
"""

EK_ORDINALS = [
    ("rd", "magnitude", "current_agreement",
     "reader agreement: agree / distinct readers; ranked by current_agreement; first-round magnitude is history; "
     "strict gate 6*agree > 5*total (0.8334 display floor only)",
     "DESC", 1, "declared", "Steven t2694u, t2696u"),
    ("rd", "difficulty", None, "candidate: live difficulty / solve-rate ordinality (council STATE.md t2532u); not stored", "ASC", None, "candidate", "recorded, not decided"),
    ("rd", "cost", None, "candidate: wall-clock / cost (council STATE.md t2532u); not stored", "ASC", None, "candidate", "recorded, not decided"),
    ("rd", "reuse", None, "candidate: cross-subtask transfer / reuse (council STATE.md t2532u); not stored", "DESC", None, "candidate", "recorded, not decided"),
]

DERIVED_NOTE = ("derived: sign (t2688u), proof_type (t2688u/t2690u); magnitude = raw reader agreement, one final "
                "verdict per distinct reader (t2694u, t2696u); status by the strict two-tier gate 6*agree > 5*total "
                "(t2695u, t2697u); none of these is a field in the dumps")

# Source columns refreshed on every reseed. Live investigation state is not here.
SOURCE_COLUMNS = [
    "ek", "a_id", "a_label", "b_id", "b_label", "relation", "relation_class", "ask_relation",
    "ask_relation_class", "stated", "no_stated_value", "verdict", "paper_id", "task_id", "handin_id",
    "quote", "kind", "organism", "study", "effect", "sign", "magnitude", "readers_agree", "readers_total",
    "reader_unit", "reader_flag", "clears_barrier", "magnitude_source", "magnitude_note", "proof_type",
    "verb_synset", "derived_note",
]
ALL_COLUMNS = ["id"] + SOURCE_COLUMNS + ["status", "current_agreement"]


def join_quotes(spans):
    qs = [(s.get("quote") or "").strip() for s in (spans or [])]
    qs = [q for q in qs if q]
    return " | ".join(qs) if qs else None


def count_readers(events):
    """One final verdict per distinct reader.

    Returns dict(agree, total, unit, flag, readers=[(reader, result)]).
    A verdict event is matched to the submission it judges by equal 'at'.
    If every verdict matches exactly one submission with an account, readers are
    distinct accounts and each reader's LAST verdict (by seq) is its final one.
    Otherwise the row is flagged 'unseparated' and verdict events are counted.
    """
    verdicts = [e for e in events if e.get("kind") == "verdict"]
    subs = [e for e in events if e.get("kind") == "submitted"]
    if not verdicts:
        return {"agree": None, "total": None, "unit": None, "flag": None, "readers": [], "verdicts": 0, "submitted": len(subs)}
    by_at = collections.defaultdict(list)
    for s in subs:
        by_at[s.get("at")].append(s)
    matched, problem = [], None
    for v in verdicts:
        cands = by_at.get(v.get("at"), [])
        acct = None
        if len(cands) == 1:
            acct = ((cands[0].get("author") or {}).get("account"))
        if not acct:
            problem = ("verdict at %s matches %d submissions" % (v.get("at"), len(cands))) if len(cands) != 1 else "submission has no account"
            break
        matched.append((v.get("seq", 0), acct, v.get("result")))
    if problem is None:
        final = {}
        for seq, acct, res in sorted(matched, key=lambda x: x[0]):
            final[acct] = res   # last verdict per distinct reader
        agree = sum(1 for r in final.values() if r == "passed")
        return {"agree": agree, "total": len(final), "unit": "distinct-reader", "flag": None,
                "readers": sorted(final.items()), "verdicts": len(verdicts), "submitted": len(subs)}
    agree = sum(1 for v in verdicts if v.get("result") == "passed")
    return {"agree": agree, "total": len(verdicts), "unit": "unseparated",
            "flag": "readers not separable: " + problem + "; counted verdict events instead",
            "readers": [], "verdicts": len(verdicts), "submitted": len(subs)}


def find_timeline_files(dirs):
    out = []
    for d in dirs:
        if d and os.path.isdir(d):
            out += sorted(glob.glob(os.path.join(d, "**", "*.json"), recursive=True))
        elif d and os.path.isfile(d):
            out.append(d)
    return out


def read_agreement(paths, wanted_tasks):
    """task prefix -> agreement record, from saved timelines of wanted tasks."""
    out = {}
    for path in paths:
        try:
            with open(path, encoding="utf-8") as fh:
                d = json.load(fh)
        except Exception:
            continue
        t = d.get("task") if isinstance(d, dict) else None
        if not isinstance(t, dict) or not isinstance(t.get("timeline"), dict) or not t.get("id"):
            continue
        task = str(t["id"])[:12]
        if task not in wanted_tasks:
            continue
        ev = t["timeline"].get("events") or []
        snap = datetime.datetime.fromtimestamp(t.get("generated_at", 0) / 1000).strftime("%Y-%m-%d %H:%M")
        rec = count_readers(ev)
        rec.update(source=path, snapshot=snap, state=t.get("state"))
        if rec["total"] is None:
            rec["note"] = ("saved timeline (%s CET) has %d submissions but no verdict events (state %s); agreement unknown"
                           % (snap, rec["submitted"], t.get("state")))
        else:
            rec["note"] = "counted %s (%s CET): %d agree of %d" % (
                "one final verdict per distinct reader" if rec["unit"] == "distinct-reader" else "verdict events",
                snap, rec["agree"], rec["total"])
            if rec["flag"]:
                rec["note"] += "; " + rec["flag"]
        old = out.get(task)
        if old is None or (old["total"] is None and rec["total"] is not None):
            out[task] = rec
    return out


def build_rows(claims, verdicts, agreement, ek=EK):
    rows, rounds = [], []
    for c in claims:
        task = c["task"]
        verdict, hand_in = verdicts.get(task, (None, None))
        a = c.get("answer") or {}
        labels = bridge.labels_from_ask(bridge._ask_text(c.get("ask")) if hasattr(bridge, "_ask_text") else c.get("ask"))
        a_label, b_label = (labels[0], labels[2]) if labels else (None, None)
        papers = c.get("ids") or []
        pairs = a.get("pairs")
        if pairs:
            parts = [(f"{ek}-{task}-p{n}", p.get("subject"), p.get("object"), p.get("relation"),
                      p.get("stated"), p.get("spans"), p.get("organism"), p.get("study"), p.get("effect"))
                     for n, p in enumerate(pairs, start=1)]
        else:
            parts = [(f"{ek}-{task}", c.get("subject"), c.get("object"), a.get("relation"),
                      a.get("stated"), a.get("spans"), a.get("organism"), a.get("study"), a.get("effect"))]
        ag = agreement.get(task)
        if ag and ag["total"]:
            readers_agree, readers_total = ag["agree"], ag["total"]
            magnitude = readers_agree / readers_total
            clears = 1 if clears_gate(readers_agree, readers_total) else 0
            unit, flag, m_source, m_note = ag["unit"], ag["flag"], ag["source"], ag["note"]
            for reader, res in ag["readers"]:
                rounds.append((task, 1, reader, res))
        else:
            readers_agree = readers_total = magnitude = clears = unit = flag = None
            m_source = ag["source"] if ag else None
            m_note = ag["note"] if ag else "no saved timeline for this task; reader counts unavailable"
        status, current = two_tier(readers_agree, readers_total)
        for rid, a_id, b_id, rel, stated, spans, organism, study, effect in parts:
            quote = join_quotes(spans)
            sign = SIGN_RULE.get(stated, "?")
            ask_rel = c.get("relation")
            rows.append({
                "id": rid, "ek": ek, "a_id": a_id, "a_label": a_label if not pairs else None,
                "b_id": b_id, "b_label": b_label if not pairs else None,
                "relation": rel, "relation_class": "verb" if rel else None,
                "ask_relation": ask_rel, "ask_relation_class": "ask" if ask_rel else None,
                "stated": stated, "no_stated_value": 1 if stated is None else 0,
                "verdict": verdict, "paper_id": papers[0] if papers else None,
                "task_id": task, "handin_id": hand_in, "quote": quote, "kind": c.get("kind"),
                "organism": organism, "study": study, "effect": effect,
                "sign": sign, "magnitude": magnitude, "readers_agree": readers_agree, "readers_total": readers_total,
                "reader_unit": unit, "reader_flag": flag, "clears_barrier": clears,
                "magnitude_source": m_source, "magnitude_note": m_note,
                "status": status, "current_agreement": current,
                "proof_type": "gg" if quote else "im-only", "verb_synset": None, "derived_note": DERIVED_NOTE,
            })
    return rows, rounds


def _under_investigation_sql():
    # A row keeps its live state if it is investigate now, if an investigation names it,
    # or if it was settled after its first round failed the gate (settled while clears_barrier = 0).
    return ("ocb.status = 'investigate' OR (ocb.status = 'settled' AND ocb.clears_barrier = 0) OR EXISTS (SELECT 1 FROM investigations AS i "
            "WHERE instr(',' || replace(COALESCE(i.flagged_rows, ''), ' ', '') || ',', ',' || ocb.id || ',') > 0)")


def upsert(con, rows, rounds, meta):
    con.executescript(SCHEMA)
    cols = ", ".join(ALL_COLUMNS)
    marks = ", ".join(":" + c for c in ALL_COLUMNS)
    updates = ", ".join(f"{c} = excluded.{c}" for c in SOURCE_COLUMNS)
    keep = _under_investigation_sql()
    sql = (f"INSERT INTO ocb ({cols}) VALUES ({marks}) ON CONFLICT(id) DO UPDATE SET {updates}, "
           f"status = CASE WHEN {keep} THEN ocb.status ELSE excluded.status END, "
           f"current_agreement = CASE WHEN {keep} THEN ocb.current_agreement ELSE excluded.current_agreement END")
    inserted = updated = 0
    for r in rows:
        exists = con.execute("SELECT 1 FROM ocb WHERE id = ?", (r["id"],)).fetchone()
        con.execute(sql, r)
        if exists:
            updated += 1
        else:
            inserted += 1
    # ordinals: insert declared rows if missing; never overwrite a layer's later refinements
    con.executemany("INSERT OR IGNORE INTO ek_ordinals VALUES (?,?,?,?,?,?,?,?)", EK_ORDINALS)
    # round 1 reader history: insert if missing, never delete
    con.executemany("INSERT OR IGNORE INTO reader_rounds VALUES (?,?,?,?)", rounds)
    for k, v in meta.items():
        con.execute("INSERT INTO ocb_meta VALUES (?, ?) ON CONFLICT(key) DO UPDATE SET value = excluded.value", (k, v))
    con.commit()
    return inserted, updated


def seed(dumps=DEFAULT_DUMPS, db=DEFAULT_DB, timeline_dirs=None, ek=EK):
    dumps = dumps.rstrip("/") + "/"
    timeline_dirs = list(timeline_dirs) if timeline_dirs else [dumps] + [d for d in DEFAULT_TIMELINE_DIRS if d != dumps and d != DEFAULT_DUMPS] + ([DEFAULT_DUMPS] if dumps != DEFAULT_DUMPS else [])
    with open(dumps + "live/passed-claims.json", encoding="utf-8") as fh:
        claims = json.load(fh)
    with open(dumps + "live/mine-all.txt", encoding="utf-8") as fh:
        verdicts = bridge.index_verdicts(bridge.parse_mine_all(fh.read()))
    agreement = read_agreement(find_timeline_files(timeline_dirs), {c["task"] for c in claims})
    rows, rounds = build_rows(claims, verdicts, agreement, ek)
    con = sqlite3.connect(db)
    meta = {
        "schema_version": SCHEMA_VERSION,
        "source_claims": dumps + "live/passed-claims.json",
        "source_verdicts": dumps + "live/mine-all.txt",
        "source_timelines": "; ".join(sorted({a["source"] for a in agreement.values()})),
        "hand_ins_read": str(len(claims)),
        "rows_built": str(len(rows)),
        "gate": "strict two-tier: settled if 6*agree > 5*total; investigate otherwise; unknown if no counts (t2695u, t2697u)",
        "display_floor": f"{DISPLAY_FLOOR} (display only, never the gate)",
        "magnitude_definition": "RAW reader agreement = agree / distinct readers, one final verdict per distinct reader; first round kept as history",
        "derived_columns": DERIVED_NOTE,
        "verb_synset": "NULL for every row: verb senses are not signed off (open)",
        "ek_ordinals": "ranking ordinals per Ek (t2694u); rd declares reader-agreement magnitude only",
        "last_seeded": datetime.datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
    }
    inserted, updated = upsert(con, rows, rounds, meta)
    summary = summarize(con)
    summary.update(inserted=inserted, updated=updated, hand_ins_read=len(claims), db=db)
    con.close()
    return summary


def summarize(con):
    q = lambda s: con.execute(s).fetchall()
    return {
        "rows": q("SELECT COUNT(*) FROM ocb")[0][0],
        "status": dict(q("SELECT status, COUNT(*) FROM ocb GROUP BY status")),
        "sign_all": dict(q("SELECT sign, COUNT(*) FROM ocb GROUP BY sign")),
        "sign_math_excluding_no_stated_value": dict(q("SELECT sign, COUNT(*) FROM ocb WHERE no_stated_value = 0 GROUP BY sign")),
        "no_stated_value": q("SELECT COUNT(*) FROM ocb WHERE no_stated_value = 1")[0][0],
        "reader_unit": dict(q("SELECT COALESCE(reader_unit, 'NULL'), COUNT(*) FROM ocb GROUP BY 1")),
        "magnitude_known": q("SELECT COUNT(*) FROM ocb WHERE magnitude IS NOT NULL")[0][0],
    }


def main(argv=None):
    p = argparse.ArgumentParser(description="Seed the OCB store from saved rd dumps (idempotent upsert; no live og call).")
    p.add_argument("--dumps", default=DEFAULT_DUMPS, help="saved rd dumps folder (default: %(default)s)")
    p.add_argument("--db", default=DEFAULT_DB, help="SQLite store to upsert into (default: ocb/ocb.db, gitignored)")
    p.add_argument("--timelines", action="append", default=None, help="folder or file with saved task timelines (repeatable)")
    p.add_argument("--layer", default=EK, help="Ek layer of the rows (default: %(default)s)")
    a = p.parse_args(argv)
    s = seed(a.dumps, a.db, a.timelines, a.layer)
    print("seeded (upsert)", s["db"])
    for k in ("hand_ins_read", "rows", "inserted", "updated", "status", "magnitude_known", "reader_unit",
              "no_stated_value", "sign_all", "sign_math_excluding_no_stated_value"):
        print(f"{k}: {s[k]}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
