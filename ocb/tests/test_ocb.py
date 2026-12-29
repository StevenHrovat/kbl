"""Tests for the OCB intake (ocb/).

All fixtures are TINY SYNTHETIC records written by the tests into a temporary
folder. No OpenGoat fleet data is used or stored here. No og call is made.

Created with AI assistance.
"""
from __future__ import annotations

import json
import os
import sqlite3
import tempfile
import unittest
from pathlib import Path

from ocb.seed import clears_gate, count_readers, two_tier
import ocb.seed as seed_mod


def _claim(task, subject="X:1", obj="X:2", relation="treats", stated="stated", kind="claim"):
    answer = None if stated is None else {"stated": stated, "relation": relation}
    return {"task": task, "kind": kind, "ask": "state that Alpha treats Beta?", "subject": subject,
            "object": obj, "relation": "acts on", "answer": answer, "ids": ["PMC0000001"], "srclen": 1}


def _timeline(task, readers):
    """readers: list of (account, result) in submission order."""
    ev = []
    for i, (acct, res) in enumerate(readers, start=1):
        at = 1000 + i
        ev.append({"kind": "submitted", "at": at, "seq": i, "author": {"kind": "outside", "account": acct}})
        if res is not None:
            ev.append({"kind": "verdict", "at": at, "seq": 100 + i, "author": {"kind": "hub"}, "result": res})
    return {"task": {"id": task + "00", "generated_at": 0, "state": "done", "timeline": {"events": ev}}}


def _write_dumps(root: Path, claims, timelines):
    (root / "live").mkdir(parents=True, exist_ok=True)
    (root / "live" / "passed-claims.json").write_text(json.dumps(claims), encoding="utf-8")
    lines = ["MINE       %012x rd hand-in task %s passed" % (n, c["task"]) for n, c in enumerate(claims, start=1)]
    (root / "live" / "mine-all.txt").write_text("\n".join(lines) + "\n", encoding="utf-8")
    tdir = root / "timelines"
    tdir.mkdir(exist_ok=True)
    for task, readers in timelines.items():
        (tdir / ("show-%s.json" % task)).write_text(json.dumps(_timeline(task, readers)), encoding="utf-8")
    return tdir


def _readers(agree, total):
    return [("reader%02d" % i, "passed" if i < agree else "rejected") for i in range(total)]


class StrictGate(unittest.TestCase):
    def test_strict_gate_cases(self):
        self.assertEqual(two_tier(5, 6)[0], "investigate")   # exactly 5/6 does not pass
        self.assertEqual(two_tier(6, 6)[0], "settled")
        self.assertEqual(two_tier(6, 7)[0], "settled")       # 6/7 = 0.857...
        self.assertEqual(two_tier(5, 7)[0], "investigate")   # 5/7 = 0.714...
        self.assertEqual(two_tier(10, 12)[0], "investigate")  # exactly 5/6 again
        self.assertEqual(two_tier(11, 12)[0], "settled")

    def test_exactly_five_sixths_worst_error_lands_on_axis(self):
        # 5/6 - 1/3 = 1/2: a maximal -1/3 reader error lands exactly on the 0.5 axis.
        from fractions import Fraction
        self.assertEqual(Fraction(5, 6) - Fraction(1, 3), Fraction(1, 2))
        self.assertFalse(clears_gate(5, 6))

    def test_unknown_when_counts_missing(self):
        self.assertEqual(two_tier(None, None), ("unknown", None))
        self.assertEqual(two_tier(0, 0), ("unknown", None))
        self.assertIsNone(clears_gate(None, 4))

    def test_settled_sets_current_agreement_investigate_resets(self):
        self.assertEqual(two_tier(6, 6), ("settled", 1.0))
        self.assertEqual(two_tier(5, 6), ("investigate", None))


class ReaderUnit(unittest.TestCase):
    def test_one_final_verdict_per_distinct_reader(self):
        ev = _timeline("aaaaaaaaaaaa", [("a", "rejected"), ("b", "passed")])["task"]["timeline"]["events"]
        # reader a votes again later and passes: only the final verdict counts
        ev.append({"kind": "submitted", "at": 2000, "seq": 3, "author": {"account": "a"}})
        ev.append({"kind": "verdict", "at": 2000, "seq": 103, "author": {"kind": "hub"}, "result": "passed"})
        r = count_readers(ev)
        self.assertEqual((r["agree"], r["total"], r["unit"]), (2, 2, "distinct-reader"))

    def test_unmatched_verdict_is_flagged_unseparated(self):
        ev = _timeline("aaaaaaaaaaaa", [("a", "passed")])["task"]["timeline"]["events"]
        ev.append({"kind": "verdict", "at": 9999, "seq": 200, "author": {"kind": "hub"}, "result": "passed"})
        r = count_readers(ev)
        self.assertEqual(r["unit"], "unseparated")
        self.assertIn("not separable", r["flag"])


class SeedAndUpsert(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        self.db = str(self.root / "ocb.db")
        claims = [
            _claim("aaaaaaaaaaa1"),                      # 6/6 settled
            _claim("aaaaaaaaaaa2"),                      # 5/6 investigate
            _claim("aaaaaaaaaaa3"),                      # 6/7 settled
            _claim("aaaaaaaaaaa4"),                      # 5/7 investigate
            _claim("aaaaaaaaaaa5"),                      # no timeline -> unknown
            _claim("aaaaaaaaaaa6", stated=None),         # no stated value
        ]
        timelines = {
            "aaaaaaaaaaa1": _readers(6, 6),
            "aaaaaaaaaaa2": _readers(5, 6),
            "aaaaaaaaaaa3": _readers(6, 7),
            "aaaaaaaaaaa4": _readers(5, 7),
        }
        self.tdir = _write_dumps(self.root, claims, timelines)

    def tearDown(self):
        self.tmp.cleanup()

    def _seed(self):
        return seed_mod.seed(str(self.root), self.db, [str(self.tdir)])

    def _rows(self):
        con = sqlite3.connect(self.db)
        try:
            return {r[0]: r[1:] for r in con.execute(
                "SELECT task_id, status, current_agreement, readers_agree, readers_total, no_stated_value FROM ocb")}
        finally:
            con.close()

    def test_seed_statuses(self):
        s = self._seed()
        self.assertEqual(s["rows"], 6)
        rows = self._rows()
        self.assertEqual(rows["aaaaaaaaaaa1"][0], "settled")
        self.assertEqual(rows["aaaaaaaaaaa2"][0], "investigate")
        self.assertEqual(rows["aaaaaaaaaaa3"][0], "settled")
        self.assertEqual(rows["aaaaaaaaaaa4"][0], "investigate")
        self.assertEqual(rows["aaaaaaaaaaa5"][0], "unknown")
        self.assertIsNone(rows["aaaaaaaaaaa5"][1])
        self.assertEqual(rows["aaaaaaaaaaa2"][1], None)   # reset for fresh readers
        self.assertEqual(rows["aaaaaaaaaaa6"][4], 1)      # flagged no stated value

    def test_reseed_is_idempotent_and_preserves_investigation(self):
        self._seed()
        con = sqlite3.connect(self.db)
        # fresh readers refill an investigate row, and the agents record an investigation with a PIQ
        con.execute("UPDATE ocb SET current_agreement = 0.9 WHERE task_id = 'aaaaaaaaaaa2'")
        con.execute("INSERT INTO investigations (id, paper_id, flagged_rows, investigation_task) "
                    "VALUES ('inv-1', 'PMC0000001', 'rd-aaaaaaaaaaa4', 'task-inv-1')")
        con.execute("INSERT INTO investigation_piqs (investigation_id, piq_task_id) VALUES ('inv-1', 'piq-1')")
        con.commit()
        con.close()
        before = self._rows()
        s = self._seed()
        self.assertEqual(s["inserted"], 0)
        self.assertEqual(s["rows"], 6)
        after = self._rows()
        self.assertEqual(after["aaaaaaaaaaa2"][1], 0.9)          # preserved
        self.assertEqual(after["aaaaaaaaaaa2"][0], "investigate")
        self.assertEqual(before, after)
        con = sqlite3.connect(self.db)
        self.assertEqual(con.execute("SELECT COUNT(*) FROM investigations").fetchone()[0], 1)
        self.assertEqual(con.execute("SELECT COUNT(*) FROM investigation_piqs").fetchone()[0], 1)
        self.assertEqual(con.execute("SELECT COUNT(*) FROM reader_rounds WHERE round = 1").fetchone()[0], 6 + 6 + 7 + 7)
        con.close()

    def test_piq_bang_requires_gg_proof(self):
        self._seed()
        con = sqlite3.connect(self.db)
        con.execute("INSERT INTO investigations (id) VALUES ('inv-1')")
        with self.assertRaises(sqlite3.IntegrityError):
            con.execute("INSERT INTO investigation_piqs (investigation_id, piq_task_id, close_action) VALUES ('inv-1', 'p', '!')")
        con.execute("INSERT INTO investigation_piqs (investigation_id, piq_task_id, close_action, gg_proof) VALUES ('inv-1', 'p', '!', 'gg')")
        con.execute("INSERT INTO investigation_piqs (investigation_id, piq_task_id, close_action) VALUES ('inv-1', 'q', '.')")
        con.close()

    def test_queries_run(self):
        import io
        from ocb import run_queries
        self._seed()
        buf = io.StringIO()
        run_queries.run(self.db, out=buf)
        self.assertIn("synthesis_candidate_triples", buf.getvalue())


class RepoHygiene(unittest.TestCase):
    def test_generated_db_is_gitignored(self):
        root = Path(__file__).resolve().parents[2]
        text = (root / ".gitignore").read_text(encoding="utf-8")
        self.assertIn("ocb/ocb.db", text.split())

    def test_default_dumps_are_outside_the_repo(self):
        root = Path(__file__).resolve().parents[2]
        self.assertFalse(os.path.abspath(seed_mod.DEFAULT_DUMPS).startswith(str(root) + os.sep))


if __name__ == "__main__":
    unittest.main()
