"""Unit tests for the OpenGoat <-> PDL bridge sidecar (pdl/bridge.py).

Fixtures in pdl/tests/fixtures/og/ are small excerpts copied from saved rd
dumps (passed-claims.json, mine-all.txt, a kids/ hunt row, board-all.json).
The bridge emits undecided '?' statements only; a passed hand-in is never
emitted as a signed LINK, because the dumps carry no confidence, no
sign-deciding rule, and only a relation word.

Created with AI assistance.
"""

from __future__ import annotations

import io
import json
import re
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path

from pdl import bridge
from pdl.cli import main as cli_main

REPO = Path(__file__).resolve().parents[2]
FIX = Path(__file__).resolve().parent / "fixtures" / "og"

SIGNED_LINK = re.compile(r"^LINK \S+ : [+-]")


def _items(name, kind="auto", **kw):
    k, data = bridge.load_dump(str(FIX / name), kind)
    return k, bridge.map_dump(k, data, **kw)


def _codes(item):
    return {f.code for f in item.flags}


def _gate(items):
    doc_text = bridge.build_document(items)
    doc, unowned, err = bridge.gate(doc_text, items, repo=str(REPO))
    return doc_text, doc, unowned, err


class HandinTests(unittest.TestCase):
    def setUp(self):
        _, rows = bridge.load_dump(str(FIX / "mine.txt"), "mine")
        self.verdicts = bridge.index_verdicts(rows)
        _, self.items = _items("handins.json", verdicts=self.verdicts)
        self.by_id = {it.item_id: it for it in self.items}

    def test_well_formed_handin_maps_to_valid_undecided_statements(self):
        it = self.by_id["0205100063b8"]
        self.assertEqual(it.verdict, "passed")
        self.assertIn("? ek:rd:rxcui-1191 ek:rd:hgnc-7553 ;", it.statements)
        witness = [s for s in it.statements if s.startswith("LINK ")]
        self.assertEqual(len(witness), 1)
        self.assertIn(" : ? (ek:rd:pmc-9620658, v:state, ek:rd:claim-0205100063b8)", witness[0])
        self.assertIn('WITNESS [P] source_quote PMC 9620658 @1227..1334 "', witness[0])
        self.assertEqual(it.status, "flagged")
        self.assertTrue({"verb-synset-open", "sign-rule-open", "magnitude-missing"} <= _codes(it))
        text, doc, unowned, err = _gate(self.items)
        self.assertIsNone(err)
        self.assertEqual(unowned, [])
        self.assertEqual([f.format() for f in doc.findings if f.severity == "error"], [])

    def test_no_signed_link_is_ever_emitted(self):
        text, _, _, _ = _gate(self.items)
        for line in text.splitlines():
            self.assertIsNone(SIGNED_LINK.match(line), line)
            self.assertFalse(re.match(r"^[+-][0-9]|^[+-] ", line), line)

    def test_not_stated_without_quote_reports_missing_witness_quote(self):
        it = self.by_id["02802385e74a"]
        self.assertIn("? ek:rd:hgnc-7127 ek:rd:orpha-443909 ;", it.statements)
        self.assertFalse(any(s.startswith("LINK ") for s in it.statements))
        self.assertIn("witness-quote-missing", _codes(it))
        self.assertEqual(it.candidate.get("sign_candidate"), "- or ?")

    def test_missing_paper_is_reported(self):
        it = self.by_id["971c08af4c2f"]
        self.assertIn("witness-paper-missing", _codes(it))
        self.assertFalse(any("WITNESS" in s for s in it.statements))
        self.assertNotEqual(it.status, "ok")

    def test_null_answer_is_reported(self):
        it = self.by_id["0a0ca265e4a2"]
        self.assertIn("answer-missing", _codes(it))
        self.assertNotEqual(it.status, "ok")

    def test_counter_handin_is_reported_not_mapped_to_link(self):
        it = self.by_id["6fc02abf5879"]
        self.assertIn("kind-not-a-link", _codes(it))
        self.assertFalse(any(s.startswith("?") or s.startswith("LINK") for s in it.statements))

    def test_missing_endpoints_are_reported(self):
        _, items = _items("handin-missing-endpoints.json")
        it = items[0]
        self.assertIn("endpoints-missing", _codes(it))
        self.assertFalse(any(s.startswith("?") for s in it.statements))
        self.assertIn("verdict-not-in-record", _codes(it))


class MineJoinTests(unittest.TestCase):
    def test_mine_alone_reports_missing_body(self):
        _, items = _items("mine.txt", "mine", only_passed=True)
        codes = [c for it in items for c in _codes(it)]
        self.assertEqual(codes.count("hand-in-body-missing"), 5)
        self.assertEqual(codes.count("not-a-hand-in"), 3)
        self.assertTrue(all(it.status == "unmapped" for it in items))

    def test_mine_joined_with_claims(self):
        _, data = bridge.load_dump(str(FIX / "handins.json"), "handin")
        _, items = _items("mine.txt", "mine", claims=bridge.index_claims(data), only_passed=True)
        mapped = [it for it in items if it.statements]
        self.assertEqual(len(mapped), 5)
        self.assertTrue(all(it.verdict == "passed" for it in mapped))


class RowTests(unittest.TestCase):
    def test_hunt_row_is_piq_candidate_not_written(self):
        k, items = _items("hunt-row.json")
        self.assertEqual(k, "row")
        it = items[0]
        self.assertEqual(it.kind, "hunt")
        self.assertEqual(it.statements, [])
        self.assertTrue(it.candidate["proposition"].startswith("Propose a chain from an approved drug to ORPHA:300895"))
        self.assertTrue({"piq-fixed-missing", "piq-seems-missing", "piq-check-missing"} <= _codes(it))
        self.assertEqual(it.status, "unmapped")

    def test_hunt_row_piq_written_only_when_caller_supplies_clauses(self):
        _, items = _items("hunt-row.json", piq={"fixed": "caller", "seems": "unclear", "check": "caller"})
        it = items[0]
        self.assertTrue(it.statements[0].startswith("PIQ PIQ:rd-09fc51d952fa : "))
        self.assertIn("piq-clauses-caller-supplied", _codes(it))
        _, doc, unowned, err = _gate(items)
        self.assertIsNone(err)
        self.assertEqual([f for f in doc.findings if f.severity == "error"], [])

    def test_board_task_is_piq_candidate(self):
        k, items = _items("board.json")
        self.assertEqual(k, "board")
        self.assertEqual(items[0].statements, [])
        self.assertIn("piq-check-missing", _codes(items[0]))


class CliTests(unittest.TestCase):
    def _run(self, argv):
        out, err = io.StringIO(), io.StringIO()
        with redirect_stdout(out), redirect_stderr(err):
            code = cli_main(argv)
        return code, out.getvalue(), err.getvalue()

    def test_cli_json_report(self):
        code, out, _ = self._run([
            "og-validate", str(FIX / "handins.json"), "--verdicts", str(FIX / "mine.txt"),
            "--passed-only", "--format", "json",
        ])
        self.assertEqual(code, 0)
        body = json.loads(out)
        self.assertEqual(body["items"], 5)
        self.assertEqual(body["gate_errors"], 0)
        self.assertEqual(body["status"]["ok"], 0)

    def test_cli_text_report(self):
        code, out, _ = self._run(["og-validate", str(FIX / "hunt-row.json")])
        self.assertEqual(code, 0)
        self.assertIn("piq-fixed-missing", out)
        self.assertIn("non-blocking sidecar", out)


if __name__ == "__main__":
    unittest.main()
