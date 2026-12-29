"""Unit tests for the plain-English six-action (. , ; : ! ?) PDL front-end.

Covers all 9 blockquoted lines in docs/proposals/rd-pdl-walkthrough.md
(sections 4 and 5), all six actions from pdl/DEFINITIONS.md, CLI usage,
and negative cases that must not silently translate to a valid statement.

Created with AI assistance.
"""

from __future__ import annotations

import io
import json
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path

from pdl.cli import main as cli_main
from pdl.pipeline import context_for
from pdl.plain import (
    PlainTranslationError,
    parse_plain,
    translate_plain,
    validate_plain,
)
from pdl.selser import serialize

REPO = Path(__file__).resolve().parents[2]
WALKTHROUGH = REPO / "docs" / "proposals" / "rd-pdl-walkthrough.md"
WALKTHROUGH_LINE_NUMS = (54, 55, 65, 67, 71, 72, 76, 78, 80)


def _walkthrough_line(line_no: int) -> str:
    raw = WALKTHROUGH.read_text(encoding="utf-8").splitlines()[line_no - 1]
    assert raw.startswith("> "), f"walkthrough line {line_no} is not a blockquote: {raw!r}"
    return raw[2:].strip()


class PlainWalkthroughTests(unittest.TestCase):
    def setUp(self):
        self.ctx = context_for(REPO / "layers" / "rd" / "ek.pdl", root=REPO)

    def _assert_translates_and_validates(self, line_no: int):
        text = _walkthrough_line(line_no)
        doc, errors, res = validate_plain(text, layer="rd", ctx=self.ctx, filename=f"walkthrough:{line_no}")
        self.assertEqual(errors, [], f"line {line_no} errors: {[e.format() for e in errors]}")
        self.assertEqual(serialize(doc), res.pdl, f"line {line_no} did not roundtrip byte-identically")
        return doc, res

    def test_walkthrough_01_L72(self):
        doc, _ = self._assert_translates_and_validates(54)
        links = [s for s in doc.statements() if s.kind == "link"]
        self.assertEqual(len(links), 1)
        link = links[0]
        self.assertEqual(link.attrs["id"], "rd:L72")
        self.assertEqual(link.attrs["sign"], "+")
        self.assertEqual(link.attrs["magnitude_text"], "0.5")
        self.assertEqual(link.attrs["witnesses"][0]["source"]["pmid"], "40202345")
        self.assertIn("ALPS index was decreased in mHTT carriers", link.attrs["witnesses"][0]["text"])

    def test_walkthrough_02_L72_reading(self):
        doc, _ = self._assert_translates_and_validates(55)
        readings = [s for s in doc.statements() if s.kind == "reading"]
        self.assertEqual(len(readings), 1)
        self.assertEqual(readings[0].attrs["tag"], "R")
        self.assertEqual(readings[0].attrs["text"], "ALPS is an indirect MRI index, not a flow measurement.")

    def test_walkthrough_03_L75(self):
        doc, _ = self._assert_translates_and_validates(65)
        links = [s for s in doc.statements() if s.kind == "link"]
        self.assertEqual(len(links), 1)
        self.assertEqual(links[0].attrs["id"], "rd:L75")
        self.assertEqual(links[0].attrs["magnitude_text"], "0.4")
        self.assertEqual(links[0].attrs["context"], {"context": "mouse"})

    def test_walkthrough_04_L280_with_inline_reading(self):
        doc, _ = self._assert_translates_and_validates(67)
        links = [s for s in doc.statements() if s.kind == "link"]
        readings = [s for s in doc.statements() if s.kind == "reading"]
        self.assertEqual(len(links), 1)
        self.assertEqual(len(readings), 1)
        self.assertEqual(links[0].attrs["id"], "rd:L280")
        self.assertEqual(links[0].attrs["context"], {"context": "human and pig"})
        self.assertEqual(readings[0].attrs["id"], "rd:L280-reading")

    def test_walkthrough_05_open_question_piq(self):
        doc, _ = self._assert_translates_and_validates(71)
        piqs = [s for s in doc.statements() if s.kind == "piq"]
        self.assertEqual(len(piqs), 1)
        self.assertTrue(piqs[0].attrs["proposition"].endswith("?"))
        self.assertEqual(piqs[0].attrs["seems"], "unclear")

    def test_walkthrough_06_searched(self):
        doc, _ = self._assert_translates_and_validates(72)
        searched = [s for s in doc.statements() if s.kind == "searched"]
        readings = [s for s in doc.statements() if s.kind == "reading"]
        self.assertEqual(len(searched), 1)
        self.assertEqual(searched[0].attrs["in"], "PubMed")
        self.assertEqual(searched[0].attrs["hits"], 7)
        self.assertEqual(searched[0].attrs["session"], "rd/2026-12-15-0952")
        self.assertIn("∧", searched[0].attrs["query"])
        self.assertEqual(len(readings), 1)

    def test_walkthrough_07_L283_negative_phase_and_semicolon_open_note(self):
        doc, res = self._assert_translates_and_validates(76)
        links = [s for s in doc.statements() if s.kind == "link"]
        self.assertEqual(len(links), 1)
        self.assertEqual(links[0].attrs["id"], "rd:L283")
        self.assertEqual(links[0].attrs["sign"], "-")
        self.assertEqual(links[0].attrs["magnitude_text"], "0.4")
        self.assertTrue(any(n.code == "semicolon-open" for n in res.notes))

    def test_walkthrough_08_L294_ratio_colon_and_trailing_period(self):
        doc, _ = self._assert_translates_and_validates(78)
        links = [s for s in doc.statements() if s.kind == "link"]
        self.assertEqual(len(links), 1)
        self.assertEqual(links[0].attrs["id"], "rd:L294")
        self.assertEqual(links[0].attrs["verb"], "v:state")  # CSF:plasma is not an action colon
        self.assertEqual(links[0].attrs["magnitude_text"], "0.2")

    def test_walkthrough_09_L300_two_quotes(self):
        doc, _ = self._assert_translates_and_validates(80)
        links = [s for s in doc.statements() if s.kind == "link"]
        self.assertEqual(len(links), 1)
        self.assertEqual(links[0].attrs["id"], "rd:L300")
        self.assertEqual(len(links[0].attrs["witnesses"]), 2)
        self.assertEqual(links[0].attrs["context"], {"context": "human trial"})

    def test_walkthrough_all_nine_combined(self):
        combined = "\n".join(_walkthrough_line(ln) for ln in WALKTHROUGH_LINE_NUMS)
        doc, errors, res = validate_plain(combined, layer="rd", ctx=self.ctx, filename="walkthrough-all")
        self.assertEqual(errors, [], f"combined errors: {[e.format() for e in errors]}")
        self.assertEqual(serialize(doc), res.pdl)
        self.assertEqual(res.statement_count, 14)
        # Line 55 attaches as L72-reading when following L72
        reading_ids = [s.attrs["id"] for s in doc.statements() if s.kind == "reading"]
        self.assertIn("rd:L72-reading", reading_ids)


class PlainSixActionsTests(unittest.TestCase):
    def test_comma_is_commutative(self):
        a = 'L10. Mutant HTT impairs clearance, r = 0.5, mouse. [P] PMID 12345: "quote"'
        b = 'L10. mouse, r = 0.5, Mutant HTT impairs clearance. [P] PMID 12345: "quote"'
        doc_a, err_a, _ = validate_plain(a, layer="rd")
        doc_b, err_b, _ = validate_plain(b, layer="rd")
        self.assertEqual(err_a, [])
        self.assertEqual(err_b, [])
        la = [s for s in doc_a.statements() if s.kind == "link"][0]
        lb = [s for s in doc_b.statements() if s.kind == "link"][0]
        self.assertEqual(la.attrs["sign"], lb.attrs["sign"])
        self.assertEqual(la.attrs["magnitude_text"], lb.attrs["magnitude_text"])
        self.assertEqual(la.attrs["context"], lb.attrs["context"])

    def test_colon_opens_consequence_or_correlation(self):
        src = 'L11. Mutant HTT expression: lower DTI-ALPS index, r = 0.5, human. [P] PMID 40202345: "decreased"'
        doc, errors, _ = validate_plain(src, layer="rd")
        self.assertEqual(errors, [])
        link = [s for s in doc.statements() if s.kind == "link"][0]
        self.assertEqual(link.attrs["verb"], "v:correlate")
        self.assertEqual(link.attrs["subject"], "ek:rd:l11-premise")
        self.assertEqual(link.attrs["object"], "ek:rd:l11-consequence")

    def test_bang_states_with_witness(self):
        src = 'L12! Glymphatic clearance moves mHTT into CSF, r = 0.4, mouse! [P] PMID 33310753: "clears"'
        doc, errors, _ = validate_plain(src, layer="rd")
        self.assertEqual(errors, [])
        link = [s for s in doc.statements() if s.kind == "link"][0]
        self.assertEqual(link.attrs["id"], "rd:L12")
        self.assertEqual(link.attrs["sign"], "+")
        self.assertEqual(link.attrs["magnitude_text"], "0.4")

    def test_question_mark_without_open_suffix(self):
        src = "Does branaplam alter plasma mHTT protein?"
        doc, errors, _ = validate_plain(src, layer="rd")
        self.assertEqual(errors, [])
        piq = [s for s in doc.statements() if s.kind == "piq"][0]
        self.assertEqual(piq.attrs["proposition"], src)

    def test_author_witness_A_tag(self):
        src = 'L13. A period ends a PDL sentence, r = 1, human. [A] COMMIT 6158f5d pdl/DEFINITIONS.md: "A . should be the end of a PDL sentence and nothing more."'
        doc, errors, _ = validate_plain(src, layer="council")
        self.assertEqual(errors, [])
        link = [s for s in doc.statements() if s.kind == "link"][0]
        self.assertEqual(link.attrs["witnesses"][0]["tag"], "A")
        self.assertEqual(link.attrs["witnesses"][0]["kind"], "author_words")


class PlainNegativeTests(unittest.TestCase):
    def test_rejects_unwitnessed_claim(self):
        with self.assertRaises(PlainTranslationError):
            translate_plain("L99. Aspirin lowers mHTT, r = 0.5, human.")

    def test_rejects_unwitnessed_bang(self):
        with self.assertRaises(PlainTranslationError):
            translate_plain("Aspirin lowers mHTT!")

    def test_rejects_missing_confidence_never_invents_plus_one(self):
        with self.assertRaises(PlainTranslationError):
            translate_plain('L99. Aspirin lowers mHTT, human. [P] PMID 12345: "quote"')

    def test_rejects_non_numeric_confidence(self):
        with self.assertRaises(PlainTranslationError):
            translate_plain('L99. Aspirin lowers mHTT, r = high, human. [P] PMID 12345: "quote"')

    def test_gate_rejects_out_of_bounds_confidence(self):
        _, errors, _ = validate_plain('L99. Aspirin lowers mHTT, r = 1.5, human. [P] PMID 12345: "quote"')
        self.assertTrue(any(e.code == "magnitude-bounds" for e in errors))

    def test_gate_rejects_R_only_witness_on_signed_claim(self):
        _, errors, _ = validate_plain('L99. Aspirin lowers mHTT, r = 0.5, human. [R] note: "just a reading"')
        self.assertTrue(any(e.code == "signed-needs-witness" for e in errors))

    def test_gate_rejects_malformed_pmid(self):
        _, errors, _ = validate_plain('L99. Aspirin lowers mHTT, r = 0.5, human. [P] PMID abc: "quote"')
        self.assertTrue(any(e.code == "invalid-source" for e in errors))

    def test_gate_rejects_duplicate_link_ids(self):
        src = (
            'L99. Claim one, r = 0.5, human. [P] PMID 12345: "q1"\n'
            'L99. Claim two, phase no, r = 0.5, human. [P] PMID 12346: "q2"'
        )
        _, errors, _ = validate_plain(src)
        self.assertTrue(any(e.code == "duplicate-id" for e in errors))

    def test_rejects_witness_without_quote(self):
        with self.assertRaises(PlainTranslationError):
            translate_plain("L99. Claim, r = 0.5. [P] PMID 12345:")

    def test_rejects_unterminated_quote(self):
        with self.assertRaises(PlainTranslationError):
            translate_plain('L99. Claim, r = 0.5. [P] PMID 12345: "unterminated')

    def test_rejects_question_with_signed_witness(self):
        with self.assertRaises(PlainTranslationError):
            translate_plain('L99. Does X cause Y, r = 0.5? [P] PMID 12345: "quote"')

    def test_rejects_searched_without_hits(self):
        with self.assertRaises(PlainTranslationError):
            translate_plain("Searched: PubMed `huntingtin AND CSF`, none found.")

    def test_rejects_searched_without_query_delimiters(self):
        with self.assertRaises(PlainTranslationError):
            translate_plain("Searched: PubMed huntingtin, 0 hits.")

    def test_rejects_unstructured_prose(self):
        with self.assertRaises(PlainTranslationError):
            translate_plain("Just some random plain English sentence.")

    def test_rejects_missing_sentence_terminator(self):
        with self.assertRaises(PlainTranslationError):
            translate_plain('L99. Claim without dot, r = 0.5 [P] PMID 12345: "quote"')


class PlainCliTests(unittest.TestCase):
    def test_cli_plain_translate_and_validate(self):
        text = "\n".join(_walkthrough_line(ln) for ln in WALKTHROUGH_LINE_NUMS) + "\n"
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "walkthrough.plain.pdl"
            p.write_text(text, encoding="utf-8")

            out_buf, err_buf = io.StringIO(), io.StringIO()
            with redirect_stdout(out_buf), redirect_stderr(err_buf):
                rc = cli_main(["plain", str(p), "--layer", "rd"])
            self.assertEqual(rc, 0)
            self.assertIn("LINK rd:L72 : +0.5", out_buf.getvalue())
            self.assertIn("semicolon-open", err_buf.getvalue())

            out_v, err_v = io.StringIO(), io.StringIO()
            with redirect_stdout(out_v), redirect_stderr(err_v):
                rc_v = cli_main(["plain", str(p), "--layer", "rd", "--validate", "--repo", str(REPO), "--format", "json"])
            self.assertEqual(rc_v, 0)
            payload = json.loads(out_v.getvalue())
            self.assertEqual(payload["status"], 200)
            self.assertEqual(payload["detail"], "0 error(s)")

    def test_cli_plain_returns_1_on_invalid_input(self):
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "bad.plain.pdl"
            p.write_text("Unwitnessed claim!\n", encoding="utf-8")
            out_buf, err_buf = io.StringIO(), io.StringIO()
            with redirect_stdout(out_buf), redirect_stderr(err_buf):
                rc = cli_main(["plain", str(p)])
            self.assertEqual(rc, 1)
            self.assertIn("missing a [P] or [A] source witness", err_buf.getvalue())


if __name__ == "__main__":
    unittest.main()
