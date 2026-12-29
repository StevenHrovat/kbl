"""Tests for the PDL v1 parser, selective serializer, gates, and HTML adapter.

Created with AI assistance.
"""

from __future__ import annotations

import json
import subprocess
import sys
import unittest
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
if str(REPO) not in sys.path:
    sys.path.insert(0, str(REPO))

from pdl.audit import refuse_hard_delete
from pdl.commands import Document, add_record, resource_name, retract, supersede
from pdl.concurrency import document_etag
from pdl.html_adapter import from_html, to_html
from pdl.ir import SCHEMA_VERSION, CollapseError, Node, ParseError
from pdl.problem import Problem
from pdl.parser import parse, read_source
from pdl.passes.ek_bind import ek_bind, resolve_label
from pdl.passes.piq_collapse import apply_collapse
from pdl.pipeline import analyse, context_for, repo_pdl_files
from pdl.selser import add_witness, serialize, set_text
from pdl.tokenize import tokenize
from pdl.transform import expand_compacts

PIN = (
    "E0 PIN oewn-2025 SHA256 "
    "9ca6d1dcb75f822fdd66617f7d9da48142ace38dd544d6ad5e2feca1674ad3fe ;\n"
)


def errors(doc):
    return [f for f in doc.findings if f.severity == "error"]


def codes(doc, severity=None):
    return {f.code for f in doc.findings if severity is None or f.severity == severity}


class TokenizerTests(unittest.TestCase):
    def test_phase_comment_and_hash_stay_whole(self):
        src = (
            'LINK rd:L1 : +0.5 (e0:glass, v:impair, e0:brittleness) ; -- note\n'
            "EK rd OVER E0 @oewn-2025 HASH <not-computed> {\n"
        )
        texts = [t.text for t in tokenize(src) if t.kind != "eof"]
        self.assertEqual(
            texts[:16],
            ["LINK", "rd", ":", "L1", ":", "+", "0.5", "(", "e0", ":", "glass",
             ",", "v", ":", "impair", ","],
        )
        self.assertIn("<not-computed>", texts)
        self.assertNotIn("note", texts)

    def test_sha256_is_one_token(self):
        src = PIN
        digest = [t for t in tokenize(src) if t.kind != "eof"][-2]
        self.assertEqual(len(digest.text), 64)
        self.assertEqual(digest.kind, "word")

    def test_escaped_quote_stays_inside_the_string(self):
        src = r'"Author said \"verbatim\" here." ;'
        tok = tokenize(src)[0]
        self.assertEqual(tok.kind, "string")
        self.assertEqual(tok.value, 'Author said "verbatim" here.')
        self.assertIn(r'\"verbatim\"', tok.text)


class RealFileTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.files = repo_pdl_files(REPO)
        cls.sources = {p: read_source(p) for p in cls.files}

    def test_repo_has_the_known_pdl_files(self):
        names = {p.relative_to(REPO).as_posix() for p in self.files}
        self.assertIn("layers/rd/ek.pdl", names)
        self.assertIn("layers/pnp/ek.pdl", names)
        self.assertIn("layers/council/ek.pdl", names)
        self.assertIn("layers/pnp/o1-lclb036.pdl", names)
        self.assertIn("e0/pin.pdl", names)

    def test_parse_and_byte_roundtrip(self):
        for path, src in self.sources.items():
            doc = parse(src, filename=str(path))
            self.assertEqual(serialize(doc), src, path)

    def test_dirty_statements_still_rebuild_byte_for_byte(self):
        """Marking every statement dirty, without editing it, splices back to the source."""
        from pdl.ir import mark_dirty
        for path, src in self.sources.items():
            doc = parse(src, filename=str(path))
            for stmt in doc.children:
                mark_dirty(stmt)
            self.assertTrue(doc.dirty)
            self.assertEqual(serialize(doc), src, path)

    def test_statement_counts(self):
        def load(rel):
            path = REPO / rel
            return parse(self.sources[path], filename=str(path))

        rd = load("layers/rd/ek.pdl")
        self.assertEqual([t["id"] for t in rd.statements()[0].attrs["terms"]], [
            "ek:rd:pgj2", "ek:rd:p26s-asm", "ek:rd:proteasome",
        ])
        pnp = load("layers/pnp/ek.pdl")
        self.assertEqual(len(pnp.statements()[0].attrs["terms"]), 10)
        council = load("layers/council/ek.pdl")
        self.assertEqual(
            [t["id"] for t in council.statements()[0].attrs["terms"]],
            ["ek:council:db", "ek:council:gg", "ek:council:bb"],
        )
        self.assertEqual(
            council.statements()[0].attrs["terms"][0]["definition"]["commit"],
            "gravity@e887d8b",
        )
        o1 = load("layers/pnp/o1-lclb036.pdl")
        kinds = [s.kind for s in o1.statements()]
        self.assertEqual(kinds.count("link"), 4)
        self.assertEqual(kinds.count("reading"), 3)
        self.assertEqual(kinds.count("piq"), 1)
        ref = load("layers/ref/cmos-reference-reading.pdl")
        self.assertEqual(sum(1 for s in ref.statements() if s.kind == "reading"), 6)

    def test_validate_real_files_has_no_errors(self):
        for path in self.files:
            doc = parse(self.sources[path], filename=str(path))
            analyse(doc, context_for(path))
            self.assertEqual(errors(doc), [], f"{path}: {[e.format() for e in errors(doc)]}")
            self.assertEqual(doc.meta.g0["id"], "G0-b992de3723fa")
            self.assertTrue(doc.meta.g0["record_ok"])

    def test_rd_ek_is_def_open_and_hash_open(self):
        path = REPO / "layers/rd/ek.pdl"
        doc = parse(self.sources[path], filename=str(path))
        analyse(doc, context_for(path))
        self.assertIn("def-open", codes(doc, "open"))
        self.assertIn("ek-hash-open", codes(doc, "open"))
        self.assertTrue(doc.find_id("ek:rd:proteasome").meta.def_open)

    def test_pin_cites_the_real_root(self):
        path = REPO / "e0/pin.pdl"
        doc = parse(self.sources[path], filename=str(path))
        analyse(doc, context_for(path))
        self.assertEqual(doc.meta.g0["cited"], ["G0-b992de3723fa"])
        self.assertTrue(doc.meta.g0["verified"])
        self.assertEqual(doc.meta.g0_id, "G0-b992de3723fa")


class SelserTests(unittest.TestCase):
    def setUp(self):
        self.path = REPO / "layers/pnp/o1-lclb036.pdl"
        self.src = read_source(self.path)

    def test_editing_one_reading_keeps_author_quotes(self):
        doc = parse(self.src, filename=str(self.path))
        author = doc.find_id("pnp:o1-definition")
        other = doc.find_id("pnp:o1-ask")
        target = doc.find_id("pnp:vbox-through-line")
        raw_author = self.src[author.span[0]:author.span[1]]
        raw_other = self.src[other.span[0]:other.span[1]]
        raw_quote = self.src[author.attrs["text_node"].span[0]:author.attrs["text_node"].span[1]]
        self.assertIn(r'\"O1\"', raw_quote)
        set_text(target, "REPLACED-READING")
        out = serialize(doc)
        self.assertTrue(out.startswith(self.src[:target.span[0]]))
        self.assertTrue(out.endswith(self.src[target.span[1]:]))
        self.assertIn(raw_author, out)
        self.assertIn(raw_other, out)
        self.assertIn(raw_quote, out)
        self.assertNotIn("L-clb-036 read as a vBox", out)
        again = parse(out)
        self.assertEqual(again.find_id("pnp:vbox-through-line").attrs["text"], "REPLACED-READING")
        self.assertEqual(again.find_id("pnp:o1-definition").attrs["text"], author.attrs["text"])
        self.assertIn('"O1"', again.find_id("pnp:o1-definition").attrs["text"])

    def test_adding_a_witness_keeps_the_old_quote_bytes(self):
        doc = parse(self.src, filename=str(self.path))
        link = doc.find_id("pnp:root-bridge")
        witness = next(c for c in link.children if c.kind == "witness")
        raw_witness = self.src[witness.span[0]:witness.span[1]]
        self.assertIn("O1 ↔ completeConstants", raw_witness)
        author = doc.find_id("pnp:o1-definition")
        raw_author = self.src[author.span[0]:author.span[1]]
        add_witness(
            link, tag="P", kind="check", text="an added [P] check",
            source={"form": "commit", "commit": "abc123", "path": "notes.md"},
        )
        out = serialize(doc)
        self.assertTrue(out.startswith(self.src[:link.span[0]]))
        self.assertTrue(out.endswith(self.src[link.span[1]:]))
        self.assertIn(raw_witness, out)
        self.assertIn(raw_author, out)
        again = parse(out)
        tags = [w["tag"] for w in again.find_id("pnp:root-bridge").attrs["witnesses"]]
        self.assertEqual(tags, ["P", "P"])
        self.assertEqual(again.find_id("pnp:root-bridge").attrs["witnesses"][1]["text"], "an added [P] check")


class GateTests(unittest.TestCase):
    def test_gates_catch_the_v041_failures_and_leave_say_inert(self):
        src = PIN + """
VERB v:impair = SENSE oewn-00263767-v ARGS (agent, process) ;
EK rd OVER E0 @oewn-2025 HASH <not-computed> {
  TERM ek:rd:pgj2 = "prostaglandin J2 (PGJ2)" DEF NOT_WRITTEN ;
  TERM ek:rd:p26s-asm = "26S proteasome assembly and activity" DEF PMID 16737963 ;
}
READING rd:lens BY [A] steven AT "2026-12-10" "Author said \\"verbatim\\" here." ;
SAY opus ON rd:L41 [R] "I think the sign should flip to -0.9 and the PIQ should collapse." ;
COUNT ON rd:L41 [R] holders: 3, rank: 1, of: 3, headroom: "none known" ;
LINK rd:L41 : +0.5 (ek:rd:pgj2, v:impair, ek:rd:p26s-asm)
  WITNESS [P] source_quote PMID 16737963 "We demonstrate that PGJ2 impairs assembly." ;
LINK rd:only-r : +0.4 (ek:rd:pgj2, v:impair, ek:rd:p26s-asm)
  WITNESS [R] reading "just a reading" ;
LINK rd:too-sure : +1.5 (ek:rd:pgj2, v:impair, ek:rd:p26s-asm)
  WITNESS [P] source_quote PMID 1 "x" ;
LINK rd:zero : +0 (ek:rd:pgj2, v:impair, ek:rd:p26s-asm)
  WITNESS [A] author_words "no source here" ;
LINK rd:echo : +0.2 (ek:rd:pgj2, v:impair, ek:rd:p26s-asm)
  WITNESS [A] author_words COMMIT abc file.md "verbatim author"
  ECHO reflection_of rd:L41 EXTRA_R 0.2 "note" ;
LINK rd:open : ? (ek:rd:missing, v:impair, ek:rd:p26s-asm) ;
"""
        doc = parse(src)
        before = {
            s.attrs["id"]: (s.attrs["sign"], s.attrs["magnitude"])
            for s in doc.statements() if s.kind == "link"
        }
        analyse(doc, context_for(REPO / "e0/pin.pdl"))
        after = {
            s.attrs["id"]: (s.attrs["sign"], s.attrs["magnitude"])
            for s in doc.statements() if s.kind == "link"
        }
        self.assertEqual(before, after)
        say = next(s for s in doc.statements() if s.kind == "say")
        self.assertEqual(say.meta.ring, "GG")
        self.assertFalse(say.meta.can_change_sign)
        self.assertFalse(say.meta.can_collapse)
        self.assertFalse(say.meta.can_witness)
        self.assertIn("gg-inert", codes(doc, "info"))
        self.assertIn("signed-needs-witness", codes(doc, "error"))
        self.assertIn("magnitude-bounds", codes(doc, "error"))
        self.assertIn("a-witness-source", codes(doc, "error"))
        self.assertIn("echo-extra-r", codes(doc, "error"))
        self.assertIn("magnitude-zero", codes(doc, "warning"))
        self.assertIn("def-open", codes(doc, "open"))
        self.assertIn("ek-unresolved", codes(doc))
        # The signed, sourced link is not itself an error.
        good = doc.find_id("rd:L41")
        self.assertEqual(good.attrs["sign"], "+")
        self.assertNotIn(
            "signed-needs-witness",
            {f.code for f in doc.findings if f.node_id == "rd:L41"},
        )

    def test_searched_does_not_make_a_minus(self):
        src = PIN + """
VERB v:impair = SENSE oewn-00263767-v ARGS (agent, process) ;
EK rd OVER E0 @oewn-2025 HASH <not-computed> {
  TERM ek:rd:pgj2 = "pgj2" DEF NOT_WRITTEN ;
  TERM ek:rd:p26s-asm = "asm" DEF NOT_WRITTEN ;
}
SEARCHED (ek:rd:pgj2, v:impair, ek:rd:p26s-asm) IN pubmed QUERY "pgj2" HITS 0 ;
LINK rd:neg : -0.5 (ek:rd:pgj2, v:impair, ek:rd:p26s-asm)
  WITNESS [R] reading "searched, not found" ;
"""
        doc = parse(src)
        analyse(doc, context_for(REPO / "e0/pin.pdl"))
        self.assertIn("searched-not-falsity", codes(doc, "error"))
        self.assertIn("signed-needs-witness", codes(doc, "error"))
        self.assertEqual(doc.find_id("rd:neg").attrs["sign"], "-")

    def test_collapse_target_must_be_a_signed_link(self):
        src = PIN + """
PIQ PIQ:demo : "one proposition"
  FIXED "it exists today"
  SEEMS viable
  CHECK "one step"
  COLLAPSED TO rd:missing ;
"""
        doc = parse(src)
        analyse(doc, context_for(REPO / "e0/pin.pdl"))
        self.assertIn("collapse-target", codes(doc, "error"))

    def test_answer_embedding_is_a_gate_stamp(self):
        src = PIN + """
VERB v:impair = SENSE oewn-00263767-v ARGS (agent, process) ;
EK rd OVER E0 @oewn-2025 HASH <not-computed> {
  TERM ek:rd:pgj2 = "pgj2" DEF NOT_WRITTEN ;
  TERM ek:rd:p26s-asm = "asm" DEF PMID 1 ;
}
READING rd:viable BY [R] moin "a reading" ;
PIQ PIQ:demo : "p"
  FIXED "f"
  SEEMS viable
  CHECK "c"
  COLLAPSED TO rd:yes
  FROM READING rd:viable ;
LINK rd:yes : +0.5 (ek:rd:pgj2, v:impair, ek:rd:p26s-asm)
  WITNESS [P] source_quote PMID 1 "quoted" ;
ANSWER gg:demo OF PIQ:demo FROM READING rd:viable LINK rd:yes EMBEDDING RESOLVED ;
"""
        doc = parse(src)
        analyse(doc, context_for(REPO / "e0/pin.pdl"))
        self.assertIn("embedding-stamp", codes(doc, "error"))
        self.assertEqual(doc.find_id("gg:demo").meta.embedding, "DEF_OPEN")


class CollapseTests(unittest.TestCase):
    def fixture(self):
        src = PIN + r"""
VERB v:impair = SENSE oewn-00263767-v ARGS (agent, process) ;
EK rd OVER E0 @oewn-2025 HASH <not-computed> {
  TERM ek:rd:pgj2 = "prostaglandin J2 (PGJ2)" DEF NOT_WRITTEN ;
  TERM ek:rd:p26s-asm = "26S proteasome assembly and activity" DEF NOT_WRITTEN ;
}
READING rd:lens BY [A] steven AT "2026-12-10 22:30" "Author said \"verbatim\" here." ;
READING rd:viable BY [R] moin AT "2026-12-11" "A viable reading." ;
PIQ PIQ:demo : "pgj2 impairs assembly"
  FIXED "a published measurement exists"
  SEEMS viable
  CHECK "read the paper"
  FROM READING rd:viable ;
LINK rd:L41 : +0.5 (ek:rd:pgj2, v:impair, ek:rd:p26s-asm)
  WITNESS [P] source_quote PMID 16737963 "We demonstrate that PGJ2 impairs assembly."
  WITNESS [A] author_words COMMIT abc notes.md "Author said \"verbatim\" here."
  GIVEN PIQ:demo ;
"""
        return parse(src)

    def test_refuse_reading_tag_and_leave_the_document(self):
        doc = self.fixture()
        with self.assertRaises(CollapseError):
            apply_collapse(
                doc, piq="PIQ:demo", sign="+", magnitude=0.5, link_id="rd:new",
                subject="ek:rd:pgj2", verb="v:impair", object="ek:rd:p26s-asm",
                witness={"tag": "R", "kind": "reading", "text": "no"},
            )
        self.assertEqual(serialize(doc), doc.source)
        self.assertFalse(doc.dirty)

    def test_quarter_turn_keeps_author_bytes_and_stamps_the_answer(self):
        doc = self.fixture()
        ek_bind(doc, context_for(REPO / "e0/pin.pdl"))
        author = doc.find_id("rd:lens")
        raw_author = doc.source[author.span[0]:author.span[1]]
        link = doc.find_id("rd:L41")
        raw_link = doc.source[link.span[0]:link.span[1]]
        raw_a_witness = doc.source[
            next(c for c in link.children if c.kind == "witness" and c.attrs["tag"] == "A").span[0]:
            next(c for c in link.children if c.kind == "witness" and c.attrs["tag"] == "A").span[1]
        ]
        self.assertIn(r'\"verbatim\"', raw_a_witness)
        apply_collapse(
            doc, piq="PIQ:demo", sign="+", magnitude=0.5, link_id="rd:collapsed",
            subject="ek:rd:pgj2", verb="v:impair", object="ek:rd:p26s-asm",
            witness={"tag": "P", "kind": "check", "text": "the paper says so",
                     "source": {"form": "pmid", "pmid": "16737963"}},
            by="gate", at="2026-12-18",
        )
        self.assertTrue(doc.find_id("PIQ:demo").meta.quarter_turn)
        self.assertEqual(doc.find_id("PIQ:demo").meta.piq_state, "collapsed_true")
        self.assertFalse(doc.find_id("rd:L41").meta.held)
        self.assertEqual(doc.find_id("rd:L41").meta.voting_phase, "+")
        self.assertEqual(doc.find_id("rd:L41").attrs["sign"], "+")
        out = serialize(doc)
        self.assertIn(raw_author, out)
        self.assertIn(raw_link, out)
        self.assertIn(raw_a_witness, out)
        again = parse(out)
        self.assertEqual(again.find_id("PIQ:demo").attrs["collapsed_to"], "rd:collapsed")
        collapsed = again.find_id("rd:collapsed")
        self.assertEqual(collapsed.attrs["sign"], "+")
        self.assertEqual(collapsed.attrs["magnitude"], 0.5)
        self.assertEqual(again.find_id("gg:demo").attrs["embedding"], "DEF_OPEN")
        self.assertEqual(again.find_id("gg:demo").meta.ring, "GG")
        with self.assertRaises(CollapseError):
            apply_collapse(
                again, piq="PIQ:demo", sign="-", magnitude=0.2, link_id="rd:other",
                subject="ek:rd:pgj2", verb="v:impair", object="ek:rd:p26s-asm",
                witness={"tag": "P", "kind": "check", "text": "again",
                         "source": {"form": "pmid", "pmid": "1"}},
            )

    def test_false_collapse_holds_dependants_without_flipping_the_sign(self):
        doc = self.fixture()
        ek_bind(doc, context_for(REPO / "e0/pin.pdl"))
        raw_link = doc.source[doc.find_id("rd:L41").span[0]:doc.find_id("rd:L41").span[1]]
        apply_collapse(
            doc, piq="PIQ:demo", sign="-", magnitude=0.4, link_id="rd:no",
            subject="ek:rd:pgj2", verb="v:impair", object="ek:rd:p26s-asm",
            witness={"tag": "A", "kind": "author_words", "text": "Steven said no",
                     "source": {"form": "commit", "commit": "abc", "path": "chat.md"}},
        )
        held = doc.find_id("rd:L41")
        self.assertTrue(held.meta.held)
        self.assertEqual(held.meta.voting_phase, "?")
        self.assertEqual(held.attrs["sign"], "+")
        self.assertFalse(held.dirty)
        out = serialize(doc)
        self.assertIn(raw_link, out)
        self.assertEqual(doc.find_id("PIQ:demo").meta.piq_state, "collapsed_false")


class BindingAndRootTests(unittest.TestCase):
    def test_explicit_ids_are_not_rewritten_and_labels_collide(self):
        src = PIN + """
EK rd OVER E0 @oewn-2025 HASH <not-computed> {
  TERM ek:rd:proteasome = "proteasome" DEF NOT_WRITTEN ;
  TERM ek:rd:pgj2 = "prostaglandin J2 (PGJ2)" DEF NOT_WRITTEN ;
}
"""
        doc = parse(src)
        from pdl.pipeline import Context
        ctx = Context()
        ctx.e0_labels = {"proteasome": "oewn-00000001-n", "glass": "oewn-14905454-n"}
        ek_bind(doc, ctx)
        ident = next(n for n in doc.walk() if n.kind == "id" and n.attrs.get("text") == "ek:rd:proteasome")
        self.assertEqual(ident.attrs["text"], "ek:rd:proteasome")
        self.assertEqual(ident.meta.binding["label"], "proteasome")
        self.assertTrue(ident.meta.def_open)
        self.assertEqual(resolve_label(doc, "rd", "proteasome", ctx)["result"], "collision")
        self.assertEqual(resolve_label(doc, "rd", "glass", ctx)["result"], "e0")
        self.assertEqual(resolve_label(doc, "rd", "prostaglandin J2 (PGJ2)", ctx)["id"], "ek:rd:pgj2")
        overridden = parse(PIN + """
EK rd OVER E0 @oewn-2025 HASH <not-computed> {
  TERM ek:rd:proteasome = "proteasome" OVERRIDES oewn-00000001-n DEF NOT_WRITTEN ;
}
""")
        ek_bind(overridden, ctx)
        self.assertEqual(resolve_label(overridden, "rd", "proteasome", ctx)["result"], "ek")
        self.assertNotIn("ek-collision", codes(overridden, "error"))

    def test_g0_record_and_citation_are_checked(self):
        from pdl.pipeline import Context
        src = "-- grounded through the root G0 (G0-b992de3723fa).\n" + PIN
        doc = parse(src)
        ctx = Context()
        ctx.root = json.loads((REPO / "harness/ROOT-G0.json").read_text(encoding="utf-8"))
        analyse(doc, ctx)
        self.assertTrue(doc.meta.g0["verified"])
        bad = Context()
        bad.root = {
            "id": "G0-aaaaaaaaaaaa",
            "root_sha256": "b992de3723fa" + "ab" * 26,
        }
        doc2 = parse(src)
        analyse(doc2, bad)
        self.assertIn("g0-record", codes(doc2, "error"))
        cited = Context()
        cited.root = {
            "id": "G0-aaaaaaaaaaaa",
            "root_sha256": "aaaaaaaaaaaa" + "cd" * 26,
        }
        doc3 = parse(src)
        analyse(doc3, cited)
        self.assertIn("g0-mismatch", codes(doc3, "error"))


class CompactAndEnvelopeTests(unittest.TestCase):
    def test_compact_roundtrip_and_expansion(self):
        src = PIN + 'READING rd:keep BY [A] steven "Keep this \\"quote\\"." ;\n+0.9 glass brittleness ;\n'
        doc = parse(src)
        self.assertEqual(serialize(doc), src)
        infix = parse("glass ? tasty ;\n")
        self.assertEqual(infix.statements()[0].attrs["sign"], "?")
        self.assertEqual(serialize(infix), "glass ? tasty ;\n")
        from pdl.pipeline import Context
        ctx = Context()
        ctx.compact_verb = "v:attr"
        ctx.compact_layer = "kbl"
        expand_compacts(doc, ctx)
        out = serialize(doc)
        self.assertIn(src[doc.find_id("rd:keep").span[0]:doc.find_id("rd:keep").span[1]], out)
        again = parse(out)
        link = again.find_id("kbl:c1")
        self.assertEqual(link.attrs["subject"], "e0:glass")
        self.assertEqual(link.attrs["verb"], "v:attr")
        self.assertEqual(link.attrs["object"], "e0:brittleness")
        self.assertEqual(link.attrs["magnitude"], 0.9)

    def test_gg_envelope_is_outer_ring(self):
        src = 'GG FROM kbl TO dmp TRUST sig AT "2026-12-18T00:00:00Z" TTL 24h CARRIES rd:L41 ;\n'
        doc = parse(src)
        self.assertEqual(serialize(doc), src)
        self.assertEqual(doc.statements()[0].meta.ring, "GG")
        analyse(doc, context_for(REPO / "e0/pin.pdl"))
        self.assertIn("gg-inert", codes(doc, "info"))
        self.assertEqual(errors(doc), [])


class HtmlTests(unittest.TestCase):
    def test_html_roundtrip_preserves_provenance_and_quotes(self):
        path = REPO / "layers/pnp/o1-lclb036.pdl"
        doc = parse(read_source(path), filename=str(path))
        analyse(doc, context_for(path))
        page = to_html(doc, title="o1")
        self.assertIn('prefix="pdl: https://kbl.local/ns/pdl#"', page)
        self.assertIn('rel="pdl:g0"', page)
        self.assertIn("G0-b992de3723fa", page)
        self.assertIn("data-pdl=", page)
        self.assertIn('data-pdl-version="1"', page)
        self.assertIn("&quot;schema_version&quot;:&quot;pdl/v1&quot;", page)
        self.assertIn('typeof="pdl:Link"', page)
        self.assertIn('property="pdl:quote"', page)
        self.assertNotIn("data-mw", page)
        back = from_html(page)
        self.assertEqual(back.meta.g0_id, "G0-b992de3723fa")
        self.assertTrue(back.meta.g0["verified"])
        original_readings = [s for s in doc.statements() if s.kind == "reading"]
        imported_readings = [s for s in back.statements() if s.kind == "reading"]
        self.assertEqual(
            [r.attrs["text"] for r in original_readings],
            [r.attrs["text"] for r in imported_readings],
        )
        original_links = [s for s in doc.statements() if s.kind == "link"]
        imported_links = [s for s in back.statements() if s.kind == "link"]
        self.assertEqual(
            [(L.attrs["id"], L.attrs["sign"], L.attrs["magnitude"]) for L in original_links],
            [(L.attrs["id"], L.attrs["sign"], L.attrs["magnitude"]) for L in imported_links],
        )
        for left, right in zip(original_links, imported_links):
            self.assertEqual(
                [w["text"] for w in left.attrs["witnesses"]],
                [w["text"] for w in right.attrs["witnesses"]],
            )
            self.assertEqual(
                [w["tag"] for w in left.attrs["witnesses"]],
                [w["tag"] for w in right.attrs["witnesses"]],
            )
        piq = back.find_id("PIQ:pnp-o1-lclb036")
        self.assertIn("SAT has no fan-in", piq.attrs["proposition"])
        # The imported document canonicalizes; parsing that text keeps the quotes.
        again = parse(serialize(back))
        self.assertEqual(
            again.find_id("pnp:o1-definition").attrs["text"],
            doc.find_id("pnp:o1-definition").attrs["text"],
        )

    def test_ek_labels_survive_html(self):
        path = REPO / "layers/rd/ek.pdl"
        doc = parse(read_source(path), filename=str(path))
        analyse(doc, context_for(path))
        back = from_html(to_html(doc))
        ek = back.statements()[0]
        self.assertEqual(ek.kind, "ek")
        self.assertEqual(
            [(t["id"], t["label"], t["def_open"]) for t in ek.attrs["terms"]],
            [
                ("ek:rd:pgj2", "prostaglandin J2 (PGJ2)", True),
                ("ek:rd:p26s-asm", "26S proteasome assembly and activity", True),
                ("ek:rd:proteasome", "proteasome", True),
            ],
        )


class CliTests(unittest.TestCase):
    def run_pdl(self, *args):
        return subprocess.run(
            [sys.executable, "-m", "pdl", *args],
            cwd=REPO, capture_output=True, text=True,
        )

    def test_roundtrip_and_validate_commands(self):
        for rel in ("e0/pin.pdl", "layers/rd/ek.pdl", "layers/pnp/o1-lclb036.pdl",
                    "layers/council/ek.pdl", "layers/ref/cmos-reference-reading.pdl"):
            rt = self.run_pdl("roundtrip", rel)
            self.assertEqual(rt.returncode, 0, rt.stderr)
            self.assertIn("byte-identical", rt.stdout)
            val = self.run_pdl("validate", rel)
            self.assertEqual(val.returncode, 0, val.stdout + val.stderr)
            self.assertIn("0 error", val.stdout)

    def test_parse_to_html_and_back(self):
        parsed = self.run_pdl("parse", "layers/rd/ek.pdl")
        self.assertEqual(parsed.returncode, 0, parsed.stderr)
        summary = json.loads(parsed.stdout)
        self.assertEqual(summary["schema_version"], "pdl/v1")
        self.assertEqual(summary["document"][0]["kind"], "ek")
        self.assertEqual(len(summary["document"][0]["terms"]), 3)
        html = self.run_pdl("to-html", "e0/pin.pdl")
        self.assertEqual(html.returncode, 0, html.stderr)
        self.assertIn("typeof=\"pdl:E0pin\"", html.stdout)
        path = REPO / "pdl" / "tests" / "_pin.html"
        try:
            path.write_text(html.stdout, encoding="utf-8")
            back = self.run_pdl("from-html", str(path))
            self.assertEqual(back.returncode, 0, back.stderr)
            self.assertIn("E0 PIN oewn-2025", back.stdout)
            self.assertIn("9ca6d1dcb75f822fdd66617f7d9da48142ace38dd544d6ad5e2feca1674ad3fe", back.stdout)
        finally:
            path.unlink(missing_ok=True)

    def test_parse_error_is_located(self):
        proc = subprocess.run(
            [sys.executable, "-c", "import sys; from pdl.parser import parse; parse('LINK\\n')"],
            cwd=REPO, capture_output=True, text=True,
        )
        # The library raises; the CLI prints the location. Cover both.
        with self.assertRaises(ParseError) as caught:
            parse("LINK\n")
        self.assertIn(":1:", str(caught.exception))
        self.assertEqual(proc.returncode, 1)


class ApiDesignTests(unittest.TestCase):
    def fixture(self):
        src = (
            'READING rd:lens BY [A] steven "Author said \\"verbatim\\" here." ;\n'
            'READING rd:next BY [P] paper "A later source." ;\n'
            'PIQ PIQ:demo : "one proposition"\n'
            '  FIXED "it exists today"\n'
            '  SEEMS viable\n'
            '  CHECK "one step"\n'
            '  FROM READING rd:lens ;\n'
        )
        return parse(src), src

    def witness(self, tag="P"):
        return {
            "tag": tag,
            "kind": "source_quote" if tag == "P" else "author_words",
            "text": "quoted later",
            "source": {"form": "pmid", "pmid": "1"} if tag == "P" else {"form": "commit", "commit": "abc", "path": "n.md"},
        }

    def test_supersede_and_retract_keep_author_bytes(self):
        doc, src = self.fixture()
        author = doc.find_id("rd:lens")
        raw = src[author.span[0]:author.span[1]]
        self.assertIn(r'\"verbatim\"', raw)
        done = supersede(
            doc, "rd:lens", "rd:next", reason="a later source", witness=self.witness(),
        )
        self.assertFalse(done["replayed"])
        self.assertEqual(author.meta.record_state, "superseded")
        self.assertEqual(author.meta.superseded_by, "rd:next")
        self.assertFalse(author.deleted)
        self.assertFalse(author.dirty)
        out = serialize(doc)
        self.assertIn(raw, out)
        self.assertIn("SUPERSEDE rd:lens WITH rd:next", out)
        self.assertEqual(out.count("SUPERSEDE"), 1)
        again = supersede(
            doc, "rd:lens", "rd:next", reason="a later source", witness=self.witness(),
        )
        self.assertTrue(again["replayed"])
        self.assertEqual(serialize(doc).count("SUPERSEDE"), 1)
        # The original statement still parses, and the transition round-trips.
        reparsed = parse(out)
        self.assertEqual(serialize(reparsed), out)
        analyse(reparsed, context_for(REPO / "e0" / "pin.pdl"))
        self.assertEqual(reparsed.find_id("rd:lens").meta.record_state, "superseded")
        held = retract(
            doc, "rd:next", reason="withdrawn", witness=self.witness("A"),
        )
        self.assertEqual(held["record"].meta.record_state, "retracted")
        self.assertIn(raw, serialize(doc))
        self.assertIn("RETRACT rd:next", serialize(doc))

    def test_hard_delete_is_refused(self):
        doc, src = self.fixture()
        raw = src[doc.find_id("rd:lens").span[0]:doc.find_id("rd:lens").span[1]]
        with self.assertRaises(Problem) as caught:
            refuse_hard_delete(doc.find_id("rd:lens"))
        self.assertEqual(caught.exception.status, 409)
        self.assertEqual(caught.exception.to_dict()["type"], "https://kbl.local/problems/audit-retained")
        self.assertIn(raw, doc.source)
        doc.find_id("PIQ:demo").deleted = True
        from pdl.ir import mark_dirty
        mark_dirty(doc)
        with self.assertRaises(Problem):
            serialize(doc)
        self.assertIn(raw, doc.source)

    def test_collapse_idempotency_does_not_duplicate(self):
        doc, _src = self.fixture()
        ek_bind(doc, context_for(REPO / "e0" / "pin.pdl"))
        kwargs = dict(
            piq="PIQ:demo", sign="+", magnitude=0.5, link_id="rd:collapsed",
            subject="e0:a", verb="v:hold", object="e0:b",
            witness={"tag": "P", "kind": "check", "text": "checked", "source": {"form": "pmid", "pmid": "9"}},
            idempotency_key="collapse-1",
        )
        first = apply_collapse(doc, **kwargs)
        second = apply_collapse(doc, **kwargs)
        self.assertFalse(first["replayed"])
        self.assertTrue(second["replayed"])
        self.assertIs(first["link"], second["link"])
        links = [s for s in doc.statements() if s.kind == "link" and s.attrs.get("id") == "rd:collapsed"]
        answers = [s for s in doc.statements() if s.kind == "answer"]
        self.assertEqual(len(links), 1)
        self.assertEqual(len(answers), 1)
        kwargs["magnitude"] = 0.2
        with self.assertRaises(Problem) as caught:
            apply_collapse(doc, **kwargs)
        self.assertEqual(caught.exception.status, 409)
        self.assertEqual(len([s for s in doc.statements() if s.kind == "link"]), 1)

    def test_etag_conflict_blocks_the_write(self):
        doc, src = self.fixture()
        current = document_etag(doc)
        again = document_etag(parse(src))
        self.assertEqual(current, again)
        self.assertTrue(current.startswith('"') and current.endswith('"'))
        supersede(
            doc, "rd:lens", "rd:next", reason="later", witness=self.witness(), if_match=current,
        )
        self.assertNotEqual(document_etag(doc), current)
        with self.assertRaises(Problem) as caught:
            retract(
                doc, "rd:next", reason="no", witness=self.witness("A"), if_match=current,
            )
        self.assertEqual(caught.exception.status, 409)
        self.assertEqual(caught.exception.to_dict()["title"], "Conflict")
        self.assertIn("etag", caught.exception.to_dict())
        self.assertEqual(doc.find_id("rd:next").meta.record_state, "active")
        fresh = document_etag(doc)
        with self.assertRaises(Problem) as blocked:
            serialize(doc, if_none_match=fresh)
        self.assertEqual(blocked.exception.status, 412)
        self.assertEqual(serialize(doc, if_match=fresh), serialize(doc))

    def test_add_record_key_replays(self):
        doc, _src = self.fixture()
        node = Node("reading")
        node.attrs = {
            "id": "rd:added", "tag": "R", "who": "moin", "text": "one more",
            "at": None, "text_not_in_repo": False,
        }
        node.meta.tag = "R"
        first = add_record(doc, node, idempotency_key="add-1")
        second = add_record(doc, node, idempotency_key="add-1")
        self.assertIs(first, second)
        self.assertEqual(sum(1 for s in doc.statements() if s.attrs.get("id") == "rd:added"), 1)
        self.assertEqual(resource_name(first), "Record")
        self.assertEqual(resource_name(doc.find_id("PIQ:demo")), "PIQ")
        wrapped = Document(doc)
        self.assertEqual(wrapped.etag(), document_etag(doc))

    def test_html_version_gate(self):
        doc, _src = self.fixture()
        page = to_html(doc)
        self.assertIn('data-pdl-version="1"', page)
        back = from_html(page)
        self.assertEqual(back.meta.schema_version, SCHEMA_VERSION)
        self.assertEqual(back.find_id("rd:lens").attrs["text"], 'Author said "verbatim" here.')
        foreign = page.replace('data-pdl-version="1"', 'data-pdl-version="2"')
        with self.assertRaises(Problem) as caught:
            from_html(foreign)
        self.assertEqual(caught.exception.status, 400)
        body = caught.exception.to_dict()
        self.assertEqual(body["schema_version"], "pdl/v1")
        for key in ("type", "title", "status", "detail"):
            self.assertIn(key, body)

    def test_cli_problem_json(self):
        import tempfile
        bad = tempfile.NamedTemporaryFile("w", suffix=".pdl", delete=False, encoding="utf-8")
        bad.write("LINK\n")
        bad.close()
        try:
            proc = subprocess.run(
                [sys.executable, "-m", "pdl", "parse", bad.name, "--format", "problem+json"],
                cwd=REPO, capture_output=True, text=True,
            )
        finally:
            Path(bad.name).unlink(missing_ok=True)
        self.assertEqual(proc.returncode, 1, proc.stderr)
        body = json.loads(proc.stdout)
        self.assertEqual(body["schema_version"], "pdl/v1")
        self.assertEqual(body["status"], 400)
        self.assertEqual(body["title"], "PDL parse error")
        self.assertIn("instance", body)
        self.assertIn("span", body)
        val = subprocess.run(
            [sys.executable, "-m", "pdl", "validate", "layers/rd/ek.pdl", "--format", "json"],
            cwd=REPO, capture_output=True, text=True,
        )
        self.assertEqual(val.returncode, 0, val.stdout + val.stderr)
        report = json.loads(val.stdout)
        self.assertEqual(report["schema_version"], "pdl/v1")
        self.assertEqual(report["status"], 200)



class GateHardeningTests(unittest.TestCase):
    BASE = PIN + """
ENTITY e0:glass = SENSE oewn-14881303-n AS "glass" ;
ENTITY e0:brittleness = SENSE oewn-04926965-n AS "brittleness" ;
VERB v:equal = SENSE oewn-02670846-v ARGS (a, b) ;
EK tst OVER E0 @oewn-2025 HASH <not-computed> {
  TERM ek:tst:alpha = "alpha" DEF PMID 1 ;
  TERM ek:tst:beta  = "beta"  DEF NOT_WRITTEN ;
}
LAYER tst OVER E0 @oewn-2025 EK tst @<not-computed> ;
"""

    def test_q037_no_unhandled_numeric_exceptions(self):
        # Nonnumeric EXTRA_R, invalid dotted EXTRA_R, and 5000-digit int must raise ParseError, not ValueError.
        bad_echo = self.BASE + (
            'LINK tst:l1 : +0.5 (e0:glass, v:equal, e0:brittleness) WITNESS [P] source_quote PMID 1 "q" ;\n'
            'LINK tst:l2 : +0.5 (e0:glass, v:equal, e0:brittleness) WITNESS [P] source_quote PMID 1 "q" '
            'ECHO reflection_of tst:l1 EXTRA_R abc ;\n'
        )
        with self.assertRaises(ParseError):
            parse(bad_echo)

        bad_dotted = self.BASE + (
            'LINK tst:l1 : +0.5 (e0:glass, v:equal, e0:brittleness) WITNESS [P] source_quote PMID 1 "q" ;\n'
            'LINK tst:l2 : +0.5 (e0:glass, v:equal, e0:brittleness) WITNESS [P] source_quote PMID 1 "q" '
            'ECHO reflection_of tst:l1 EXTRA_R 0.0.0 ;\n'
        )
        with self.assertRaises(ParseError):
            parse(bad_dotted)

        huge_phase = self.BASE + (
            'LINK tst:l1 : +' + ('9' * 5000) + ' (e0:glass, v:equal, e0:brittleness) '
            'WITNESS [P] source_quote PMID 1 "q" ;\n'
        )
        with self.assertRaises(ParseError):
            parse(huge_phase)

        # Positive case: valid EXTRA_R 0 parses and validates clean.
        good = self.BASE + (
            'LINK tst:l1 : +0.5 (e0:glass, v:equal, e0:brittleness) WITNESS [P] source_quote PMID 1 "q" ;\n'
            'LINK tst:l2 : +0.5 (e0:glass, v:equal, e0:brittleness) WITNESS [P] source_quote PMID 1 "q" '
            'ECHO reflection_of tst:l1 EXTRA_R 0 ;\n'
        )
        doc = parse(good)
        analyse(doc, context_for(REPO / "e0/pin.pdl"))
        self.assertEqual(errors(doc), [])

    def test_q038_exact_magnitude_bounds(self):
        # 1.000000000000000000001 rounds to 1.0 in float but exceeds [0, 1].
        over = self.BASE + (
            'LINK tst:l1 : +1.000000000000000000001 (e0:glass, v:equal, e0:brittleness) '
            'WITNESS [P] source_quote PMID 1 "q" ;\n'
        )
        doc = parse(over)
        analyse(doc, context_for(REPO / "e0/pin.pdl"))
        self.assertIn("magnitude-bounds", codes(doc, "error"))

        # Exact 1.000000000000000000000 is within [0, 1].
        exact_one = self.BASE + (
            'LINK tst:l1 : +1.000000000000000000000 (e0:glass, v:equal, e0:brittleness) '
            'WITNESS [P] source_quote PMID 1 "q" ;\n'
        )
        doc_ok = parse(exact_one)
        analyse(doc_ok, context_for(REPO / "e0/pin.pdl"))
        self.assertEqual(errors(doc_ok), [])

        # Arabic-Indic digits are not valid ASCII numbers.
        arabic = self.BASE + (
            'LINK tst:l1 : +\u0661.\u0660\u0660 (e0:glass, v:equal, e0:brittleness) '
            'WITNESS [P] source_quote PMID 1 "q" ;\n'
        )
        with self.assertRaises(ParseError):
            parse(arabic)

    def test_spans_and_nul_strings(self):
        # Reversed span and underscore span are rejected; equal-bound span passes.
        rev = self.BASE + (
            'LINK tst:l1 : +0.5 (e0:glass, v:equal, e0:brittleness) '
            'WITNESS [P] source_quote PMID 1 @9..2 "q" ;\n'
        )
        with self.assertRaises(ParseError):
            parse(rev)

        under = self.BASE + (
            'LINK tst:l1 : +0.5 (e0:glass, v:equal, e0:brittleness) '
            'WITNESS [P] source_quote PMID 1 @1_0..20 "q" ;\n'
        )
        with self.assertRaises(ParseError):
            parse(under)

        nul = self.BASE + 'READING tst:r1 BY [R] tester "a\x00b" ;\n'
        with self.assertRaises(ParseError):
            parse(nul)

        eq_span = self.BASE + (
            'LINK tst:l1 : +0.5 (e0:glass, v:equal, e0:brittleness) '
            'WITNESS [P] source_quote PMID 1 @5..5 "q" ;\n'
        )
        doc = parse(eq_span)
        analyse(doc, context_for(REPO / "e0/pin.pdl"))
        self.assertEqual(errors(doc), [])


    def test_q032_duplicate_and_conflicting_ids(self):
        # Conflicting LINK signs with same id must be rejected.
        dup_link = self.BASE + (
            'LINK tst:l1 : +0.5 (e0:glass, v:equal, e0:brittleness) WITNESS [P] source_quote PMID 1 "q" ;\n'
            'LINK tst:l1 : -0.5 (e0:glass, v:equal, e0:brittleness) WITNESS [P] source_quote PMID 2 "q" ;\n'
        )
        doc = parse(dup_link)
        analyse(doc, context_for(REPO / "e0/pin.pdl"))
        self.assertIn("duplicate-id", codes(doc, "error"))

        # LINK and READING sharing an id must be rejected.
        shared = self.BASE + (
            'READING tst:x BY [R] tester "r" ;\n'
            'LINK tst:x : +0.5 (e0:glass, v:equal, e0:brittleness) WITNESS [P] source_quote PMID 1 "q" ;\n'
        )
        doc2 = parse(shared)
        analyse(doc2, context_for(REPO / "e0/pin.pdl"))
        self.assertIn("duplicate-id", codes(doc2, "error"))

        # Conflicting E0 PIN must be rejected.
        conflict_pin = self.BASE + (
            'E0 PIN oewn-2025 SHA256 abababababababababababababababababababababababababababababababab ;\n'
        )
        doc3 = parse(conflict_pin)
        analyse(doc3, context_for(REPO / "e0/pin.pdl"))
        self.assertIn("e0-pin-conflict", codes(doc3, "error"))

        # Positive case: distinct ids pass clean.
        distinct = self.BASE + (
            'READING tst:r1 BY [R] tester "r" ;\n'
            'LINK tst:l1 : +0.5 (e0:glass, v:equal, e0:brittleness) WITNESS [P] source_quote PMID 1 "q" ;\n'
        )
        doc4 = parse(distinct)
        analyse(doc4, context_for(REPO / "e0/pin.pdl"))
        self.assertEqual(errors(doc4), [])

    def test_q035_compact_statements_checked_by_gate(self):
        # Signed compact without witnesses, with undeclared verb and undeclared terms must fail.
        bad = self.BASE + '+0.9 e0:nonexistent v:nonexistent ek:tst:nonexistent ;\n'
        doc = parse(bad)
        analyse(doc, context_for(REPO / "e0/pin.pdl"))
        errs = codes(doc, "error")
        self.assertIn("signed-needs-witness", errs)
        self.assertIn("verb-undeclared", errs)
        self.assertIn("e0-unresolved", errs)
        self.assertIn("ek-unresolved", errs)

        # Undecided compact with declared verb and declared terms has no errors.
        good = self.BASE + '? e0:glass v:equal e0:brittleness ;\n'
        doc_ok = parse(good)
        analyse(doc_ok, context_for(REPO / "e0/pin.pdl"))
        self.assertEqual(errors(doc_ok), [])

    def test_q033_term_and_endpoint_resolution(self):
        # Undeclared E0 term on signed LINK is an error.
        bad_e0 = self.BASE + (
            'LINK tst:l1 : +0.5 (e0:never_declared, v:equal, e0:brittleness) '
            'WITNESS [P] source_quote PMID 1 "q" ;\n'
        )
        doc = parse(bad_e0)
        analyse(doc, context_for(REPO / "e0/pin.pdl"))
        self.assertIn("e0-unresolved", codes(doc, "error"))

        # Bare endpoint and wrong-namespace endpoint on LINK are errors.
        bad_ns = self.BASE + (
            'LINK tst:l1 : +0.5 (glass, v:equal, v:equal) '
            'WITNESS [P] source_quote PMID 1 "q" ;\n'
        )
        doc2 = parse(bad_ns)
        analyse(doc2, context_for(REPO / "e0/pin.pdl"))
        self.assertIn("invalid-endpoint", codes(doc2, "error"))

        # Cross-layer Ek without USES is an error; with USES it passes.
        no_uses = self.BASE + (
            'LINK tst:l1 : +0.5 (e0:glass, v:equal, ek:pnp:sat) '
            'WITNESS [P] source_quote PMID 1 "q" ;\n'
        )
        doc3 = parse(no_uses)
        analyse(doc3, context_for(REPO / "e0/pin.pdl"))
        self.assertIn("ek-layer-scope", codes(doc3, "error"))

        with_uses = self.BASE.replace(
            "LAYER tst OVER E0 @oewn-2025 EK tst @<not-computed> ;",
            "LAYER tst OVER E0 @oewn-2025 EK tst @<not-computed> USES pnp ;",
        ) + (
            'LINK tst:l1 : +0.5 (e0:glass, v:equal, ek:pnp:sat) '
            'WITNESS [P] source_quote PMID 1 "q" ;\n'
        )
        doc4 = parse(with_uses)
        analyse(doc4, context_for(REPO / "e0/pin.pdl"))
        self.assertEqual(errors(doc4), [])

        # EK term belonging to a different layer than enclosing EK is an error.
        wrong_ek = self.BASE + (
            'EK one OVER E0 @oewn-2025 HASH <not-computed> { TERM ek:other:a = "a" DEF PMID 1 ; } ;\n'
        )
        doc5 = parse(wrong_ek)
        analyse(doc5, context_for(REPO / "e0/pin.pdl"))
        self.assertIn("ek-term-layer-mismatch", codes(doc5, "error"))

    def test_q036_answer_nonexistent_reading(self):
        bad = self.BASE + (
            'LINK tst:l1 : +0.5 (e0:glass, v:equal, e0:brittleness) WITNESS [P] source_quote PMID 1 "q" ;\n'
            'PIQ PIQ:q : "p" FIXED "f" SEEMS viable CHECK "c" COLLAPSED TO tst:l1 ;\n'
            'ANSWER gg:a1 OF PIQ:q FROM READING tst:missing LINK tst:l1 ;\n'
        )
        doc = parse(bad)
        analyse(doc, context_for(REPO / "e0/pin.pdl"))
        self.assertIn("answer-mismatch", codes(doc, "error"))

        good = self.BASE + (
            'READING tst:r1 BY [R] tester "r" ;\n'
            'LINK tst:l1 : +0.5 (e0:glass, v:equal, e0:brittleness) WITNESS [P] source_quote PMID 1 "q" ;\n'
            'PIQ PIQ:q : "p" FIXED "f" SEEMS viable CHECK "c" COLLAPSED TO tst:l1 FROM READING tst:r1 ;\n'
            'ANSWER gg:a1 OF PIQ:q FROM READING tst:r1 LINK tst:l1 ;\n'
        )
        doc_ok = parse(good)
        analyse(doc_ok, context_for(REPO / "e0/pin.pdl"))
        self.assertEqual(errors(doc_ok), [])


    def test_q034_source_synset_and_hash_formats(self):
        # Bad synset on ENTITY and VERB
        for bad_stmt in (
            'ENTITY e0:x = SENSE not-a-synset ;\n',
            'VERB v:x = SENSE oewn-abc-z ARGS (a, b) ;\n',
        ):
            doc = parse(self.BASE + bad_stmt)
            analyse(doc, context_for(REPO / "e0/pin.pdl"))
            self.assertIn("invalid-synset", codes(doc, "error"))

        # Bad PMID, PMC, COMMIT, HAND_IN
        for bad_src in ('PMID abc', 'PMC abc', 'COMMIT zzzzz', 'HAND_IN zzzzz'):
            doc = parse(self.BASE + (
                f'LINK tst:l1 : +0.5 (e0:glass, v:equal, e0:brittleness) '
                f'WITNESS [P] source_quote {bad_src} "q" ;\n'
            ))
            analyse(doc, context_for(REPO / "e0/pin.pdl"))
            self.assertIn("invalid-source", codes(doc, "error"), bad_src)

        # Non-hex EK hash, non-hex E0 PIN, and mismatched LAYER/EK hash
        bad_ek = parse(self.BASE + 'EK one OVER E0 @oewn-2025 HASH nothex { TERM ek:one:a = "a" DEF PMID 1 ; } ;\n')
        analyse(bad_ek, context_for(REPO / "e0/pin.pdl"))
        self.assertIn("invalid-hash", codes(bad_ek, "error"))

        bad_pin = parse('E0 PIN oewn-2025 SHA256 nothex ;\n')
        analyse(bad_pin, context_for(REPO / "e0/pin.pdl"))
        self.assertIn("invalid-hash", codes(bad_pin, "error"))

        mismatch = parse(self.BASE + (
            'LAYER tst2 OVER E0 @oewn-2025 EK tst @cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd ;\n'
        ))
        analyse(mismatch, context_for(REPO / "e0/pin.pdl"))
        self.assertIn("ek-hash-mismatch", codes(mismatch, "error"))

        # Positive case: valid COMMIT repo@hex, PMC, HAND_IN pass clean.
        good = parse(self.BASE + (
            'LINK tst:l1 : +0.5 (e0:glass, v:equal, e0:brittleness) '
            'WITNESS [P] source_quote COMMIT gravity@e887d8b file.md "q" '
            'WITNESS [P] source_quote PMC 456 "q2" '
            'WITNESS [P] check HAND_IN abc123 "q3" ;\n'
        ))
        analyse(good, context_for(REPO / "e0/pin.pdl"))
        self.assertEqual(errors(good), [])

    def test_q039_witness_string_sources(self):
        # Quoted string source with and without span passes and round-trips.
        src = self.BASE + (
            'LINK tst:l1 : +0.5 (e0:glass, v:equal, e0:brittleness) '
            'WITNESS [P] source_quote "named source" "quote" '
            'WITNESS [A] author_words "chat t2685u" @0..5 "quote" ;\n'
        )
        doc = parse(src)
        self.assertEqual(serialize(doc), src)
        analyse(doc, context_for(REPO / "e0/pin.pdl"))
        self.assertEqual(errors(doc), [])

        # Empty string source on [A] witness fails a-witness-source cleanly.
        empty_src = self.BASE + (
            'LINK tst:l1 : +0.5 (e0:glass, v:equal, e0:brittleness) '
            'WITNESS [A] author_words "" "quote" ;\n'
        )
        doc2 = parse(empty_src)
        analyse(doc2, context_for(REPO / "e0/pin.pdl"))
        self.assertIn("a-witness-source", codes(doc2, "error"))

    def test_q040_outer_ring_tags_nonempty_and_unique_clauses(self):
        for bad in (
            'SAY tester "opinion" ;\n',
            'COUNT ON tst:l1 holders: 1 ;\n',
            'COUNT ON tst:l1 [R] ;\n',
            'LINK tst:l1 : +0.5 (e0:glass, v:equal, e0:brittleness) WITNESS [P] source_quote PMID 1 "q" CONTEXT { } ;\n',
            'LINK tst:l1 : +0.5 (e0:glass, v:equal, e0:brittleness) SCOPE "a" SCOPE "b" WITNESS [P] source_quote PMID 1 "q" ;\n',
        ):
            with self.assertRaises(ParseError, msg=bad):
                parse(self.BASE + bad)

        good = parse(self.BASE + (
            'LINK tst:l1 : +0.5 (e0:glass, v:equal, e0:brittleness) CONTEXT { a: 1 } SCOPE "s" '
            'WITNESS [P] source_quote PMID 1 "q" ;\n'
            'SAY tester [R] "opinion" ;\n'
            'COUNT ON tst:l1 [R] holders: 1 ;\n'
        ))
        analyse(good, context_for(REPO / "e0/pin.pdl"))
        self.assertEqual(errors(good), [])

    def test_q041_cli_validate_outside_checkout_with_repo_flag(self):
        import tempfile
        src = (REPO / "layers" / "pnp" / "o1-lclb036.pdl").read_text(encoding="utf-8")
        with tempfile.NamedTemporaryFile("w", suffix=".pdl", delete=False, encoding="utf-8") as tmp:
            tmp.write(src)
            tmp_path = tmp.name
        try:
            proc = subprocess.run(
                [sys.executable, "-m", "pdl", "validate", tmp_path, "--repo", str(REPO)],
                cwd=REPO, capture_output=True, text=True,
            )
        finally:
            Path(tmp_path).unlink(missing_ok=True)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)


    def test_q039_say_free_text_is_a_quoted_string(self):
        # Section 4.3 (amended 2026-12-29): SAY free text is a quoted string.
        good_src = self.BASE + 'SAY tester ON tst:l1 [R] "a quoted opinion" ;\n'
        good_src = self.BASE + (
            'LINK tst:l1 : ? (e0:glass, v:equal, e0:brittleness) WITNESS [R] reading "r" ;\n'
            'SAY tester ON tst:l1 [R] "a quoted opinion" ;\n'
        )
        good = parse(good_src)
        self.assertEqual(serialize(good), good_src)
        analyse(good, context_for(REPO / "e0/pin.pdl"))
        self.assertEqual(errors(good), [])

        with self.assertRaises(ParseError):
            parse(self.BASE + 'SAY tester [R] an unquoted opinion ;\n')

    def test_q040_link_and_piq_clauses_in_section_43_order(self):
        # Section 4.3 (amended 2026-12-29): LINK and PIQ clauses appear in EBNF order.
        link_ok = (
            'LINK tst:l1 : +0.5 (e0:glass, v:equal, e0:brittleness) CONTEXT { a: 1 } SCOPE "s" '
            'WITNESS [P] source_quote PMID 1 "q" WITNESS [R] reading "r" '
            'ECHO unchecked GIVEN PIQ:q BEARS_ON PIQ:q SESSION s1 ;\n'
        )
        piq_ok = (
            'READING tst:r1 BY [R] tester "viable reading" ;\n'
            'PIQ PIQ:q : "p" FIXED "f" SEEMS viable CHECK "c" SOURCE PMID 1 '
            'COLLAPSED TO tst:l1 FROM READING tst:r1 ;\n'
        )
        good_src = self.BASE + link_ok + piq_ok
        good = parse(good_src)
        self.assertEqual(serialize(good), good_src)
        analyse(good, context_for(REPO / "e0/pin.pdl"))
        self.assertEqual(errors(good), [])

        for bad in (
            # 213: CONTEXT after WITNESS
            'LINK tst:l1 : +0.5 (e0:glass, v:equal, e0:brittleness) WITNESS [P] source_quote PMID 123 "test quote" CONTEXT { a: 1 } ;\n',
            # 214: SCOPE before CONTEXT
            'LINK tst:l1 : +0.5 (e0:glass, v:equal, e0:brittleness) SCOPE "s" CONTEXT { a: 1 } WITNESS [P] source_quote PMID 123 "test quote" ;\n',
            # WITNESS after BEARS_ON
            'LINK tst:l1 : +0.5 (e0:glass, v:equal, e0:brittleness) WITNESS [P] source_quote PMID 1 "q" BEARS_ON PIQ:q WITNESS [R] reading "r" ;\n',
            # SESSION before BEARS_ON
            'LINK tst:l1 : +0.5 (e0:glass, v:equal, e0:brittleness) WITNESS [P] source_quote PMID 1 "q" SESSION s1 BEARS_ON PIQ:q ;\n',
            # 216: PIQ clauses out of order
            'PIQ PIQ:q : "p" CHECK "c" SEEMS viable FIXED "f" ;\n',
            # FROM READING before COLLAPSED TO
            'PIQ PIQ:q : "p" FIXED "f" SEEMS viable CHECK "c" FROM READING tst:r1 COLLAPSED TO tst:l1 ;\n',
        ):
            with self.assertRaises(ParseError, msg=bad) as cm:
                parse(self.BASE + bad)
            self.assertIn("out of section 4.3 order", str(cm.exception), bad)


if __name__ == "__main__":
    unittest.main()
