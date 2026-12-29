"""OpenGoat <-> PDL bridge: a non-blocking sidecar over SAVED og dumps.

Reads saved OpenGoat dumps (board JSON, show-row JSON, hand-in records such as
passed-claims.json, and the mine-all.txt listing), maps them onto PDL v0.4.1
statements, and runs the produced document through the unchanged strict parser
and form gate. It reads and validates only; it never calls og and changes
nothing in the fleet.

Honesty rule: a PDL field is written only from a value that is in the dump.
Where og's schema does not supply something a statement needs (a verb synset,
a confidence, a witness quote, a PIQ's FIXED / SEEMS / CHECK), the bridge does
not invent it. It writes the part that is grounded and records an open mapping
flag for the rest.

What is emitted (see pdl/README.md, "OpenGoat bridge (sidecar)"):

* hub row (hunt / claim / direction / goal) -> PIQ, with the row's ask.plain as
  the proposition. FIXED, SEEMS and CHECK are required by the grammar and are
  not in the dump, so the PIQ is kept in the report as a candidate and not
  written, unless the caller supplies all three with --piq-fixed, --piq-seems
  and --piq-check (caller-supplied, flagged as such).
* hand-in with subject + object -> endpoints ek:<layer>:<ontology-id> declared
  as Ek TERMs (label read from the ask, DEF NOT_WRITTEN), and the compact form
  "? A B ;", which needs no verb. The relation's verb synset is open.
* paper id + verbatim span quote -> LINK ? (paper, v:state, claim) with a
  [P] source_quote witness: the plain-English front-end's own shape for a
  sourced sentence (pdl/plain.py). Phase stays ? (no confidence in the dump).
* the hand-in's reading (stated, relation, effect, verdict) -> READING [R].

Created with AI assistance.
"""

from __future__ import annotations

import json
import re
from dataclasses import dataclass, field

from pdl.ir import ParseError
from pdl.pipeline import Context, context_for, run

E0_PIN_TOKEN = "oewn-2025"
E0_PIN_SHA256 = "9ca6d1dcb75f822fdd66617f7d9da48142ace38dd544d6ad5e2feca1674ad3fe"
# Declared by the plain-English front-end (pdl/plain.py), verified against pinned OEWN 2025.
V_STATE = ("v:state", "oewn-01011267-v", "source", "claim", "express in words")

_ASK_REL_RE = re.compile(r"state that (?P<a>.+) (?P<rel>is linked to|acts on|causes) (?P<b>.+?)\?")
_ONT_RE = re.compile(r"^(?P<ns>[A-Za-z]+):(?P<num>[A-Za-z0-9._-]+)$")
_PMC_RE = re.compile(r"^PMC(?P<n>[0-9]+)$")
_PMID_RE = re.compile(r"^PMID:?(?P<n>[0-9]+)$")
_MINE_RE = re.compile(
    r"^MINE\s+(?P<hand_in>[0-9a-f]+)\s+(?P<hub>\S+)\s+(?P<type>\S+)\s+task\s+(?P<task>[0-9a-f]+)\s+(?P<verdict>\S+)(?P<rest>.*)$"
)
_LAYER_RE = re.compile(r"^[A-Za-z][A-Za-z0-9_-]*$")


def quote(text: str) -> str:
    return '"' + (
        str(text).replace("\\", "\\\\").replace('"', '\\"')
        .replace("\n", "\\n").replace("\r", "\\r").replace("\t", "\\t")
    ) + '"'


@dataclass
class Flag:
    code: str
    message: str

    def to_dict(self):
        return {"code": self.code, "message": self.message}


@dataclass
class Item:
    item_id: str
    kind: str
    source_kind: str
    statements: list = field(default_factory=list)
    flags: list = field(default_factory=list)
    terms: dict = field(default_factory=dict)  # ek id -> (label, def source or None)
    verbs: set = field(default_factory=set)
    candidate: dict = field(default_factory=dict)
    verdict: str | None = None
    gate_errors: list = field(default_factory=list)

    def flag(self, code, message):
        if not any(f.code == code and f.message == message for f in self.flags):
            self.flags.append(Flag(code, message))

    @property
    def status(self):
        if self.gate_errors:
            return "gate_failed"
        if not self.statements:
            return "unmapped"
        if self.flags:
            return "flagged"
        return "ok"

    def to_dict(self):
        return {
            "id": self.item_id,
            "kind": self.kind,
            "source": self.source_kind,
            "verdict": self.verdict,
            "status": self.status,
            "statements": list(self.statements),
            "candidate": dict(self.candidate),
            "flags": [f.to_dict() for f in self.flags],
            "gate_errors": list(self.gate_errors),
        }


# ---------------------------------------------------------------- loading

def parse_mine_all(text: str) -> list[dict]:
    """Parse the og mine listing saved as mine-all.txt.

    Columns: MINE <hand-in id prefix> <hub> <hand-in|proposal> task <task id prefix> <verdict> ...
    """
    rows = []
    for n, line in enumerate(text.splitlines(), start=1):
        if not line.strip():
            continue
        m = _MINE_RE.match(line)
        if not m:
            rows.append({"line": n, "unparsed": line})
            continue
        d = m.groupdict()
        d["line"] = n
        rows.append(d)
    return rows


def detect_kind(data) -> str:
    if isinstance(data, dict):
        if isinstance(data.get("tasks"), list) and data.get("verb") == "board":
            return "board"
        if isinstance(data.get("task"), dict):
            return "row"
        if "task" in data and ("answer" in data or "subject" in data):
            return "handin"
    if isinstance(data, list) and data and all(isinstance(x, dict) for x in data):
        if all("task" in x and ("answer" in x or "subject" in x) for x in data):
            return "handin"
    raise ValueError("cannot detect og dump kind; pass --kind row|handin|board|mine")


def load_dump(path: str, kind: str = "auto"):
    with open(path, encoding="utf-8") as fh:
        text = fh.read()
    if kind == "mine" or (kind == "auto" and text.lstrip().startswith("MINE")):
        return "mine", parse_mine_all(text)
    data = json.loads(text)
    if kind == "auto":
        kind = detect_kind(data)
    return kind, data


# ---------------------------------------------------------------- helpers

def _ek_for(layer: str, ont: str | None):
    if not ont:
        return None
    m = _ONT_RE.match(ont)
    if not m:
        return None
    slug = (m.group("ns") + "-" + m.group("num")).lower().replace(".", "-")
    return "ek:" + layer + ":" + slug


def _paper_source(pid: str):
    m = _PMC_RE.match(pid or "")
    if m:
        return "PMC", "PMC " + m.group("n"), "pmc-" + m.group("n")
    m = _PMID_RE.match(pid or "")
    if m:
        return "PMID", "PMID " + m.group("n"), "pmid-" + m.group("n")
    return None


def labels_from_ask(ask: str | None):
    """(subject label, relation phrase, object label) when the ask has the form
    '... state that <A> <rel> <B>?'. Otherwise None."""
    if not ask:
        return None
    m = _ASK_REL_RE.search(ask)
    if not m:
        return None
    return m.group("a"), m.group("rel"), m.group("b")


def _ask_text(ask):
    if isinstance(ask, dict):
        return ask.get("plain")
    return ask


# ---------------------------------------------------------------- hand-ins

def map_handin(rec: dict, *, layer="rd", verdict: str | None = None, hand_in: str | None = None) -> Item:
    task = str(rec.get("task") or "")
    short = task[:12] or "unknown"
    kind = rec.get("kind") or "hand-in"
    item = Item(item_id=short, kind=kind, source_kind="handin", verdict=verdict)
    answer = rec.get("answer") if isinstance(rec.get("answer"), dict) else None
    ids = [i for i in (rec.get("ids") or []) if isinstance(i, str)]
    ask = _ask_text(rec.get("ask"))

    if verdict is None:
        item.flag("verdict-not-in-record", "the hand-in record carries no verdict; join mine-all.txt (--verdicts) to supply it")
    elif verdict != "passed":
        item.flag("verdict-not-passed", "verdict is " + repr(verdict) + "; only passed hand-ins are candidates for a checked link")

    if kind == "counter":
        item.flag("kind-not-a-link", "counter hand-in asks whether a source contradicts or limits a claim; no (A, verb, B) in the record")
        _reading(item, layer, short, rec, verdict, hand_in)
        return item
    if kind == "paper":
        pairs = (answer or {}).get("pairs") or []
        item.flag("kind-paper-pairs", "whole-paper read with " + str(len(pairs)) + " stated pair(s); pair labels are not in the record, and each pair needs the same verb/sign/magnitude decisions")
        _reading(item, layer, short, rec, verdict, hand_in)
        return item

    subject, obj = rec.get("subject"), rec.get("object")
    if not subject or not obj:
        item.flag("endpoints-missing", "subject or object is missing")
        _reading(item, layer, short, rec, verdict, hand_in)
        return item
    a_id, b_id = _ek_for(layer, subject), _ek_for(layer, obj)
    if not a_id or not b_id:
        item.flag("endpoint-id-unrecognised", "subject " + repr(subject) + " or object " + repr(obj) + " is not an ontology id of the form NS:ID")
        _reading(item, layer, short, rec, verdict, hand_in)
        return item

    labels = labels_from_ask(ask)
    if labels:
        a_label, rel_phrase, b_label = labels
    else:
        a_label, rel_phrase, b_label = subject, None, obj
        item.flag("label-not-in-record", "no '<A> <relation> <B>' phrase found in the ask; the ontology id is used as the term label")
    item.terms[a_id] = (a_label + " (" + subject + ")" if labels else subject, None)
    item.terms[b_id] = (b_label + " (" + obj + ")" if labels else obj, None)

    # (A, verb, B): the compact form carries A and B without a verb (gate: open compact-verb, PDL 9.6).
    item.statements.append("? " + a_id + " " + b_id + " ;")
    relation = (answer or {}).get("relation") or rec.get("relation") or rel_phrase
    item.flag(
        "verb-synset-open",
        "relation " + repr(relation) + ": og supplies a relation word, not a VERB synset; the closed verb set is open (PDL open item 6), so (A, verb, B) is written as the compact '? A B' with no verb",
    )
    item.candidate["triple"] = {"A": a_id, "relation": relation, "B": b_id}

    stated = (answer or {}).get("stated")
    if answer is None:
        item.flag("answer-missing", "answer is null; what the paper states is not in the record")
    elif stated == "stated":
        item.candidate["sign_candidate"] = "+"
        item.flag("sign-rule-open", "passed verdict and stated='stated': sign '+' is the candidate, but whether a passed reading signs the link is Steven's call")
    elif stated == "not_stated":
        item.candidate["sign_candidate"] = "- or ?"
        item.flag("sign-rule-open", "stated='not_stated': a passed reading that the paper does not state the link; '-' (scoped to this paper) or '?' is open, and a '-' may not rest on scoped absence alone (gate check 9)")
    elif stated == "stated_differently":
        item.flag("sign-rule-open", "stated='stated_differently': the paper states a different relation; which sign, if any, is open")
    else:
        item.flag("stated-missing", "answer.stated is " + repr(stated))
    item.flag("magnitude-missing", "no confidence is in the og dump, so no signed phase '+m'/'-m' is written; the statement stays '?'")

    papers = [p for p in (_paper_source(i) for i in ids) if p]
    if not ids:
        item.flag("witness-paper-missing", "ids is empty: no paper id to witness the link")
    elif not papers:
        item.flag("witness-paper-unrecognised", "ids " + repr(ids) + " are not PMC/PMID ids")
    spans = (answer or {}).get("spans") or []
    quotes = [s for s in spans if isinstance(s, dict) and s.get("quote")]
    if papers and quotes:
        form, src, slug = papers[0]
        p_id = "ek:" + layer + ":" + slug
        item.terms[p_id] = (ids[0], src)
        claim_label = (a_label + " " + rel_phrase + " " + b_label) if labels else (ask or short)
        c_id = "ek:" + layer + ":claim-" + short
        item.terms[c_id] = (claim_label, None)
        item.verbs.add("v:state")
        sp = quotes[0]
        span = ""
        if isinstance(sp.get("start"), int) and isinstance(sp.get("end"), int) and 0 <= sp["start"] <= sp["end"]:
            span = " @" + str(sp["start"]) + ".." + str(sp["end"])
        item.statements.append(
            "LINK " + layer + ":og-" + short + "-states : ? (" + p_id + ", v:state, " + c_id + ") "
            "SCOPE " + quote("reading: what paper " + ids[0] + " states (not a claim that the biology is true)") + " "
            "WITNESS [P] source_quote " + src + span + " " + quote(sp["quote"]) + " ;"
        )
        item.flag("witness-shape-open", "the [P] quote is attached to a '(paper, v:state, claim)' LINK (the plain-English front-end's shape), not to the (A, verb, B) compact statement, which cannot carry a witness")
        if len(ids) > 1:
            item.flag("multiple-papers", str(len(ids)) + " paper ids; only the first is used as witness source")
    elif papers:
        item.flag("witness-quote-missing", "paper " + ids[0] + " is named but the answer has no verbatim span quote; a [P] source_quote needs the quoted text, so no witness is written")

    _reading(item, layer, short, rec, verdict, hand_in)
    return item


def _reading(item: Item, layer, short, rec, verdict, hand_in):
    answer = rec.get("answer") if isinstance(rec.get("answer"), dict) else None
    parts = ["og rd hand-in on task " + short]
    if hand_in:
        parts.append("hand-in " + hand_in)
    parts.append("kind " + str(rec.get("kind")))
    if verdict:
        parts.append("hub verdict " + verdict)
    if answer is None:
        parts.append("answer null")
    else:
        for k in ("stated", "relation", "effect", "direction", "organism", "study", "finding"):
            if k in answer and answer[k] is not None:
                parts.append(k + " " + str(answer[k]))
    if rec.get("ids"):
        parts.append("papers " + ", ".join(rec["ids"]))
    text = "; ".join(parts) + "."
    if answer and answer.get("note"):
        text += " Note: " + str(answer["note"])
    item.statements.append("READING " + layer + ":og-" + short + "-handin BY [R] og-rd " + quote(text) + " ;")


# ---------------------------------------------------------------- rows

def map_row(show: dict, *, layer="rd", piq=None) -> Item:
    task = show.get("task") if isinstance(show.get("task"), dict) else show
    tid = str(task.get("id") or "")
    short = tid[:12] or "unknown"
    kind = task.get("kind") or "row"
    item = Item(item_id=short, kind=kind, source_kind="row")
    ask = _ask_text(task.get("ask"))
    if not ask:
        item.flag("ask-missing", "row has no ask text")
        return item
    result = task.get("result")
    if isinstance(result, dict) and result.get("result"):
        item.verdict = result.get("result")
    cand = {"piq": "PIQ:" + layer + "-" + short, "proposition": ask, "row_kind": kind, "state": task.get("state")}
    payload = task.get("ask", {}).get("payload") if isinstance(task.get("ask"), dict) else None
    if isinstance(payload, dict):
        for k in ("disease", "subject", "object", "relation"):
            if payload.get(k) is not None:
                cand[k] = payload[k]
    accept = task.get("accept")
    if isinstance(accept, dict):
        cand["accept"] = accept
    item.candidate = cand
    if kind not in ("hunt", "claim", "paper", "recheck"):
        item.flag("row-kind-not-one-question", "row kind " + repr(kind) + " is a direction/goal, not one open proposition; mapping it to a PIQ is open")
    if piq and all(piq.get(k) for k in ("fixed", "seems", "check")):
        item.statements.append(
            "PIQ PIQ:" + layer + "-" + short + " : " + quote(ask)
            + " FIXED " + quote(piq["fixed"]) + " SEEMS " + piq["seems"]
            + " CHECK " + quote(piq["check"]) + " ;"
        )
        item.flag("piq-clauses-caller-supplied", "FIXED, SEEMS and CHECK were supplied by the caller, not read from the og dump")
    else:
        item.flag("piq-fixed-missing", "PIQ requires FIXED (why the truth value is fixed today); the row has no such field")
        item.flag("piq-seems-missing", "PIQ requires SEEMS viable|unclear; the row has no such field")
        acc = json.dumps(accept, sort_keys=True) if accept is not None else "none"
        item.flag("piq-check-missing", "PIQ requires one CHECK; the row's accept is " + acc + ", an acceptance rule, not stated as the one check step")
    if isinstance(task.get("blocked"), dict):
        item.flag("row-blocked", "row is blocked: " + json.dumps(task["blocked"], sort_keys=True))
    return item


def map_board_task(t: dict, *, layer="rd", piq=None) -> Item:
    item = map_row({"task": t}, layer=layer, piq=piq)
    item.source_kind = "board"
    return item


# ---------------------------------------------------------------- document

def build_document(items: list[Item], *, layer="rd") -> str:
    terms: dict = {}
    verbs: set = set()
    for it in items:
        for k, v in it.terms.items():
            terms.setdefault(k, v)
        verbs |= it.verbs
    lines = [
        "-- OpenGoat -> PDL bridge output (non-blocking sidecar over saved og dumps). Created with AI assistance.",
        "-- Form only: '?' statements and READINGs; open mapping questions are listed in the bridge report.",
        "E0 PIN " + E0_PIN_TOKEN + " SHA256 " + E0_PIN_SHA256 + " ;",
        "LAYER " + layer + " OVER E0 @" + E0_PIN_TOKEN + " EK " + layer + " @<not-computed> ;",
    ]
    if "v:state" in verbs:
        vid, syn, a1, a2, gloss = V_STATE
        lines.append("VERB " + vid + " = SENSE " + syn + " ARGS (" + a1 + ", " + a2 + ") ;   -- OEWN 2025: " + gloss)
    if terms:
        lines.append("EK " + layer + " OVER E0 @" + E0_PIN_TOKEN + " HASH <not-computed> {")
        for tid in sorted(terms):
            label, src = terms[tid]
            lines.append("  TERM " + tid + " = " + quote(label) + " DEF " + (src if src else "NOT_WRITTEN") + " ;")
        lines.append("}")
    lines.append("")
    for it in items:
        if it.statements:
            lines.append("-- og " + it.source_kind + " " + it.item_id + " (" + it.kind + ")")
            lines.extend(it.statements)
    return "\n".join(lines) + "\n"


def map_dump(kind, data, *, layer="rd", verdicts: dict | None = None, claims: dict | None = None,
             piq=None, only_passed=False) -> list[Item]:
    if not _LAYER_RE.match(layer):
        raise ValueError("invalid layer name " + repr(layer))
    items: list[Item] = []
    if kind == "row":
        items.append(map_row(data, layer=layer, piq=piq))
    elif kind == "board":
        for t in data.get("tasks") or []:
            items.append(map_board_task(t, layer=layer, piq=piq))
    elif kind == "handin":
        recs = data if isinstance(data, list) else [data]
        for rec in recs:
            task = str(rec.get("task") or "")[:12]
            v = (verdicts or {}).get(task)
            verdict, hand_in = (v[0], v[1]) if v else (None, None)
            if only_passed and verdict != "passed":
                continue
            items.append(map_handin(rec, layer=layer, verdict=verdict, hand_in=hand_in))
    elif kind == "mine":
        for row in data:
            if "unparsed" in row:
                it = Item(item_id="line-" + str(row["line"]), kind="unparsed", source_kind="mine")
                it.flag("mine-line-unparsed", row["unparsed"][:200])
                items.append(it)
                continue
            if row["type"] != "hand-in":
                it = Item(item_id=row["task"], kind=row["type"], source_kind="mine", verdict=row["verdict"])
                it.flag("not-a-hand-in", "mine-all row is a " + row["type"] + " (" + row["verdict"] + "); not mapped")
                items.append(it)
                continue
            if only_passed and row["verdict"] != "passed":
                continue
            rec = (claims or {}).get(row["task"])
            if rec is None:
                it = Item(item_id=row["task"], kind="hand-in", source_kind="mine", verdict=row["verdict"])
                it.flag("hand-in-body-missing", "mine-all.txt lists hand-in id, task id and verdict only; subject, object, relation, answer and paper are not in it (supply the hand-in records with --claims)")
                items.append(it)
                continue
            items.append(map_handin(rec, layer=layer, verdict=row["verdict"], hand_in=row["hand_in"]))
    else:
        raise ValueError("unknown kind " + repr(kind))
    return items


def index_claims(data) -> dict:
    recs = data if isinstance(data, list) else [data]
    return {str(r.get("task") or "")[:12]: r for r in recs if isinstance(r, dict)}


def index_verdicts(rows: list[dict]) -> dict:
    out = {}
    for r in rows:
        if "unparsed" not in r and r.get("type") == "hand-in":
            out[r["task"]] = (r["verdict"], r["hand_in"])
    return out


def gate(document: str, items: list[Item], *, repo: str | None = None, filename="<og-bridge>"):
    """Run the unchanged strict parser and form gate on the document.

    Returns (doc or None, unowned error strings, parse error or None).
    """
    if repo:
        ctx = context_for(filename, root=repo)
    else:
        from pathlib import Path
        here = Path(__file__).resolve().parent.parent
        ctx = context_for(filename, root=str(here)) if (here / "docs" / "PDL-v0.md").is_file() else Context()
    try:
        doc = run(document, ctx=ctx, filename=filename)
    except ParseError as exc:
        return None, [], str(exc)
    owners = {}
    for it in items:
        for s in it.statements:
            m = re.match(r"^(?:LINK|READING) (\S+)", s)
            if m:
                owners[m.group(1)] = it
    unowned = []
    for f in doc.findings:
        if f.severity != "error":
            continue
        owner = owners.get(f.node_id)
        if owner is None and f.node_id:
            for it in items:
                if f.node_id in it.terms and len([x for x in items if f.node_id in x.terms]) == 1:
                    owner = it
                    break
        if owner is None:
            unowned.append(f.format())
        else:
            owner.gate_errors.append(f.format())
    return doc, unowned, None
