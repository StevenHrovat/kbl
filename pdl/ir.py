"""Typed IR nodes for PDL v1.

A node is both a concrete syntax node (source span, children) and the
semantic record the postprocessors and the HTML adapter read (`attrs`,
`meta`). `meta` is out of band: writing it does not dirty the node, so
selective serialization still copies the original bytes.

Created with AI assistance.
"""

from __future__ import annotations

import re

SCHEMA_VERSION = "pdl/v1"
PDL_VERSION = "1"


class ParseError(Exception):
    def __init__(self, message, source=None, index=None, filename=None):
        self.filename = filename
        self.index = index
        where = filename or "<string>"
        if source is not None and index is not None:
            line = source.count("\n", 0, index) + 1
            col = index - source.rfind("\n", 0, index)
            where = f"{where}:{line}:{col}"
        super().__init__(f"{where}: {message}")
        self.message = message


class SelserError(Exception):
    pass


class CollapseError(Exception):
    """The quarter-turn was refused. The document is left unchanged."""


class Finding:
    __slots__ = ("severity", "code", "message", "span", "node_id")

    def __init__(self, severity, code, message, span=None, node_id=None):
        self.severity = severity  # error, warning, open, info
        self.code = code
        self.message = message
        self.span = span
        self.node_id = node_id

    def to_dict(self):
        return {
            "severity": self.severity,
            "code": self.code,
            "message": self.message,
            "span": list(self.span) if self.span else None,
            "node_id": self.node_id,
        }

    def format(self):
        span = ""
        if self.span:
            span = f" @{self.span[0]}..{self.span[1]}"
        ident = f" [{self.node_id}]" if self.node_id else ""
        return f"{self.severity.upper():7} {self.code}{ident}{span}: {self.message}"


class Meta:
    """Out-of-band provenance and gate state. Not part of the surface text."""

    def __init__(self):
        self.ring = None            # "IM" or "GG"
        self.tag = None             # A, P, R, AI
        self.sign = None            # +, -, ?
        self.magnitude = None
        self.g0_id = None
        self.binding = None         # Ek / E0 resolution record
        self.piq_state = None       # open, collapsed_true, collapsed_false
        self.quarter_turn = False   # the CHECK act, never a resting phase
        self.embedding = None       # RESOLVED, DEF_OPEN, UNRESOLVED
        self.def_open = False
        self.held = None            # voting hold under an uncollapsed / false PIQ
        self.voting_phase = None    # phase used for voting; written sign stays put
        self.provenance = None
        self.can_change_sign = None
        self.can_collapse = None
        self.can_witness = None
        self.term_index = None
        self.verbs = None
        self.g0 = None
        self.schema_version = None
        self.record_state = "active"   # active, superseded, retracted
        self.superseded_by = None
        self.transition = None
        self.idempotency = None        # document ledger; not surface text

    def to_dict(self):
        raw = {
            "ring": self.ring,
            "tag": self.tag,
            "sign": self.sign,
            "magnitude": self.magnitude,
            "g0_id": self.g0_id,
            "binding": self.binding,
            "piq_state": self.piq_state,
            "quarter_turn": self.quarter_turn or None,
            "embedding": self.embedding,
            "def_open": self.def_open or None,
            "held": self.held,
            "voting_phase": self.voting_phase,
            "provenance": self.provenance,
            "schema_version": self.schema_version,
            "record_state": None if self.record_state in (None, "active") else self.record_state,
            "superseded_by": self.superseded_by,
            "transition": self.transition,
        }
        return {k: v for k, v in raw.items() if v is not None}


class Node:
    def __init__(self, kind, span=None):
        self.kind = kind
        self.span = span                # (start, end) into Document.source, or None
        self.attrs = {}
        self.children = []              # parsed, span-bearing parts
        self.insertions = []            # synthetic siblings, each with .before
        self.meta = Meta()
        self.dirty = False
        self.deleted = False
        self.replaced_by = None
        self.parent = None
        self.before = None
        self.separator = ""
        self.source = ""                # set on the document only
        self.filename = None
        self.findings = []              # set on the document only

    def adopt(self, child):
        child.parent = self
        self.children.append(child)
        return child

    def insert_before(self, node, anchor, separator="\n"):
        """Insert a synthetic node before `anchor` (a child) or at the end."""
        node.parent = self
        node.before = anchor
        node.separator = separator
        self.insertions.append(node)
        mark_dirty(self)
        return node

    def walk(self):
        yield self
        for child in list(self.children) + list(self.insertions):
            yield from child.walk()

    def find_id(self, ident):
        """The statement or term that *defines* `ident`, not a reference to it."""
        for node in self.walk():
            if node.kind in _DEFINERS and node.attrs.get("id") == ident:
                return node
        return None

    def statements(self):
        """Top-level statements in source order, then end-anchored insertions."""
        if self.kind != "document":
            return []
        spanned = [c for c in self.children if c.span is not None]
        spanned.sort(key=lambda c: c.span[0])
        synthetic = [c for c in self.children if c.span is None and not c.deleted]
        spanned.extend(synthetic)
        spanned.extend(n for n in self.insertions if n.before is None)
        return spanned

    def node_id(self):
        return self.attrs.get("id") or self.attrs.get("text")


_DEFINERS = frozenset({
    "link", "reading", "piq", "answer", "verb", "entity", "term",
    "ek", "layer", "e0pin",
})


def stamp_document(doc):
    """Name the schema and make sure the idempotency ledger exists."""
    doc.meta.schema_version = SCHEMA_VERSION
    if doc.meta.idempotency is None:
        doc.meta.idempotency = {}
    if not doc.meta.record_state:
        doc.meta.record_state = "active"
    return doc


def envelope(body):
    """Versioned JSON object. `body` is the resource, not a second schema key."""
    payload = {"schema_version": SCHEMA_VERSION}
    payload.update(body)
    return payload


def mark_dirty(node):
    while node is not None:
        node.dirty = True
        node = node.parent


def quote(text):
    escaped = (
        text.replace("\\", "\\\\")
        .replace('"', '\\"')
        .replace("\n", "\\n")
        .replace("\r", "\\r")
        .replace("\t", "\\t")
    )
    return '"' + escaped + '"'


def fmt_mag(magnitude):
    if isinstance(magnitude, int):
        return str(magnitude)
    value = float(magnitude)
    if value == int(value) and abs(value) < 1e15:
        return str(int(value))
    return f"{value:.12f}".rstrip("0").rstrip(".")


def fmt_value(value):
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, int):
        return str(value)
    if isinstance(value, float):
        return fmt_mag(value)
    text = str(value)
    if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_./@:+-]*", text):
        return text
    return quote(text)


def fmt_source(source):
    if not source or source.get("form") == "not_written":
        return "NOT_WRITTEN"
    form = source.get("form")
    if form == "pmid":
        return "PMID " + str(source["pmid"])
    if form == "pmc":
        return "PMC " + str(source["pmc"])
    if form == "commit":
        text = "COMMIT " + str(source["commit"])
        if source.get("path"):
            text += " " + source["path"]
        return text
    if form == "hand_in":
        return "HAND_IN " + str(source["hand_in"])
    if form == "string":
        return quote(source.get("text") or "")
    return source.get("text") or ""


def fmt_witness(attrs):
    parts = ["WITNESS", "[" + attrs["tag"] + "]", attrs["kind"]]
    if attrs.get("source"):
        parts.append(fmt_source(attrs["source"]))
    span = attrs.get("span_range")
    if span:
        parts.append(f"@{span[0]}..{span[1]}")
    parts.append(quote(attrs.get("text") or ""))
    return " ".join(parts)


def add_finding(doc, severity, code, message, node=None):
    span = node.span if node is not None else None
    node_id = node.node_id() if node is not None else None
    finding = Finding(severity, code, message, span=span, node_id=node_id)
    doc.findings.append(finding)
    return finding
