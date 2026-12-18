"""Staged PDL v1 pipeline.

1. Tokenizer (`pdl.tokenize`).
2. Parser, then syntax transformers (`pdl.transform`).
3. Modular postprocessors: Ek binding, G0 verification, optional PIQ
   quarter-turn, then the v0.4.1 form gates.

Created with AI assistance.
"""

from __future__ import annotations

import json
from pathlib import Path

from pdl.parser import parse, read_source
from pdl.passes.ek_bind import ek_bind
from pdl.passes.g0_root import g0_root, load_root
from pdl.passes.gates import gates
from pdl.passes.piq_collapse import piq_collapse
from pdl.tokenize import tokenize
from pdl.transform import transform

PASSES = ("ek_bind", "g0_root", "piq_collapse", "gates")


class Context:
    def __init__(self):
        self.root = None
        self.libraries = []
        self.e0_labels = {}
        self.e0_ambiguous = set()
        self.collapses = []
        self.span_text = {}
        self.expand_compacts = False
        self.compact_layer = "kbl"
        self.compact_verb = None
        self.repo_root = None


def run(source, ctx=None, filename=None):
    """Tokenize, parse, transform, and postprocess one document."""
    if isinstance(source, (bytes, bytearray)):
        source = bytes(source).decode("utf-8")
    tokens = tokenize(source)
    doc = parse(source, filename=filename, tokens=tokens)
    return analyse(doc, ctx)


def analyse(doc, ctx=None):
    transform(doc, ctx)
    return postprocess(doc, ctx)


def postprocess(doc, ctx=None):
    doc.findings = []
    from pdl.commands import reconcile_transitions
    reconcile_transitions(doc)
    ek_bind(doc, ctx)
    g0_root(doc, ctx)
    piq_collapse(doc, ctx)
    gates(doc, ctx)
    return doc


def validate(doc, ctx=None):
    """Run the semantic passes. Returns (doc, errors)."""
    postprocess(doc, ctx)
    errors = [f for f in doc.findings if f.severity == "error"]
    return doc, errors


def load(path, ctx=None, analyse_doc=True):
    source = read_source(path)
    if ctx is None:
        ctx = context_for(path)
    tokens = tokenize(source)
    doc = parse(source, filename=str(path), tokens=tokens)
    if analyse_doc:
        analyse(doc, ctx)
    return doc


def context_for(path, root=None):
    """Libraries and the G0 record for a file inside a KBL checkout."""
    ctx = Context()
    root_path = Path(root) if root else repo_root_from(path)
    if root_path is None:
        return ctx
    ctx.repo_root = root_path
    g0_path = root_path / "harness" / "ROOT-G0.json"
    if g0_path.is_file():
        ctx.root = load_root(g0_path)
    target = Path(path).resolve() if path else None
    libraries = []
    for ek in sorted(root_path.glob("layers/*/ek.pdl")):
        if target is not None and ek.resolve() == target:
            continue
        libraries.append(parse(read_source(ek), filename=str(ek)))
    verbs = root_path / "e0" / "verbs.pdl"
    if verbs.is_file() and (target is None or verbs.resolve() != target):
        libraries.append(parse(read_source(verbs), filename=str(verbs)))
    ctx.libraries = libraries
    return ctx


def repo_root_from(path):
    start = Path(path).resolve()
    candidates = [start] if start.is_dir() else []
    candidates.extend(start.parents)
    for parent in candidates:
        if (parent / "docs" / "PDL-v0.md").is_file() and (parent / "harness" / "ROOT-G0.json").is_file():
            return parent
    return None


def repo_pdl_files(root):
    root = Path(root)
    found = []
    for base in ("e0", "layers"):
        base_path = root / base
        if not base_path.is_dir():
            continue
        found.extend(p for p in base_path.rglob("*.pdl") if p.is_file())
    return sorted(found)


def findings_json(doc):
    return json.dumps([f.to_dict() for f in doc.findings], indent=2, sort_keys=True)
