"""Ek term binding.

Explicit ids already written in a statement are never rewritten (PDL
v0.4.1 section 3.6). Surface-label lookup is a separate function: E0
first, then the layer's Ek, with a collision when both exist and the Ek
term does not declare OVERRIDES. E0 senses are injected by the caller;
this pass does not vendor WordNet. Created with AI assistance.
"""

from __future__ import annotations

from pdl.ir import add_finding


def ek_bind(doc, ctx=None):
    ctx = ctx or _empty()
    index = {}
    by_label = {}
    verbs = set()
    for source in [doc] + list(getattr(ctx, "libraries", None) or []):
        _harvest(source, index, by_label, verbs)
    doc.meta.term_index = index
    doc.meta.verbs = verbs
    for node in doc.walk():
        if node.kind == "id" and node.attrs.get("form") == "ek":
            _bind_id(doc, node, index)
        elif node.kind == "id" and node.attrs.get("form") == "e0":
            node.meta.binding = {
                "id": node.attrs["text"],
                "layer": "e0",
                "resolved": True,
                "explicit": True,
            }
        elif node.kind == "term":
            _note_term(doc, node, ctx)
    return doc


def term_status(doc, eid):
    """RESOLVED, DEF_OPEN, or UNRESOLVED for one endpoint id."""
    if not eid:
        return "unresolved"
    if str(eid).startswith("e0:"):
        return "resolved"
    index = doc.meta.term_index or {}
    rec = index.get(eid)
    if not rec or rec.get("resolved") is False:
        return "unresolved"
    if rec.get("def_open"):
        return "def_open"
    return "resolved"


def embedding_for(doc, subject, obj):
    states = [term_status(doc, subject), term_status(doc, obj)]
    if "unresolved" in states:
        return "UNRESOLVED"
    if "def_open" in states:
        return "DEF_OPEN"
    return "RESOLVED"


def resolve_label(doc, layer, label, ctx=None):
    """Resolve a surface label. Does not change any id already written."""
    ctx = ctx or _empty()
    e0 = (getattr(ctx, "e0_labels", None) or {}).get(label)
    ambiguous = label in (getattr(ctx, "e0_ambiguous", None) or set())
    ek = None
    for rec in (doc.meta.term_index or {}).values():
        if rec.get("layer") == layer and rec.get("label") == label:
            ek = rec
            break
    if ambiguous and ek is None and not e0:
        return {"result": "ambiguous", "label": label}
    if e0 and not ambiguous and ek and not ek.get("overrides"):
        return {"result": "collision", "label": label, "e0": e0, "ek": ek["id"]}
    if ek and ek.get("overrides"):
        return {
            "result": "ek",
            "id": ek["id"],
            "def_open": bool(ek.get("def_open")),
            "overrides": ek.get("overrides"),
        }
    if e0 and not ambiguous:
        return {"result": "e0", "id": "e0:" + _slug(label), "sense": e0, "label": label}
    if ek:
        return {"result": "ek", "id": ek["id"], "def_open": bool(ek.get("def_open"))}
    return {"result": "unresolved", "label": label}


def _harvest(doc, index, by_label, verbs):
    for node in doc.walk():
        if node.kind == "term":
            rec = {
                "id": node.attrs["id"],
                "label": node.attrs.get("label"),
                "layer": node.attrs["id"].split(":")[1] if node.attrs["id"].count(":") >= 2 else None,
                "def_open": bool(node.attrs.get("def_open")),
                "definition": node.attrs.get("definition"),
                "overrides": node.attrs.get("overrides"),
                "resolved": True,
            }
            index[rec["id"]] = rec
            if rec["layer"] is not None:
                by_label[(rec["layer"], rec["label"])] = rec
        elif node.kind == "verb":
            verbs.add(node.attrs["id"])


def _bind_id(doc, node, index):
    ident = node.attrs["text"]
    rec = index.get(ident)
    if rec is None:
        node.meta.binding = {"id": ident, "resolved": False, "explicit": True}
        return
    node.meta.binding = {
        "id": ident,
        "label": rec.get("label"),
        "layer": rec.get("layer"),
        "def_open": rec.get("def_open"),
        "overrides": rec.get("overrides"),
        "resolved": True,
        "explicit": True,
    }
    node.meta.def_open = bool(rec.get("def_open"))


def _note_term(doc, node, ctx):
    if node.attrs.get("def_open"):
        add_finding(
            doc, "open", "def-open",
            f"{node.attrs['id']} has DEF NOT_WRITTEN (def: open)",
            node,
        )
    labels = getattr(ctx, "e0_labels", None) or {}
    label = node.attrs.get("label")
    if label in labels and not node.attrs.get("overrides"):
        add_finding(
            doc, "error", "ek-collision",
            f"{node.attrs['id']} label {label!r} also has E0 sense {labels[label]} "
            "and does not declare OVERRIDES",
            node,
        )


def _slug(label):
    return label.strip().lower().replace(" ", "-")


class _empty:
    libraries = ()
    e0_labels = {}
    e0_ambiguous = frozenset()
