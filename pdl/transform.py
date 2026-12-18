"""Syntax-level transformers, run after parse and before the semantic passes.

Ring tags are filled in by the parser. Compact statements stay as sugar
until a caller asks for expansion, so an untouched document still
serializes byte-for-byte. Created with AI assistance.
"""

from __future__ import annotations

from pdl.ir import Node, add_finding, mark_dirty


def transform(doc, ctx=None):
    if ctx is not None and getattr(ctx, "expand_compacts", False):
        expand_compacts(doc, ctx)
    return doc


def expand_compacts(doc, ctx=None):
    """Replace compact sugar with a LINK. Other statements stay byte-identical."""
    layer = getattr(ctx, "compact_layer", None) or "kbl"
    default_verb = getattr(ctx, "compact_verb", None)
    n = 0
    for node in list(doc.children):
        if node.kind != "compact" or node.deleted:
            continue
        n += 1
        verb = node.attrs.get("verb") or default_verb
        if not verb:
            add_finding(
                doc, "open", "compact-verb",
                "compact form has no verb; expansion needs one (PDL open item 6)",
                node,
            )
            continue
        link = Node("link")
        link.attrs = {
            "id": f"{layer}:c{n}",
            "sign": node.attrs.get("sign"),
            "magnitude": node.attrs.get("magnitude"),
            "subject": _as_id(node.attrs.get("subject"), layer),
            "verb": verb if str(verb).startswith("v:") else "v:" + str(verb),
            "object": _as_id(node.attrs.get("object"), layer),
            "witnesses": [],
            "bears_on": [],
            "given": None,
            "scope": None,
            "context": None,
            "session": None,
            "echo": None,
        }
        link.meta.sign = link.attrs["sign"]
        link.meta.magnitude = link.attrs["magnitude"]
        link.meta.ring = "IM"
        node.replaced_by = link
        mark_dirty(node)
    return doc


def _as_id(text, layer):
    if text is None:
        return "e0:missing"
    if ":" in text:
        return text
    return f"e0:{text}"
