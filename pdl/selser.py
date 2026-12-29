"""Selective serializer for PDL v1.

A clean node is emitted as the exact source slice it was parsed from.
A dirty node with an original span is rebuilt by copying the untouched
gaps and splicing `_emit` of each child, so a nested clean span — in
particular an untouched `[A]` quote — stays byte-identical. A node that
was never in the source is rendered from its attributes.

Created with AI assistance.
"""

from __future__ import annotations

from pdl.ir import SelserError, fmt_mag, fmt_source, fmt_value, fmt_witness, mark_dirty, quote

_LEAVES = frozenset({"string", "phase", "id", "tag", "semi", "brace"})


def serialize(doc, if_match=None, if_none_match=None):
    if if_match is not None or if_none_match is not None:
        from pdl.concurrency import check_preconditions
        check_preconditions(doc, if_match=if_match, if_none_match=if_none_match)
    return _emit(doc, doc.source or "")


def set_text(node, value):
    """Replace a string leaf, or the quote of a reading / witness."""
    if node.kind == "reading":
        target = node.attrs.get("text_node")
        if target is None:
            raise SelserError("this reading has no editable text (TEXT_NOT_IN_REPO)")
        return set_text(target, value)
    if node.kind == "witness":
        return set_text(node.attrs["text_node"], value)
    if node.kind != "string":
        raise SelserError(f"set_text does not apply to {node.kind}")
    node.attrs["value"] = value
    parent = node.parent
    while parent is not None:
        if parent.attrs.get("text_node") is node:
            parent.attrs["text"] = value
        parent = parent.parent
    mark_dirty(node)
    return node


def set_phase(link, sign, magnitude):
    if link.kind != "link":
        raise SelserError("set_phase applies to a LINK")
    phase = link.attrs.get("phase_node")
    if phase is None:
        raise SelserError("LINK has no phase node")
    phase.attrs["sign"] = sign
    phase.attrs["magnitude"] = magnitude
    link.attrs["sign"] = sign
    link.attrs["magnitude"] = magnitude
    link.meta.sign = sign
    link.meta.magnitude = magnitude
    mark_dirty(phase)
    return link


def add_witness(link, *, tag, kind, text, source=None, span_range=None):
    """Append a witness before the LINK's semicolon. Existing spans stay put."""
    if link.kind != "link":
        raise SelserError("add_witness applies to a LINK")
    from pdl.ir import Node

    attrs = {
        "tag": tag,
        "kind": kind,
        "text": text,
        "source": source,
        "span_range": span_range,
    }
    node = Node("witness")
    node.attrs = dict(attrs)
    node.meta.tag = tag
    node.meta.provenance = {"kind": kind, "source": source, "span": span_range, "tag": tag}
    node.meta.can_witness = True
    link.attrs.setdefault("witnesses", []).append(dict(attrs))
    # Section 4.3 order: WITNESS comes before ECHO, GIVEN, BEARS_ON and SESSION.
    anchor = next(
        (c for c in link.children if c.kind in ("echo", "given", "bears_on", "session", "semi")),
        None,
    )
    link.insert_before(node, anchor, separator="\n  ")
    return node


def _emit(node, src):
    if node.deleted:
        from pdl.audit import is_audit_record, refuse_hard_delete
        if is_audit_record(node):
            refuse_hard_delete(node)
        return ""
    if node.replaced_by is not None:
        return _emit(node.replaced_by, src)
    if node.span is not None and not node.dirty:
        return src[node.span[0]:node.span[1]]
    if node.kind in _LEAVES:
        return canonical(node)
    if node.span is None:
        return canonical(node)
    if node.children or node.insertions:
        return _splice(node, src)
    return canonical(node)


def _splice(node, src):
    children = [c for c in node.children if c.span is not None]
    children.sort(key=lambda c: c.span[0])
    out = []
    cursor = node.span[0]
    parent_end = node.span[1]
    for child in children:
        if child.span[0] < node.span[0] or child.span[1] > parent_end:
            raise SelserError(
                f"{child.kind} span {child.span} falls outside {node.kind} {node.span}"
            )
        if child.span[0] < cursor:
            raise SelserError(
                f"overlapping span in {node.kind}: {child.kind} at {child.span}"
            )
        for inserted in node.insertions:
            if inserted.before is child:
                if inserted.separator:
                    out.append(inserted.separator)
                out.append(_emit(inserted, src))
        out.append(src[cursor:child.span[0]])
        if child.deleted:
            from pdl.audit import is_audit_record, refuse_hard_delete
            if is_audit_record(child):
                refuse_hard_delete(child)
        else:
            out.append(_emit(child, src))
        cursor = child.span[1]
    for inserted in node.insertions:
        if inserted.before is None:
            if inserted.separator:
                out.append(inserted.separator)
            out.append(_emit(inserted, src))
    out.append(src[cursor:parent_end])
    return "".join(out)


def canonical(node):
    kind = node.kind
    attrs = node.attrs
    renderer = _CANON.get(kind)
    if renderer is None:
        raise SelserError(f"no canonical form for {kind}")
    return renderer(node, attrs)


def _canon_string(_node, attrs):
    return quote(attrs.get("value") or "")


def _canon_phase(_node, attrs):
    if attrs.get("sign") == "?":
        return "?"
    return f"{attrs['sign']}{fmt_mag(attrs['magnitude'])}"


def _canon_id(_node, attrs):
    return attrs.get("text") or attrs.get("id") or ""


def _canon_tag(_node, attrs):
    return "[" + attrs["tag"] + "]"


def _canon_semi(_node, _attrs):
    return ";"


def _canon_brace(_node, attrs):
    return attrs.get("text") or "}"


def _canon_collapsed(_node, attrs):
    return "COLLAPSED TO " + attrs["id"]


def _canon_witness(_node, attrs):
    return fmt_witness(attrs)


def _join_statements(nodes):
    lines = []
    for node in nodes:
        if node.deleted:
            continue
        text = canonical(node).rstrip()
        if text:
            lines.append(text)
    if not lines:
        return ""
    return "\n".join(lines) + "\n"


def _canon_document(node, _attrs):
    return _join_statements(list(node.children) + [n for n in node.insertions if n.before is None])


def _canon_e0pin(_node, attrs):
    return f"E0 PIN {attrs['token']} SHA256 {attrs['sha256']} ;"


def _canon_verb(_node, attrs):
    args = attrs.get("args") or ["agent", "process"]
    text = (
        f"VERB {attrs['id']} = SENSE {attrs['synset']} "
        f"ARGS ({args[0]}, {args[1]})"
    )
    if attrs.get("inverse"):
        text += " INVERSE " + attrs["inverse"]
    return text + " ;"


def _canon_entity(_node, attrs):
    text = f"ENTITY {attrs['id']} = SENSE {attrs['synset']}"
    if attrs.get("label"):
        text += " AS " + quote(attrs["label"])
    return text + " ;"


def _canon_term(_node, attrs):
    text = f"TERM {attrs['id']} = {quote(attrs.get('label') or '')}"
    if attrs.get("overrides"):
        text += " OVERRIDES " + attrs["overrides"]
    if attrs.get("xid"):
        text += " XID " + attrs["xid"]
    return text + " DEF " + fmt_source(attrs.get("definition")) + " ;"


def _canon_ek(_node, attrs):
    terms = attrs.get("terms") or []
    body = "\n".join("  " + _canon_term(None, term) for term in terms)
    return (
        f"EK {attrs['layer']} OVER E0 @{attrs['e0']} HASH {attrs['hash']} {{\n"
        f"{body}\n}}"
    )


def _canon_layer(_node, attrs):
    text = f"LAYER {attrs['layer']} OVER E0 @{attrs['e0']}"
    if attrs.get("ek"):
        text += f" EK {attrs['ek']} @{attrs.get('ek_hash') or '<not-computed>'}"
    uses = attrs.get("uses") or []
    if uses:
        text += " USES " + ", ".join(uses)
    return text + " ;"


def _canon_reading(_node, attrs):
    text = f"READING {attrs['id']} BY [{attrs['tag']}] {attrs['who']}"
    if attrs.get("at"):
        if attrs.get("at_quoted", True):
            text += " AT " + quote(str(attrs["at"]))
        else:
            text += " AT " + str(attrs["at"])
    if attrs.get("text_not_in_repo"):
        text += " TEXT_NOT_IN_REPO"
    else:
        text += " " + quote(attrs.get("text") or "")
    return text + " ;"


def _canon_piq(_node, attrs):
    lines = [f"PIQ {attrs['id']} : {quote(attrs.get('proposition') or '')}"]
    lines.append("  FIXED " + quote(attrs.get("fixed") or ""))
    lines.append("  SEEMS " + (attrs.get("seems") or "viable"))
    lines.append("  CHECK " + quote(attrs.get("check") or ""))
    if attrs.get("source"):
        lines.append("  SOURCE " + fmt_source(attrs["source"]))
    if attrs.get("collapsed_to"):
        lines.append("  COLLAPSED TO " + attrs["collapsed_to"])
    if attrs.get("from_reading"):
        lines.append("  FROM READING " + attrs["from_reading"])
    return "\n".join(lines) + " ;"


def _canon_link(_node, attrs):
    phase = "?" if attrs.get("sign") == "?" else f"{attrs['sign']}{fmt_mag(attrs['magnitude'])}"
    lines = [
        f"LINK {attrs['id']} : {phase} ({attrs['subject']}, {attrs['verb']}, {attrs['object']})"
    ]
    context = attrs.get("context")
    if context:
        pairs = ", ".join(f"{key}: {fmt_value(val)}" for key, val in context.items())
        lines.append(f"  CONTEXT {{ {pairs} }}")
    if attrs.get("scope"):
        lines.append("  SCOPE " + quote(attrs["scope"]))
    for witness in attrs.get("witnesses") or []:
        lines.append("  " + fmt_witness(witness))
    echo = attrs.get("echo")
    if echo:
        lines.append("  " + _fmt_echo(echo))
    if attrs.get("given"):
        lines.append("  GIVEN " + attrs["given"])
    if attrs.get("bears_on"):
        lines.append("  BEARS_ON " + ", ".join(attrs["bears_on"]))
    if attrs.get("session"):
        lines.append("  SESSION " + attrs["session"])
    return "\n".join(lines) + " ;"


def _fmt_echo(echo):
    form = echo.get("form")
    if form == "independent_of":
        text = "ECHO independent_of " + ", ".join(echo.get("refs") or [])
    elif form == "reflection_of":
        text = f"ECHO reflection_of {echo.get('ref')} EXTRA_R {fmt_mag(echo.get('extra_r', 0))}"
    else:
        text = "ECHO unchecked"
    if echo.get("note"):
        text += " " + quote(echo["note"])
    return text


def _canon_say(_node, attrs):
    text = "SAY " + attrs["who"]
    if attrs.get("on"):
        text += " ON " + ", ".join(attrs["on"])
    if attrs.get("tag"):
        text += " [" + attrs["tag"] + "]"
    return text + " " + quote(attrs.get("text") or "") + " ;"


def _canon_count(_node, attrs):
    text = "COUNT ON " + attrs["on"]
    if attrs.get("tag"):
        text += " [" + attrs["tag"] + "]"
    pairs = attrs.get("pairs") or []
    body = ", ".join(f"{key}: {fmt_value(val)}" for key, val in pairs)
    return text + " " + body + " ;"


def _canon_answer(_node, attrs):
    text = (
        f"ANSWER {attrs['id']} OF {attrs['of']} FROM READING {attrs['from_reading']} "
        f"LINK {attrs['link']}"
    )
    if attrs.get("check"):
        text += " CHECK " + quote(attrs["check"])
    if attrs.get("by"):
        text += " BY " + attrs["by"]
    if attrs.get("at"):
        text += " AT " + quote(str(attrs["at"]))
    if attrs.get("embedding"):
        text += " EMBEDDING " + attrs["embedding"]
    return text + " ;"


def _canon_searched(_node, attrs):
    text = (
        f"SEARCHED ({attrs['subject']}, {attrs['verb']}, {attrs['object']}) "
        f"IN {attrs['in']} QUERY {quote(attrs.get('query') or '')} HITS {attrs['hits']}"
    )
    if attrs.get("session"):
        text += " SESSION " + attrs["session"]
    return text + " ;"


def _canon_gg(_node, attrs):
    at = attrs.get("at")
    at_text = quote(str(at)) if isinstance(at, str) and not _bare_token(str(at)) else str(at)
    return (
        f"GG FROM {attrs['from']} TO {attrs['to']} TRUST {attrs['trust']} "
        f"AT {at_text} TTL {attrs['ttl']} CARRIES {attrs['carries']} ;"
    )


def _canon_transition(_node, attrs):
    if attrs.get("op") == "supersede":
        text = (
            f"SUPERSEDE {attrs['target']} WITH {attrs['successor']} "
            f"REASON {quote(attrs.get('reason') or '')}"
        )
    else:
        text = f"RETRACT {attrs['target']} REASON {quote(attrs.get('reason') or '')}"
    lines = [text]
    for witness in attrs.get("witnesses") or []:
        lines.append("  " + fmt_witness(witness))
    return "\n".join(lines) + " ;"


def _canon_compact(_node, attrs):
    phase = "?" if attrs.get("sign") == "?" else f"{attrs['sign']}{fmt_mag(attrs['magnitude'])}"
    if attrs.get("infix"):
        return f"{attrs['subject']} ? {attrs['object']} ;"
    parts = [attrs["subject"]]
    if attrs.get("verb"):
        parts.append(attrs["verb"])
    parts.append(attrs["object"])
    return phase + " " + " ".join(parts) + " ;"


def _bare_token(text):
    return bool(text) and all(c.isalnum() or c in "_./@:+-" for c in text) and " " not in text


_CANON = {
    "string": _canon_string,
    "phase": _canon_phase,
    "id": _canon_id,
    "tag": _canon_tag,
    "semi": _canon_semi,
    "brace": _canon_brace,
    "collapsed_to": _canon_collapsed,
    "witness": _canon_witness,
    "document": _canon_document,
    "e0pin": _canon_e0pin,
    "verb": _canon_verb,
    "entity": _canon_entity,
    "term": _canon_term,
    "ek": _canon_ek,
    "layer": _canon_layer,
    "reading": _canon_reading,
    "piq": _canon_piq,
    "link": _canon_link,
    "say": _canon_say,
    "count": _canon_count,
    "answer": _canon_answer,
    "searched": _canon_searched,
    "gg": _canon_gg,
    "compact": _canon_compact,
    "transition": _canon_transition,
}
