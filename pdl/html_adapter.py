"""HTML5 + RDFa adapter for PDL v1.

The surface claim is element text. Provenance, the G0 pointer, sign and
magnitude, Ek bindings, and PIQ state ride in RDFa attributes and a
`data-pdl` JSON bag (the same split Parsoid makes with RDFa plus an
out-of-band attribute; this is a clean-room shape, not that code).

Import rebuilds a synthetic IR. It does not pretend to recover original
byte offsets. Created with AI assistance.
"""

from __future__ import annotations

import html
import json

from html.parser import HTMLParser

from pdl.ir import PDL_VERSION, SCHEMA_VERSION, Node, stamp_document
from pdl.problem import Problem, problem_type

_NS = "https://kbl.local/ns/pdl#"
_VOID = frozenset({"meta", "link", "br", "img", "hr"})


def to_html(doc, title="PDL v1"):
    g0 = doc.meta.g0 or {}
    article = {
        "schema_version": SCHEMA_VERSION,
        "pdl": PDL_VERSION,
        "g0": {
            "id": g0.get("id"),
            "sha256": g0.get("sha256"),
            "verified": bool(g0.get("verified")),
            "cited": g0.get("cited") or [],
        },
    }
    parts = [
        "<!DOCTYPE html>",
        f'<html prefix="pdl: {_NS}" data-pdl-version="{PDL_VERSION}">',
        "<head>",
        '<meta charset="utf-8"/>',
        f"<title>{_esc(title)}</title>",
    ]
    if g0.get("id"):
        parts.append(
            f'<link rel="pdl:g0" href="urn:g0:{_esc(g0["id"])}" resource="urn:g0:{_esc(g0["id"])}"/>'
        )
    parts.append("</head>")
    parts.append("<body>")
    parts.append(
        f'<article typeof="pdl:Document" about="urn:pdl:doc" data-pdl-version="{PDL_VERSION}" data-pdl="{_attr_json(article)}">'
    )
    for stmt in _export_statements(doc):
        parts.append(_emit_statement(stmt))
    parts.append("</article>")
    parts.append("</body>")
    parts.append("</html>")
    return "\n".join(parts) + "\n"


def from_html(text):
    builder = _Builder()
    builder.feed(text)
    builder.close()
    article = _find(builder.top, "article")
    doc = Node("document", span=None)
    doc.source = ""
    doc.findings = []
    stamp_document(doc)
    payload = _data(article) if article else {}
    _require_version(article, payload)
    g0 = payload.get("g0") or {}
    doc.meta.g0 = {
        "id": g0.get("id"),
        "sha256": g0.get("sha256"),
        "verified": bool(g0.get("verified")),
        "cited": g0.get("cited") or [],
        "record_ok": bool(g0.get("id")),
        "citations_ok": True,
    }
    doc.meta.g0_id = g0.get("id")
    if article is None:
        return doc
    for section in _elements(article, "section"):
        if section["attrs"].get("typeof") == "pdl:Term":
            continue
        stmt = _statement_from(section)
        if stmt is not None:
            stmt.meta.g0_id = doc.meta.g0_id
            doc.adopt(stmt)
    return doc


def _export_statements(doc):
    nodes = []
    for node in doc.statements():
        nodes.append(node)
        if node.kind == "ek":
            continue
    # EK terms are exported inside the EK section, from the live term nodes.
    return nodes


def _emit_statement(node):
    kind = node.kind
    payload = _public(node)
    payload["kind"] = kind
    payload["ring"] = node.meta.ring
    if node.meta.g0_id:
        payload["g0"] = node.meta.g0_id
    if node.meta.binding:
        payload["binding"] = node.meta.binding
    if node.meta.piq_state:
        payload["piq_state"] = node.meta.piq_state
    if node.meta.held is not None:
        payload["held"] = node.meta.held
    if node.meta.voting_phase:
        payload["voting_phase"] = node.meta.voting_phase
    if node.meta.embedding and "embedding" not in payload:
        payload["embedding"] = node.meta.embedding
    if node.meta.def_open:
        payload["def_open"] = True
    if node.meta.record_state not in (None, "active"):
        payload["record_state"] = node.meta.record_state
    if node.meta.superseded_by:
        payload["superseded_by"] = node.meta.superseded_by
    typeof = "pdl:" + kind[:1].upper() + kind[1:]
    about = ""
    if payload.get("id"):
        about = f' about="pdl:{_esc(payload["id"])}"'
    content = ""
    if kind == "link":
        sign = payload.get("sign")
        mag = payload.get("magnitude")
        phase = "?" if sign == "?" else f"{sign}{mag}"
        content = f' property="pdl:sphase" content="{_esc(str(phase))}"'
    lines = [
        f'<section typeof="{typeof}"{about}{content} data-pdl="{_attr_json(payload)}">'
    ]
    lines.extend(_surface(node, payload))
    lines.append("</section>")
    return "\n".join(lines)


def _surface(node, payload):
    kind = node.kind
    if kind == "link":
        rows = [
            '<p property="pdl:claim">'
            f'<span property="pdl:subject" resource="{_esc(payload.get("subject") or "")}">'
            f'{_esc(payload.get("subject") or "")}</span> '
            f'<span property="pdl:verb" resource="{_esc(payload.get("verb") or "")}">'
            f'{_esc(payload.get("verb") or "")}</span> '
            f'<span property="pdl:object" resource="{_esc(payload.get("object") or "")}">'
            f'{_esc(payload.get("object") or "")}</span>'
            "</p>"
        ]
        for witness in payload.get("witnesses") or []:
            rows.append(_witness_html(witness))
        for ref in payload.get("bears_on") or []:
            rows.append(
                f'<a rel="pdl:bearsOn" resource="pdl:{_esc(ref)}">{_esc(ref)}</a>'
            )
        return rows
    if kind == "reading":
        if payload.get("text_not_in_repo"):
            return ['<p property="pdl:text" content="TEXT_NOT_IN_REPO"></p>']
        return [f'<p property="pdl:text">{_esc(payload.get("text") or "")}</p>']
    if kind == "piq":
        return [f'<p property="pdl:proposition">{_esc(payload.get("proposition") or "")}</p>']
    if kind == "say":
        return [f'<p property="pdl:text">{_esc(payload.get("text") or "")}</p>']
    if kind == "ek":
        rows = []
        for term in _term_nodes(node):
            rows.append(_term_html(term))
        return rows
    if kind == "term":
        return [_term_html(node)]
    if kind == "answer":
        return [
            f'<p property="pdl:answer">OF {_esc(payload.get("of") or "")} '
            f'LINK {_esc(payload.get("link") or "")}</p>'
        ]
    if kind == "transition":
        label = f"{payload.get('op') or ''} {payload.get('target') or ''}".strip()
        return [f'<p property="pdl:transition">{_esc(label)}</p>']
    if kind in ("entity", "verb", "e0pin", "layer", "count", "searched", "gg", "compact"):
        label = payload.get("id") or payload.get("token") or payload.get("layer") or kind
        return [f'<p property="pdl:label">{_esc(str(label))}</p>']
    return []


def _term_nodes(ek):
    found = [c for c in ek.children if c.kind == "term"]
    if found:
        return found
    nodes = []
    for attrs in ek.attrs.get("terms") or []:
        node = Node("term")
        node.attrs = dict(attrs)
        nodes.append(node)
    return nodes


def _term_html(node):
    payload = _public(node)
    payload["kind"] = "term"
    label = payload.get("label") or ""
    return (
        f'<section typeof="pdl:Term" about="pdl:{_esc(payload.get("id") or "")}" '
        f'data-pdl="{_attr_json(payload)}">'
        f'<span property="pdl:label">{_esc(label)}</span>'
        "</section>"
    )


def _witness_html(witness):
    payload = {
        "tag": witness.get("tag"),
        "kind": witness.get("kind"),
        "source": witness.get("source"),
        "span_range": witness.get("span_range"),
    }
    return (
        f'<blockquote property="pdl:witness" typeof="pdl:Witness" data-pdl="{_attr_json(payload)}">'
        f'<span property="pdl:quote">{_esc(witness.get("text") or "")}</span>'
        "</blockquote>"
    )


def _statement_from(section):
    payload = _data(section)
    kind = payload.get("kind") or _kind_from_typeof(section["attrs"].get("typeof"))
    if not kind or kind == "document":
        return None
    node = Node(kind, span=None)
    node.meta.ring = payload.get("ring")
    node.meta.g0_id = payload.get("g0")
    node.meta.piq_state = payload.get("piq_state")
    node.meta.held = payload.get("held")
    node.meta.voting_phase = payload.get("voting_phase")
    node.meta.embedding = payload.get("embedding")
    node.meta.def_open = bool(payload.get("def_open"))
    node.meta.binding = payload.get("binding")
    node.meta.tag = payload.get("tag")
    if payload.get("record_state"):
        node.meta.record_state = payload["record_state"]
    if payload.get("superseded_by"):
        node.meta.superseded_by = payload["superseded_by"]
    node.meta.sign = payload.get("sign")
    node.meta.magnitude = payload.get("magnitude")
    attrs = {k: v for k, v in payload.items() if k not in ("kind", "ring", "g0", "binding", "piq_state", "held", "voting_phase")}
    if kind == "link":
        attrs["witnesses"] = _witnesses_from(section, attrs.get("witnesses") or [])
    if kind == "reading":
        text = _prop_text(section, "pdl:text")
        if text is not None and not attrs.get("text_not_in_repo"):
            attrs["text"] = text
    if kind == "piq":
        text = _prop_text(section, "pdl:proposition")
        if text is not None:
            attrs["proposition"] = text
    if kind == "say":
        text = _prop_text(section, "pdl:text")
        if text is not None:
            attrs["text"] = text
    if kind == "ek":
        terms = []
        for child in _elements(section, "section"):
            if child["attrs"].get("typeof") != "pdl:Term":
                continue
            term_payload = _data(child)
            label = _prop_text(child, "pdl:label")
            if label is not None:
                term_payload["label"] = label
            term_payload.setdefault("kind", "term")
            terms.append({k: v for k, v in term_payload.items() if k != "kind"})
        if terms:
            attrs["terms"] = terms
    node.attrs = attrs
    return node


def _witnesses_from(section, fallback):
    found = []
    for quote in _walk_elements(section):
        if quote["attrs"].get("typeof") != "pdl:Witness":
            continue
        payload = _data(quote)
        text = _prop_text(quote, "pdl:quote")
        if text is None:
            text = _text(quote)
        payload["text"] = text or ""
        found.append(payload)
    return found or fallback


def _prop_text(el, prop):
    for child in _walk_elements(el):
        if child["attrs"].get("property") == prop:
            return _text(child)
    return None


def _kind_from_typeof(typeof):
    if not typeof or not typeof.startswith("pdl:"):
        return None
    name = typeof.split(":", 1)[1]
    return name[:1].lower() + name[1:] if name else None


def _public(node):
    out = {}
    for key, value in node.attrs.items():
        if key.endswith("_node") or isinstance(value, Node):
            continue
        out[key] = _jsonable(value)
    return out


def _jsonable(value):
    if isinstance(value, tuple):
        return list(value)
    if isinstance(value, list):
        return [_jsonable(v) for v in value]
    if isinstance(value, dict):
        return {k: _jsonable(v) for k, v in value.items()}
    return value


def _attr_json(payload):
    return _esc(json.dumps(payload, ensure_ascii=False, separators=(",", ":")))


def _esc(text):
    return html.escape(str(text), quote=True)


class _Builder(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.top = []
        self.stack = []

    def handle_starttag(self, tag, attrs):
        el = {"tag": tag, "attrs": dict(attrs), "children": []}
        if self.stack:
            self.stack[-1]["children"].append(el)
        else:
            self.top.append(el)
        if tag not in _VOID:
            self.stack.append(el)

    def handle_startendtag(self, tag, attrs):
        el = {"tag": tag, "attrs": dict(attrs), "children": []}
        if self.stack:
            self.stack[-1]["children"].append(el)
        else:
            self.top.append(el)

    def handle_endtag(self, tag):
        for i in range(len(self.stack) - 1, -1, -1):
            if self.stack[i]["tag"] == tag:
                del self.stack[i:]
                break

    def handle_data(self, data):
        if self.stack and data:
            self.stack[-1]["children"].append(data)


def _elements(el, tag):
    if el is None:
        return []
    return [c for c in el["children"] if isinstance(c, dict) and c["tag"] == tag]


def _walk_elements(el):
    for child in el.get("children") or []:
        if isinstance(child, dict):
            yield child
            yield from _walk_elements(child)


def _find(nodes, tag):
    for node in nodes:
        if not isinstance(node, dict):
            continue
        if node["tag"] == tag:
            return node
        found = _find(node["children"], tag)
        if found is not None:
            return found
    return None


def _text(el):
    parts = []
    for child in el.get("children") or []:
        if isinstance(child, str):
            parts.append(child)
        else:
            parts.append(_text(child))
    return "".join(parts).strip()


def _require_version(article, payload):
    attr = None if article is None else (article.get("attrs") or {}).get("data-pdl-version")
    schema = payload.get("schema_version")
    if attr not in (None, PDL_VERSION) or schema not in (None, SCHEMA_VERSION):
        raise Problem(
            type=problem_type("unsupported-version"),
            title="Unsupported PDL version",
            status=400,
            detail=f"this parser reads {SCHEMA_VERSION} (data-pdl-version {PDL_VERSION})",
            instance=attr or schema,
        )


def _data(el):
    raw = (el.get("attrs") or {}).get("data-pdl")
    if not raw:
        return {}
    try:
        data = json.loads(raw)
    except json.JSONDecodeError:
        return {}
    return data if isinstance(data, dict) else {}
