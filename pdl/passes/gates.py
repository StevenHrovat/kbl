"""Form gates from PDL v0.4.1 section 4.4.

The gate checks shape and provenance. It does not judge meaning, and it
does not change a sign, a magnitude, or a PIQ. SAY, COUNT, ANSWER, and
the GG envelope are the outer ring: they are recorded and then ignored
by checks 1–6. Created with AI assistance.
"""

from __future__ import annotations

import re

from pdl.ir import add_finding
from pdl.passes.ek_bind import embedding_for, term_status

_GG = frozenset({"say", "count", "answer", "gg", "transition"})
_DECIMAL_RE = re.compile(r"^[0-9]+(?:\.[0-9]+)?$")
_SYNSET_RE = re.compile(r"^oewn-[0-9]+-[nvasr]$")
_ASCII_INT_RE = re.compile(r"^[0-9]+$")
_HEX_RE = re.compile(r"^[0-9a-fA-F]+$")
_SHA256_RE = re.compile(r"^[0-9a-fA-F]{64}$")
_COMMIT_REPO_HEX_RE = re.compile(r"^[^@\s]+@[0-9a-fA-F]+$")


def _exact_unit_status(mag, mag_text=None):
    """Exact comparison of a nonnegative decimal against [0, 1].

    Returns 'zero', 'ok' (in (0, 1]), or 'out' (< 0, > 1, or non-decimal).
    """
    text = mag_text if mag_text is not None else (None if mag is None else str(mag))
    if text is None or not _DECIMAL_RE.fullmatch(text):
        return "out"
    int_part, _, frac_part = text.partition(".")
    int_stripped = int_part.lstrip("0")
    frac_nonzero = any(c != "0" for c in frac_part)
    if not int_stripped:
        return "ok" if frac_nonzero else "zero"
    if int_stripped == "1" and not frac_nonzero:
        return "ok"
    return "out"


def _exact_is_zero(val, val_text=None):
    text = val_text if val_text is not None else (None if val is None else str(val))
    if text is None or not _DECIMAL_RE.fullmatch(text):
        return False
    int_part, _, frac_part = text.partition(".")
    return all(c == "0" for c in int_part) and all(c == "0" for c in frac_part)


def gates(doc, ctx=None):
    ctx = ctx or _Empty()
    verbs = doc.meta.verbs or set()
    _check_duplicate_ids(doc)
    for node in doc.walk():
        if node.kind in _GG:
            _mark_inert(node)
            add_finding(
                doc, "info", "gg-inert",
                f"{node.kind.upper()} is GG-ring: it never changes a sign, "
                "never collapses a PIQ, and is never a witness",
                node,
            )
            # Check 7 keeps ANSWER out of checks 1–6. Check 8 still stamps it.
            if node.kind == "answer":
                _check_answer(doc, node)
        elif node.kind == "link":
            _check_link(doc, node, verbs, ctx)
        elif node.kind == "compact":
            _check_compact(doc, node, verbs, ctx)
        elif node.kind == "piq":
            _check_piq(doc, node)
        elif node.kind == "searched":
            add_finding(
                doc, "info", "searched-absence",
                "SEARCHED is scoped absence, not a sign and not a falsity",
                node,
            )
        elif node.kind == "reading" and node.attrs.get("text_not_in_repo"):
            node.meta.can_witness = False
            add_finding(
                doc, "info", "text-not-in-repo",
                "TEXT_NOT_IN_REPO is a placeholder, never a witness",
                node,
            )
        elif node.kind == "phase":
            _check_phase(doc, node)
        elif node.kind == "ek":
            _check_ek(doc, node)
        elif node.kind == "entity":
            _check_synset(doc, node, node.attrs.get("synset"), "ENTITY")
        elif node.kind == "verb":
            _check_synset(doc, node, node.attrs.get("synset"), "VERB")
        elif node.kind == "e0pin":
            _check_e0pin(doc, node)
        elif node.kind == "layer":
            _check_layer(doc, node)
    _check_searched_not_falsity(doc)
    return doc


def _mark_inert(node):
    node.meta.ring = "GG"
    node.meta.can_change_sign = False
    node.meta.can_collapse = False
    node.meta.can_witness = False


def _check_phase(doc, node):
    sign = node.attrs.get("sign")
    mag = node.attrs.get("magnitude")
    mag_text = node.attrs.get("magnitude_text")
    if sign == "?":
        return
    if mag is None and mag_text is None:
        add_finding(doc, "error", "magnitude-bounds", "a signed phase needs a magnitude", node)
        return
    status = _exact_unit_status(mag, mag_text)
    shown = mag_text if mag_text is not None else mag
    if status == "out":
        add_finding(
            doc, "error", "magnitude-bounds",
            f"magnitude {shown} is outside [0, 1]",
            node,
        )
    elif status == "zero":
        add_finding(
            doc, "warning", "magnitude-zero",
            "signed magnitude 0 is open (PDL question 9.14); the data writes '?'",
            node,
        )


def _check_link(doc, node, verbs, ctx):
    sign = node.attrs.get("sign")
    mag = node.attrs.get("magnitude")
    mag_text = node.attrs.get("magnitude_text")
    if sign in ("+", "-"):
        status = _exact_unit_status(mag, mag_text)
        shown = mag_text if mag_text is not None else mag
        if status == "out":
            add_finding(
                doc, "error", "magnitude-bounds",
                f"{node.attrs.get('id')} magnitude {shown} is outside [0, 1]",
                node,
            )
        elif status == "zero":
            add_finding(
                doc, "warning", "magnitude-zero",
                f"{node.attrs.get('id')} has a signed magnitude of 0",
                node,
            )
    verb = node.attrs.get("verb")
    if verb not in verbs:
        add_finding(
            doc, "error", "verb-undeclared",
            f"{node.attrs.get('id')} uses {verb}, which is not a declared VERB",
            node,
        )
    for endpoint in (node.attrs.get("subject"), node.attrs.get("object")):
        _check_endpoint(doc, node, endpoint, sign)
    witnesses = list(node.attrs.get("witnesses") or [])
    for child in list(node.children) + list(node.insertions):
        if child.kind in _GG:
            add_finding(
                doc, "error", "say-as-witness",
                f"{child.kind.upper()} is attached to {node.attrs.get('id')} "
                "but a GG-ring statement is never a witness",
                node,
            )
    strong = [w for w in witnesses if w.get("tag") in ("P", "A")]
    if sign in ("+", "-") and not strong:
        add_finding(
            doc, "error", "signed-needs-witness",
            f"{node.attrs.get('id')} is signed and has no [P] or [A] witness; "
            "[R] and [AI] alone can only make '?'",
            node,
        )
    for witness in witnesses:
        _check_witness(doc, node, witness, ctx)
    echo = node.attrs.get("echo")
    if echo and echo.get("form") == "reflection_of":
        extra = echo.get("extra_r")
        extra_text = echo.get("extra_r_text")
        if not _exact_is_zero(extra, extra_text):
            add_finding(
                doc, "error", "echo-extra-r",
                f"{node.attrs.get('id')} ECHO reflection_of requires EXTRA_R 0",
                node,
            )
    _check_given(doc, node)


def _check_witness(doc, link, witness, ctx):
    tag = witness.get("tag")
    kind = witness.get("kind")
    source = witness.get("source")
    text = witness.get("text")
    has_source = bool(source) and not (source.get("form") == "string" and not source.get("text"))
    if source:
        _check_source(doc, link, source)
    if tag == "P" and not has_source:
        add_finding(
            doc,
            "error" if kind == "source_quote" else "warning",
            "p-source-required",
            f"{link.attrs.get('id')} [P] {kind or 'witness'} has no source",
            link,
        )
    if tag == "A" and (not has_source or not text):
        add_finding(
            doc, "error", "a-witness-source",
            f"{link.attrs.get('id')} [A] witness needs a source and verbatim text",
            link,
        )
    if text == "TEXT_NOT_IN_REPO":
        add_finding(
            doc, "error", "text-not-in-repo-witness",
            "TEXT_NOT_IN_REPO is never a witness",
            link,
        )
    span = witness.get("span_range")
    corpus = getattr(ctx, "span_text", None) or {}
    if span and source and source.get("form") == "commit":
        key = (source.get("commit"), source.get("path"), tuple(span))
        if key in corpus and corpus[key] != text:
            add_finding(
                doc, "error", "span-bytes",
                f"{link.attrs.get('id')} witness span does not match the supplied text",
                link,
            )
        elif key not in corpus:
            add_finding(
                doc, "info", "span-unchecked",
                f"{link.attrs.get('id')} span @{span[0]}..{span[1]} was not byte-checked",
                link,
            )


def _check_given(doc, node):
    given = node.attrs.get("given")
    if not given:
        return
    piq = doc.find_id(given)
    if piq is None or piq.kind != "piq":
        add_finding(
            doc, "error", "given-missing",
            f"{node.attrs.get('id')} is GIVEN {given}, which is not a PIQ in this document",
            node,
        )
        node.meta.held = True
        node.meta.voting_phase = "?"
        return
    released = _collapsed_positive(doc, piq)
    if released:
        node.meta.held = False
        node.meta.voting_phase = node.attrs.get("sign")
        add_finding(
            doc, "info", "given-released",
            f"{node.attrs.get('id')} is released with its written sign; "
            f"{given} collapsed to +",
            node,
        )
    else:
        node.meta.held = True
        node.meta.voting_phase = "?"
        add_finding(
            doc, "info", "held-at-question",
            f"{node.attrs.get('id')} is held at ? for voting; {given} is not collapsed to +",
            node,
        )


def _collapsed_positive(doc, piq):
    target = piq.attrs.get("collapsed_to")
    if not target:
        return False
    link = doc.find_id(target)
    if link is None or link.kind != "link":
        return False
    return link.attrs.get("sign") == "+"


def _check_piq(doc, node):
    if node.attrs.get("source"):
        _check_source(doc, node, node.attrs.get("source"))
    target = node.attrs.get("collapsed_to")
    if not target:
        if node.meta.piq_state is None:
            node.meta.piq_state = "open"
        return
    link = doc.find_id(target)
    if link is None or link.kind != "link":
        add_finding(
            doc, "error", "collapse-target",
            f"{node.attrs.get('id')} COLLAPSED TO {target}, which is not a LINK here",
            node,
        )
        return
    if link.attrs.get("sign") not in ("+", "-"):
        add_finding(
            doc, "error", "collapse-target",
            f"{node.attrs.get('id')} COLLAPSED TO {target}, which is not a signed LINK",
            node,
        )
        return
    node.meta.piq_state = "collapsed_true" if link.attrs.get("sign") == "+" else "collapsed_false"


def _check_answer(doc, node):
    piq = doc.find_id(node.attrs.get("of"))
    if piq is None or piq.kind != "piq":
        add_finding(
            doc, "error", "answer-mismatch",
            f"{node.attrs.get('id')} OF {node.attrs.get('of')} does not name a PIQ",
            node,
        )
        return
    if piq.attrs.get("collapsed_to") != node.attrs.get("link"):
        add_finding(
            doc, "error", "answer-mismatch",
            f"{node.attrs.get('id')} LINK {node.attrs.get('link')} does not match "
            f"{piq.attrs.get('id')} COLLAPSED TO {piq.attrs.get('collapsed_to')}",
            node,
        )
    from_reading = node.attrs.get("from_reading")
    reading = doc.find_id(from_reading)
    if reading is None or reading.kind != "reading":
        add_finding(
            doc, "error", "answer-mismatch",
            f"{node.attrs.get('id')} FROM READING {from_reading} does not name a READING",
            node,
        )
    if piq.attrs.get("from_reading") and piq.attrs.get("from_reading") != from_reading:
        add_finding(
            doc, "error", "answer-mismatch",
            f"{node.attrs.get('id')} FROM READING does not match its PIQ",
            node,
        )
    link = doc.find_id(node.attrs.get("link"))
    if link is None or link.kind != "link":
        add_finding(
            doc, "error", "answer-mismatch",
            f"{node.attrs.get('id')} names a missing LINK",
            node,
        )
        computed = "UNRESOLVED"
    else:
        computed = embedding_for(doc, link.attrs.get("subject"), link.attrs.get("object"))
    written = node.attrs.get("embedding")
    node.meta.embedding = computed
    if written is None:
        add_finding(
            doc, "info", "embedding-unstamped",
            f"{node.attrs.get('id')} EMBEDDING is unstamped; the gate would write {computed}",
            node,
        )
    elif written != computed:
        add_finding(
            doc, "error", "embedding-stamp",
            f"{node.attrs.get('id')} says EMBEDDING {written}; the gate stamps {computed}",
            node,
        )


def _check_searched_not_falsity(doc):
    searched = []
    for node in doc.walk():
        if node.kind == "searched":
            searched.append((node.attrs.get("subject"), node.attrs.get("verb"), node.attrs.get("object")))
    if not searched:
        return
    for node in doc.walk():
        if node.kind != "link" or node.attrs.get("sign") != "-":
            continue
        triple = (node.attrs.get("subject"), node.attrs.get("verb"), node.attrs.get("object"))
        if triple not in searched:
            continue
        strong = [w for w in (node.attrs.get("witnesses") or []) if w.get("tag") in ("P", "A")]
        if not strong:
            add_finding(
                doc, "error", "searched-not-falsity",
                f"{node.attrs.get('id')} is '-' and rests on SEARCHED alone; "
                "a zero hit count is scoped absence, not falsity",
                node,
            )



_SYMBOL_DEFINERS = frozenset({"link", "reading", "piq", "answer", "verb", "entity", "term"})


def _check_duplicate_ids(doc):
    seen_sym = {}
    seen_ek = {}
    seen_layer = {}
    seen_e0pin = {}
    for node in doc.walk():
        if node.deleted:
            continue
        kind = node.kind
        ident = node.attrs.get("id")
        if not ident:
            continue
        if kind in _SYMBOL_DEFINERS:
            prev = seen_sym.get(ident)
            if prev is not None:
                if (
                    prev.kind == "link"
                    and kind == "link"
                    and prev.attrs.get("sign") in ("+", "-")
                    and node.attrs.get("sign") in ("+", "-")
                    and prev.attrs.get("sign") != node.attrs.get("sign")
                ):
                    msg = (
                        f"duplicate id {ident} with conflicting signs "
                        f"({prev.attrs.get('sign')} vs {node.attrs.get('sign')})"
                    )
                else:
                    msg = f"duplicate id {ident} (already defined as {prev.kind.upper()})"
                add_finding(doc, "error", "duplicate-id", msg, node)
            else:
                seen_sym[ident] = node
        elif kind == "ek":
            if ident in seen_ek:
                add_finding(doc, "error", "duplicate-id", f"duplicate EK block for layer {ident}", node)
            else:
                seen_ek[ident] = node
        elif kind == "layer":
            if ident in seen_layer:
                add_finding(doc, "error", "duplicate-id", f"duplicate LAYER declaration for {ident}", node)
            else:
                seen_layer[ident] = node
        elif kind == "e0pin":
            prev = seen_e0pin.get(ident)
            if prev is not None:
                if prev.attrs.get("sha256") != node.attrs.get("sha256"):
                    add_finding(
                        doc, "error", "e0-pin-conflict",
                        f"conflicting E0 PIN {ident}: {prev.attrs.get('sha256')} vs {node.attrs.get('sha256')}",
                        node,
                    )
                else:
                    add_finding(doc, "error", "duplicate-id", f"duplicate E0 PIN {ident}", node)
            else:
                seen_e0pin[ident] = node


def _check_endpoint(doc, node, endpoint, sign, *, allow_bare_undecided=False):
    label = node.attrs.get("id") or node.kind
    text = "" if endpoint is None else str(endpoint)
    if not (text.startswith("e0:") or text.startswith("ek:")):
        if allow_bare_undecided and sign == "?":
            add_finding(
                doc, "open", "e0-unresolved",
                f"{label} endpoint {text!r} is an unresolved surface label",
                node,
            )
        else:
            add_finding(
                doc, "error", "invalid-endpoint",
                f"{label} endpoint {text!r} must be an e0: or ek: id",
                node,
            )
        return
    if text.startswith("e0:"):
        if term_status(doc, text) == "unresolved":
            severity = "error" if sign in ("+", "-") else "open"
            add_finding(
                doc, severity, "e0-unresolved",
                f"{label} endpoint {text} is not a declared E0 ENTITY",
                node,
            )
        return
    index = doc.meta.term_index or {}
    rec = index.get(text)
    if rec is None or rec.get("resolved") is False:
        severity = "error" if sign in ("+", "-") else "open"
        add_finding(
            doc, severity, "ek-unresolved",
            f"{label} endpoint {text} is not in the layer Ek",
            node,
        )
        return
    visible = getattr(doc.meta, "visible_ek_layers", None)
    if visible is not None and rec.get("layer") not in visible:
        severity = "error" if sign in ("+", "-") else "open"
        add_finding(
            doc, severity, "ek-layer-scope",
            f"{label} endpoint {text} belongs to layer {rec.get('layer')!r}, "
            "which is not visible without USES",
            node,
        )


def _check_compact(doc, node, verbs, ctx):
    if node.replaced_by is not None and node.replaced_by.kind == "link":
        _check_link(doc, node.replaced_by, verbs, ctx)
        return
    sign = node.attrs.get("sign")
    if sign in ("+", "-"):
        add_finding(
            doc, "error", "signed-needs-witness",
            "signed compact statement has no [P] or [A] witness; "
            "expand to a LINK with witnesses before passing the gate",
            node,
        )
    verb = node.attrs.get("verb")
    if verb is not None:
        if verb not in verbs:
            add_finding(
                doc, "error", "verb-undeclared",
                f"compact statement uses {verb}, which is not a declared VERB",
                node,
            )
    else:
        add_finding(
            doc, "open", "compact-verb",
            "compact statement omits a verb (PDL open item 9.6)",
            node,
        )
    for endpoint in (node.attrs.get("subject"), node.attrs.get("object")):
        _check_endpoint(doc, node, endpoint, sign, allow_bare_undecided=True)


def _is_placeholder(text):
    return isinstance(text, str) and len(text) >= 2 and text.startswith("<") and text.endswith(">")


def _check_synset(doc, node, synset, what):
    if not synset or not _SYNSET_RE.fullmatch(str(synset)):
        add_finding(
            doc, "error", "invalid-synset",
            f"{what} {node.attrs.get('id')} synset {synset!r} does not match oewn-<digits>-(n|v|a|s|r)",
            node,
        )


def _check_source(doc, node, source):
    if not isinstance(source, dict):
        return
    form = source.get("form")
    if form == "pmid":
        val = str(source.get("pmid") or "")
        if not _ASCII_INT_RE.fullmatch(val):
            add_finding(doc, "error", "invalid-source", f"PMID {val!r} must be an integer", node)
    elif form == "pmc":
        val = str(source.get("pmc") or "")
        if not _ASCII_INT_RE.fullmatch(val):
            add_finding(doc, "error", "invalid-source", f"PMC {val!r} must be an integer", node)
    elif form == "commit":
        val = str(source.get("commit") or "")
        if not (_HEX_RE.fullmatch(val) or _COMMIT_REPO_HEX_RE.fullmatch(val)):
            add_finding(doc, "error", "invalid-source", f"COMMIT {val!r} must be hex (or repo@hex)", node)
    elif form == "hand_in":
        val = str(source.get("hand_in") or "")
        if not _HEX_RE.fullmatch(val):
            add_finding(doc, "error", "invalid-source", f"HAND_IN {val!r} must be hex", node)


def _check_e0pin(doc, node):
    digest = str(node.attrs.get("sha256") or "")
    if not _SHA256_RE.fullmatch(digest):
        add_finding(
            doc, "error", "invalid-hash",
            f"E0 PIN {node.attrs.get('token')} SHA256 {digest!r} must be 64 hex characters",
            node,
        )


def _check_layer(doc, node):
    ek_name = node.attrs.get("ek")
    ek_hash = node.attrs.get("ek_hash")
    if not ek_name or ek_hash is None:
        return
    if not _is_placeholder(ek_hash) and not _HEX_RE.fullmatch(str(ek_hash)):
        add_finding(
            doc, "error", "invalid-hash",
            f"LAYER {node.attrs.get('layer')} EK {ek_name} @{ek_hash!r} must be hex or a <placeholder>",
            node,
        )
    ek_blocks = getattr(doc.meta, "ek_blocks", None) or {}
    ek_rec = ek_blocks.get(ek_name)
    if ek_rec is not None and ek_rec.get("hash") != ek_hash:
        add_finding(
            doc, "error", "ek-hash-mismatch",
            f"LAYER {node.attrs.get('layer')} pins EK {ek_name} @{ek_hash} "
            f"but EK {ek_name} declares HASH {ek_rec.get('hash')}",
            node,
        )


def _check_ek(doc, node):
    digest = str(node.attrs.get("hash") or "")
    if _is_placeholder(digest):
        add_finding(
            doc, "open", "ek-hash-open",
            f"EK {node.attrs.get('layer')} HASH {digest}: "
            "no hash until PDL open item 13e (hash granularity) is decided",
            node,
        )
    elif not _HEX_RE.fullmatch(digest):
        add_finding(
            doc, "error", "invalid-hash",
            f"EK {node.attrs.get('layer')} HASH {digest!r} must be hex or a <placeholder>",
            node,
        )
    elif node.attrs.get("hash_open"):
        add_finding(
            doc, "open", "ek-hash-open",
            f"EK {node.attrs.get('layer')} HASH {digest}: "
            "no hash until PDL open item 13e (hash granularity) is decided",
            node,
        )
    ek_layer = node.attrs.get("layer")
    for child in node.children:
        if child.kind != "term":
            continue
        tid = child.attrs.get("id") or ""
        parts = tid.split(":")
        term_layer = parts[1] if len(parts) >= 3 else None
        if term_layer != ek_layer:
            add_finding(
                doc, "error", "ek-term-layer-mismatch",
                f"TERM {tid} belongs to layer {term_layer!r}, not enclosing EK {ek_layer!r}",
                child,
            )
        if child.attrs.get("overrides"):
            _check_synset(doc, child, child.attrs.get("overrides"), "TERM OVERRIDES")
        if child.attrs.get("definition"):
            _check_source(doc, child, child.attrs.get("definition"))


class _Empty:
    span_text = {}
