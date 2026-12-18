"""Content ETags and If-Match / If-None-Match checks.

The tag is the SHA-256 of the serialized document (or of one record's
own bytes when that record is still clean). A failed If-Match is a
conflict: the write is not applied. Created with AI assistance.
"""

from __future__ import annotations

import hashlib

from pdl.problem import Problem, problem_type


def document_etag(doc):
    from pdl.selser import _emit
    body = _emit(doc, doc.source or "")
    return quote_etag(hashlib.sha256(body.encode("utf-8")).hexdigest())


def record_etag(doc, node):
    from pdl.selser import canonical
    if node.span is not None and not node.dirty:
        raw = (doc.source or "")[node.span[0]:node.span[1]]
    else:
        raw = canonical(node)
    return quote_etag(hashlib.sha256(raw.encode("utf-8")).hexdigest())


def quote_etag(digest):
    return '"' + digest + '"'


def check_preconditions(doc, *, if_match=None, if_none_match=None, record=None):
    """Raise before any mutation when the caller's token does not match."""
    current = record_etag(doc, record) if record is not None else document_etag(doc)
    if if_match is not None and not etag_in(current, if_match, wildcard_matches=True):
        raise Problem(
            type=problem_type("conflict"),
            title="Conflict",
            status=409,
            detail="If-Match did not match the current ETag; the write was not applied",
            instance=getattr(doc, "filename", None),
            etag=current,
        )
    if if_none_match is not None and etag_in(current, if_none_match, wildcard_matches=True):
        raise Problem(
            type=problem_type("precondition-failed"),
            title="Precondition Failed",
            status=412,
            detail="If-None-Match matched the current ETag; the write was not applied",
            instance=getattr(doc, "filename", None),
            etag=current,
        )
    return current


def etag_in(current, offered, wildcard_matches):
    items = _split(offered)
    if items == ["*"]:
        return wildcard_matches
    return _bare(current) in {_bare(item) for item in items}


def _split(offered):
    if offered is None:
        return []
    if isinstance(offered, (list, tuple)):
        return [str(item).strip() for item in offered if str(item).strip()]
    return [part.strip() for part in str(offered).split(",") if part.strip()]


def _bare(token):
    text = token.strip()
    if text.upper().startswith("W/"):
        text = text[2:].strip()
    if len(text) >= 2 and text[0] == '"' and text[-1] == '"':
        text = text[1:-1]
    return text
