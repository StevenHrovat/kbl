"""Structured problems in the shape of RFC 9457 (`application/problem+json`).

`schema_version` is an extension member so every JSON body this library
emits names `pdl/v1`. Created with AI assistance.
"""

from __future__ import annotations

import json

from pdl.ir import SCHEMA_VERSION

PROBLEM_BASE = "https://kbl.local/problems/"


class Problem(Exception):
    """A refusal a caller can turn into problem+json without parsing prose."""

    def __init__(
        self, *, type, title, status, detail, instance=None, span=None,
        errors=None, **extensions,
    ):
        super().__init__(detail)
        self.type = type
        self.title = title
        self.status = int(status)
        self.detail = detail
        self.instance = instance
        self.span = span
        self.errors = errors
        self.extensions = extensions

    def to_dict(self):
        body = {
            "schema_version": SCHEMA_VERSION,
            "type": self.type,
            "title": self.title,
            "status": self.status,
            "detail": self.detail,
        }
        if self.instance is not None:
            body["instance"] = self.instance
        if self.span is not None:
            body["span"] = list(self.span)
        if self.errors:
            body["errors"] = self.errors
        for key, value in self.extensions.items():
            if value is not None and key not in body:
                body[key] = value
        return body

    def to_json(self):
        return json.dumps(self.to_dict(), indent=2, ensure_ascii=False) + "\n"


def problem_type(slug):
    return PROBLEM_BASE + slug


def problem_from_parse(exc):
    """ParseError -> 400 problem. `instance` is file:line:col; `span` is the offset."""
    source = getattr(exc, "source", None)
    index = exc.index
    line = col = None
    # ParseError stores the location in the message prefix; the index is authoritative.
    if index is not None and source is None:
        pass
    instance = exc.filename or "<string>"
    if index is not None:
        # Recompute line/col when the caller still has them on the exception text.
        text = str(exc)
        instance = text.split(":", 1)[0] if text[:1] != "<" else instance
        # str(ParseError) is "file:line:col: message". Keep that locator.
        head = str(exc)
        detail = exc.message
        marker = ": " + detail
        if head.endswith(marker):
            instance = head[: -len(marker)]
        span = (index, index)
    else:
        detail = exc.message
        span = None
    return Problem(
        type=problem_type("parse"),
        title="PDL parse error",
        status=400,
        detail=detail,
        instance=instance,
        span=span,
    )


def problem_from_collapse(exc):
    return Problem(
        type=problem_type("collapse-refused"),
        title="PIQ collapse refused",
        status=422,
        detail=str(exc),
    )


def finding_error(finding):
    instance = finding.node_id
    if finding.span:
        instance = (instance + " " if instance else "") + f"@{finding.span[0]}..{finding.span[1]}"
    body = {
        "type": problem_type("validation"),
        "title": finding.code,
        "status": 422,
        "detail": finding.message,
    }
    if instance:
        body["instance"] = instance
    if finding.span:
        body["span"] = list(finding.span)
    return body


def validation_problem(doc, filename=None):
    errs = [f for f in doc.findings if f.severity == "error"]
    if not errs:
        return None
    return Problem(
        type=problem_type("validation"),
        title="PDL validation failed",
        status=422,
        detail=f"{len(errs)} error(s)",
        instance=filename or getattr(doc, "filename", None),
        errors=[finding_error(f) for f in errs],
    )


def problem_from(exc):
    if isinstance(exc, Problem):
        return exc
    name = type(exc).__name__
    if name == "ParseError":
        return problem_from_parse(exc)
    if name == "CollapseError":
        return problem_from_collapse(exc)
    return Problem(
        type=problem_type("internal"),
        title="PDL error",
        status=500,
        detail=str(exc),
    )
