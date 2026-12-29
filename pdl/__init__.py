"""PDL v1: a clean-room parser, IR, selective serializer, and HTML5+RDFa adapter.

Public entry points are thin wrappers around the staged pipeline
(tokenize, parse, transform, postprocess). Created with AI assistance.
"""

from pdl.ir import SCHEMA_VERSION, CollapseError, Finding, Node, ParseError, SelserError, envelope
from pdl.parser import parse, read_source
from pdl.selser import add_witness, serialize, set_phase, set_text
from pdl.pipeline import Context, load, postprocess, run, transform, validate
from pdl.html_adapter import from_html, to_html
from pdl.commands import Document, add_record, retract, supersede
from pdl.concurrency import document_etag, record_etag
from pdl.problem import Problem
from pdl.plain import (
    PlainNote,
    PlainResult,
    PlainTranslationError,
    parse_plain,
    translate_plain,
    validate_plain,
)

__all__ = [
    "SCHEMA_VERSION",
    "CollapseError",
    "Context",
    "Document",
    "Finding",
    "Node",
    "ParseError",
    "PlainNote",
    "PlainResult",
    "PlainTranslationError",
    "Problem",
    "SelserError",
    "add_record",
    "add_witness",
    "document_etag",
    "envelope",
    "from_html",
    "load",
    "parse",
    "parse_plain",
    "postprocess",
    "read_source",
    "record_etag",
    "retract",
    "run",
    "serialize",
    "set_phase",
    "set_text",
    "supersede",
    "to_html",
    "transform",
    "translate_plain",
    "validate",
    "validate_plain",
]
