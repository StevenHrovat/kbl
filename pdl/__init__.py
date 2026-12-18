"""PDL v1: a clean-room parser, IR, selective serializer, and HTML5+RDFa adapter.

Public entry points are thin wrappers around the staged pipeline
(tokenize, parse, transform, postprocess). Created with AI assistance.
"""

from pdl.ir import CollapseError, Finding, Node, ParseError, SelserError
from pdl.parser import parse, read_source
from pdl.selser import add_witness, serialize, set_phase, set_text
from pdl.pipeline import Context, load, postprocess, run, transform, validate
from pdl.html_adapter import from_html, to_html

__all__ = [
    "CollapseError",
    "Context",
    "Finding",
    "Node",
    "ParseError",
    "SelserError",
    "add_witness",
    "from_html",
    "load",
    "parse",
    "postprocess",
    "read_source",
    "run",
    "serialize",
    "set_phase",
    "set_text",
    "to_html",
    "transform",
    "validate",
]
