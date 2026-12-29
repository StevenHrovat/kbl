"""PDL v1 tokenizer.

Comments (`--` to end of line) and whitespace are not tokens. They stay
in the source and are copied back by the selective serializer as the
gaps between token spans. Created with AI assistance.
"""

from __future__ import annotations

import re

from pdl.ir import ParseError

# Words that introduce grammar; identifiers may still use the same spelling.
KEYWORDS = frozenset({
    "ENTITY", "SENSE", "AS", "VERB", "ARGS", "INVERSE", "E0", "PIN", "SHA256",
    "EK", "OVER", "HASH", "TERM", "OVERRIDES", "XID", "DEF", "NOT_WRITTEN",
    "LINK", "CONTEXT", "SCOPE", "WITNESS", "ECHO", "GIVEN", "BEARS_ON",
    "SESSION", "PIQ", "FIXED", "SEEMS", "CHECK", "SOURCE", "COLLAPSED", "TO",
    "FROM", "READING", "BY", "AT", "TEXT_NOT_IN_REPO", "SAY", "ON", "COUNT",
    "ANSWER", "OF", "EMBEDDING", "RESOLVED", "DEF_OPEN", "UNRESOLVED",
    "SEARCHED", "IN", "QUERY", "HITS", "LAYER", "USES", "GG", "TRUST", "TTL",
    "CARRIES", "PMID", "PMC", "COMMIT", "HAND_IN", "EXTRA_R",
    "SUPERSEDE", "WITH", "RETRACT", "REASON",
    "independent_of", "reflection_of", "unchecked",
})

_NUMBER = re.compile(r"[0-9]+(?:\.[0-9]+)?", re.ASCII)
_SYMBOLS = set("(){}[],:;=+?-@")


class Token:
    __slots__ = ("kind", "text", "start", "end", "value")

    def __init__(self, kind, text, start, end, value):
        self.kind = kind
        self.text = text
        self.start = start
        self.end = end
        self.value = value

    def __repr__(self):
        return f"Token({self.kind}, {self.text!r}, {self.start})"


def decode_string(raw):
    """Decode a quoted PDL string, including its surrounding quotes."""
    body = raw[1:-1]
    out = []
    i = 0
    while i < len(body):
        if body[i] == "\\" and i + 1 < len(body):
            nxt = body[i + 1]
            out.append({"n": "\n", "t": "\t", "r": "\r", "\\": "\\", '"': '"'}.get(nxt, nxt))
            i += 2
            continue
        out.append(body[i])
        i += 1
    return "".join(out)


def tokenize(source, filename=None):
    if source.startswith("\ufeff"):
        # A BOM would change every later offset. Refuse it rather than hide it.
        raise ParseError("PDL source must not start with a BOM", source, 0, filename)
    tokens = []
    i = 0
    n = len(source)
    while i < n:
        ch = source[i]
        if ch.isspace():
            i += 1
            continue
        if ch == "-" and i + 1 < n and source[i + 1] == "-":
            j = source.find("\n", i)
            i = n if j < 0 else j
            continue
        if ch == '"':
            j = i + 1
            while j < n:
                if source[j] == "\x00":
                    raise ParseError("NUL byte is not allowed in a string", source, j, filename)
                if source[j] == "\\":
                    if j + 1 < n and source[j + 1] == "\x00":
                        raise ParseError("NUL byte is not allowed in a string", source, j + 1, filename)
                    j += 2
                    continue
                if source[j] == '"':
                    j += 1
                    break
                j += 1
            else:
                raise ParseError("unterminated string", source, i, filename)
            raw = source[i:j]
            tokens.append(Token("string", raw, i, j, decode_string(raw)))
            i = j
            continue
        if ch == "<":
            j = source.find(">", i + 1)
            if j < 0 or any(c.isspace() for c in source[i + 1:j]):
                raise ParseError("unterminated placeholder (expected <token>)", source, i, filename)
            j += 1
            text = source[i:j]
            tokens.append(Token("placeholder", text, i, j, text))
            i = j
            continue
        if ch == "." and i + 1 < n and source[i + 1] == ".":
            tokens.append(Token("symbol", "..", i, i + 2, ".."))
            i += 2
            continue
        if ch in _SYMBOLS:
            tokens.append(Token("symbol", ch, i, i + 1, ch))
            i += 1
            continue
        j = i
        while j < n:
            c = source[j]
            if c.isalnum() or c in "_/@-":
                j += 1
                continue
            if c == "." and not (j + 1 < n and source[j + 1] == "."):
                j += 1
                continue
            break
        if j == i:
            raise ParseError(f"unexpected character {ch!r}", source, i, filename)
        text = source[i:j]
        if _NUMBER.fullmatch(text):
            kind = "number"
        elif text in KEYWORDS:
            kind = "keyword"
        else:
            kind = "word"
        tokens.append(Token(kind, text, i, j, text))
        i = j
    tokens.append(Token("eof", "", n, n, ""))
    return tokens
