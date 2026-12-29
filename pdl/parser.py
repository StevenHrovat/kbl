"""Recursive-descent parser for PDL v1.

The grammar is PDL v0.4.1 section 4.3, plus the forms the repo's own
`.pdl` files already use (placeholder hashes, `COMMIT repo@rev path`,
an optional semicolon after an EK block, `AT` values that are strings).
A flat `GG` envelope is accepted as a v1 extension; v0.4.1 keeps that
envelope out of `statement` (section 13). Created with AI assistance.
"""

from __future__ import annotations

import re

from pdl.ir import Node, ParseError, stamp_document
from pdl.tokenize import tokenize

_NAME_KINDS = ("word", "keyword", "number", "placeholder")
_ASCII_INT = re.compile(r"^[0-9]+$")
_MAX_NUM_LEN = 4000
_PATH_STOP = frozenset({
    "FROM", "COLLAPSED", "CHECK", "BY", "AT", "EMBEDDING", "SESSION",
    "BEARS_ON", "GIVEN", "WITNESS", "ECHO", "SCOPE", "CONTEXT", "SOURCE",
    "FIXED", "SEEMS", "USES", "TERM",
})
_GG_RING = frozenset({"say", "count", "answer", "gg", "transition"})


def read_source(path):
    """Read PDL text without translating newlines."""
    with open(path, "rb") as fh:
        data = fh.read()
    try:
        return data.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise ParseError(f"not utf-8: {exc}", filename=str(path)) from exc


def parse(source, filename=None, tokens=None):
    if isinstance(source, (bytes, bytearray)):
        source = bytes(source).decode("utf-8")
    if tokens is None:
        tokens = tokenize(source, filename=filename)
    return Parser(source, tokens, filename).parse_document()


class Parser:
    def __init__(self, source, tokens, filename=None):
        self.source = source
        self.tokens = tokens
        self.filename = filename
        self.i = 0

    def peek(self):
        return self.tokens[self.i]

    def at(self, *texts):
        return self.peek().text in texts

    def accept(self, *texts):
        if self.at(*texts):
            token = self.peek()
            self.i += 1
            return token
        return None

    def advance(self):
        token = self.peek()
        if token.kind == "eof":
            raise ParseError("unexpected end of file", self.source, token.start, self.filename)
        self.i += 1
        return token

    def expect(self, *texts):
        token = self.accept(*texts)
        if token is None:
            got = self.peek()
            wanted = " or ".join(texts)
            raise ParseError(
                f"expected {wanted}, got {got.text!r}",
                self.source, got.start, self.filename)
        return token

    def expect_name(self):
        token = self.peek()
        if token.kind not in _NAME_KINDS:
            raise ParseError(
                f"expected a name, got {token.text!r}",
                self.source, token.start, self.filename)
        return self.advance()

    def error(self, message, token=None):
        token = token or self.peek()
        raise ParseError(message, self.source, token.start, self.filename)

    def _to_number(self, token):
        text = token.text
        if len(text) > _MAX_NUM_LEN:
            self.error("numeric literal is too large", token)
        try:
            return float(text) if "." in text else int(text)
        except (ValueError, OverflowError):
            self.error(f"invalid number {text!r}", token)

    def _to_ascii_int(self, token, what):
        text = token.text
        if not _ASCII_INT.fullmatch(text):
            self.error(f"{what} must be an ASCII integer", token)
        if len(text) > _MAX_NUM_LEN:
            self.error(f"{what} is too large", token)
        return int(text)

    def parse_document(self):
        doc = Node("document", span=(0, len(self.source)))
        doc.source = self.source
        doc.filename = self.filename
        doc.findings = []
        while self.peek().kind != "eof":
            doc.adopt(self.parse_statement())
        return stamp_document(doc)

    def parse_statement(self):
        token = self.peek()
        dispatch = {
            "ENTITY": self.parse_entity,
            "VERB": self.parse_verb,
            "E0": self.parse_e0pin,
            "EK": self.parse_ek,
            "LINK": self.parse_link,
            "PIQ": self.parse_piq,
            "READING": self.parse_reading,
            "SEARCHED": self.parse_searched,
            "LAYER": self.parse_layer,
            "SAY": self.parse_say,
            "COUNT": self.parse_count,
            "ANSWER": self.parse_answer,
            "GG": self.parse_gg,
            "SUPERSEDE": self.parse_supersede,
            "RETRACT": self.parse_retract,
        }
        if token.text in dispatch:
            return dispatch[token.text]()
        if token.text in ("+", "-", "?"):
            return self.parse_compact()
        nxt = self.tokens[self.i + 1] if self.i + 1 < len(self.tokens) else None
        if token.kind in ("word", "number") and nxt is not None and nxt.text == "?":
            return self.parse_infix_compact()
        self.error(f"expected a statement, got {token.text!r}")

    def finish(self, node, kind_ring="IM"):
        node.meta.ring = "GG" if node.kind in _GG_RING else kind_ring
        if node.kind in _GG_RING:
            node.meta.can_change_sign = False
            node.meta.can_collapse = False
            node.meta.can_witness = False
        return node

    def parse_semi(self):
        token = self.expect(";")
        return Node("semi", span=(token.start, token.end))

    def take_string(self):
        token = self.peek()
        if token.kind != "string":
            self.error("expected a string", token)
        self.advance()
        node = Node("string", span=(token.start, token.end))
        node.attrs = {"value": token.value}
        return node

    def parse_phase(self):
        if self.at("?"):
            token = self.expect("?")
            node = Node("phase", span=(token.start, token.end))
            node.attrs = {"sign": "?", "magnitude": None}
            return node
        if self.at("+", "-"):
            sig = self.advance()
            num = self.peek()
            if num.kind != "number":
                self.error("expected a magnitude in [0, 1]", num)
            self.advance()
            mag = self._to_number(num)
            node = Node("phase", span=(sig.start, num.end))
            node.attrs = {"sign": sig.text, "magnitude": mag, "magnitude_text": num.text}
            return node
        self.error("expected a signed phase (+m, -m, or ?)")

    def parse_id(self):
        first = self.expect_name()
        if not self.at(":"):
            node = Node("id", span=(first.start, first.end))
            node.attrs = {"text": first.text, "form": "bare", "name": first.text}
            return node
        self.expect(":")
        if first.text == "ek":
            layer = self.expect_name()
            self.expect(":")
            name = self.expect_name()
            text = f"ek:{layer.text}:{name.text}"
            node = Node("id", span=(first.start, name.end))
            node.attrs = {
                "text": text, "form": "ek", "layer": layer.text, "name": name.text,
            }
            return node
        name = self.expect_name()
        text = f"{first.text}:{name.text}"
        form = {"e0": "e0", "v": "v", "PIQ": "piq"}.get(first.text, "ref")
        node = Node("id", span=(first.start, name.end))
        node.attrs = {"text": text, "form": form, "layer": first.text, "name": name.text}
        return node

    def parse_tag(self):
        left = self.expect("[")
        name = self.expect_name()
        right = self.expect("]")
        if name.text not in ("A", "P", "R", "AI"):
            self.error(f"unknown tag [{name.text}]", name)
        node = Node("tag", span=(left.start, right.end))
        node.attrs = {"tag": name.text}
        return node

    def parse_span_range(self):
        self.expect("@")
        start = self.expect_name()
        self.expect("..")
        end = self.expect_name()
        lo = self._to_ascii_int(start, "span bounds")
        hi = self._to_ascii_int(end, "span bounds")
        if lo > hi:
            self.error("span start must not exceed span end", start)
        return (lo, hi), end.end

    def parse_source(self, allow_string=False):
        if self.at("NOT_WRITTEN"):
            token = self.expect("NOT_WRITTEN")
            return {"form": "not_written"}, token.end
        if self.at("PMID"):
            self.expect("PMID")
            num = self.expect_name()
            return {"form": "pmid", "pmid": num.text}, num.end
        if self.at("PMC"):
            self.expect("PMC")
            num = self.expect_name()
            return {"form": "pmc", "pmc": num.text}, num.end
        if self.at("COMMIT"):
            self.expect("COMMIT")
            rev = self.expect_name()
            end = rev.end
            path = None
            nxt = self.peek()
            if nxt.kind in ("word", "number") and nxt.text not in _PATH_STOP:
                path_tok = self.advance()
                path = path_tok.text
                end = path_tok.end
            return {"form": "commit", "commit": rev.text, "path": path}, end
        if self.at("HAND_IN"):
            self.expect("HAND_IN")
            num = self.expect_name()
            return {"form": "hand_in", "hand_in": num.text}, num.end
        if allow_string and self.peek().kind == "string":
            token = self.advance()
            return {"form": "string", "text": token.value}, token.end
        self.error("expected a source (PMID, PMC, COMMIT, HAND_IN, or NOT_WRITTEN)")

    def parse_kv(self):
        key = self.expect_name()
        self.expect(":")
        token = self.peek()
        if token.kind == "string":
            self.advance()
            value = token.value
        elif token.kind == "number":
            self.advance()
            value = self._to_number(token)
        elif token.kind in ("word", "keyword", "placeholder"):
            self.advance()
            value = token.text
        else:
            self.error("expected a value")
        return key.text, value

    def parse_kv_list(self, end_token):
        pairs = []
        if self.at(end_token):
            return pairs
        pairs.append(self.parse_kv())
        while self.accept(","):
            pairs.append(self.parse_kv())
        return pairs

    def parse_entity(self):
        kw = self.expect("ENTITY")
        ident = self.parse_id()
        self.expect("=")
        self.expect("SENSE")
        syn = self.expect_name()
        label = None
        label_node = None
        if self.accept("AS"):
            label_node = self.take_string()
            label = label_node.attrs["value"]
        semi = self.parse_semi()
        node = Node("entity", span=(kw.start, semi.span[1]))
        node.adopt(ident)
        if label_node is not None:
            node.adopt(label_node)
        node.adopt(semi)
        node.attrs = {
            "id": ident.attrs["text"],
            "synset": syn.text,
            "label": label,
        }
        return self.finish(node)

    def parse_verb(self):
        kw = self.expect("VERB")
        ident = self.parse_id()
        self.expect("=")
        self.expect("SENSE")
        syn = self.expect_name()
        self.expect("ARGS")
        self.expect("(")
        left = self.expect_name()
        self.expect(",")
        right = self.expect_name()
        self.expect(")")
        inverse = None
        if self.accept("INVERSE"):
            inv = self.parse_id()
            inverse = inv.attrs["text"]
            node_inv = inv
        else:
            node_inv = None
        semi = self.parse_semi()
        node = Node("verb", span=(kw.start, semi.span[1]))
        node.adopt(ident)
        if node_inv is not None:
            node.adopt(node_inv)
        node.adopt(semi)
        node.attrs = {
            "id": ident.attrs["text"],
            "synset": syn.text,
            "args": [left.text, right.text],
            "inverse": inverse,
        }
        return self.finish(node)

    def parse_e0pin(self):
        kw = self.expect("E0")
        self.expect("PIN")
        token = self.expect_name()
        self.expect("SHA256")
        digest = self.expect_name()
        semi = self.parse_semi()
        node = Node("e0pin", span=(kw.start, semi.span[1]))
        node.adopt(semi)
        node.attrs = {"id": token.text, "token": token.text, "sha256": digest.text}
        return self.finish(node)

    def parse_term(self):
        kw = self.expect("TERM")
        ident = self.parse_id()
        if ident.attrs.get("form") != "ek":
            self.error("TERM id must be ek:<layer>:<name>", kw)
        self.expect("=")
        label = self.take_string()
        overrides = None
        if self.accept("OVERRIDES"):
            overrides = self.expect_name().text
        xid = None
        if self.accept("XID"):
            xid = self.expect_name().text
        self.expect("DEF")
        definition, _end = self.parse_source(allow_string=True)
        semi = self.parse_semi()
        node = Node("term", span=(kw.start, semi.span[1]))
        node.adopt(ident)
        node.adopt(label)
        node.adopt(semi)
        node.attrs = {
            "id": ident.attrs["text"],
            "label": label.attrs["value"],
            "overrides": overrides,
            "xid": xid,
            "definition": definition,
            "def_open": definition.get("form") == "not_written",
            "text_node": label,
        }
        node.meta.def_open = node.attrs["def_open"]
        return self.finish(node)

    def parse_ek(self):
        kw = self.expect("EK")
        layer = self.expect_name()
        self.expect("OVER")
        self.expect("E0")
        self.expect("@")
        e0 = self.expect_name()
        self.expect("HASH")
        digest = self.expect_name()
        self.expect("{")
        node = Node("ek")
        terms = []
        while not self.at("}") and self.peek().kind != "eof":
            if not self.at("TERM"):
                self.error("expected TERM or '}'")
            term = self.parse_term()
            node.adopt(term)
            terms.append(term)
        if not terms:
            self.error("an EK block needs at least one TERM")
        brace_tok = self.expect("}")
        brace = Node("brace", span=(brace_tok.start, brace_tok.end))
        brace.attrs = {"text": "}"}
        node.adopt(brace)
        end = brace_tok.end
        if self.at(";"):
            semi = self.parse_semi()
            node.adopt(semi)
            end = semi.span[1]
        node.span = (kw.start, end)
        node.attrs = {
            "id": layer.text,
            "layer": layer.text,
            "e0": e0.text,
            "hash": digest.text,
            "hash_open": not _is_sha256(digest.text),
            "terms": [_plain(t.attrs) for t in terms],
        }
        return self.finish(node)

    def parse_layer(self):
        kw = self.expect("LAYER")
        name = self.expect_name()
        self.expect("OVER")
        self.expect("E0")
        self.expect("@")
        e0 = self.expect_name()
        ek_name = None
        ek_hash = None
        if self.accept("EK"):
            ek_name = self.expect_name().text
            self.expect("@")
            ek_hash = self.expect_name().text
        uses = []
        if self.accept("USES"):
            uses.append(self.expect_name().text)
            while self.accept(","):
                uses.append(self.expect_name().text)
        semi = self.parse_semi()
        node = Node("layer", span=(kw.start, semi.span[1]))
        node.adopt(semi)
        node.attrs = {
            "id": name.text,
            "layer": name.text,
            "e0": e0.text,
            "ek": ek_name,
            "ek_hash": ek_hash,
            "uses": uses,
        }
        return self.finish(node)

    def parse_reading(self):
        kw = self.expect("READING")
        ident = self.parse_id()
        self.expect("BY")
        tag = self.parse_tag()
        who = self.expect_name()
        at_value = None
        at_node = None
        at_quoted = False
        if self.accept("AT"):
            if self.peek().kind == "string":
                at_node = self.take_string()
                at_value = at_node.attrs["value"]
                at_quoted = True
            else:
                at_tok = self.expect_name()
                at_value = at_tok.text
        text = None
        text_node = None
        placeholder = False
        if self.accept("TEXT_NOT_IN_REPO"):
            placeholder = True
        else:
            text_node = self.take_string()
            text = text_node.attrs["value"]
        semi = self.parse_semi()
        node = Node("reading", span=(kw.start, semi.span[1]))
        node.adopt(ident)
        node.adopt(tag)
        if at_node is not None:
            node.adopt(at_node)
        if text_node is not None:
            node.adopt(text_node)
        node.adopt(semi)
        node.attrs = {
            "id": ident.attrs["text"],
            "tag": tag.attrs["tag"],
            "who": who.text,
            "at": at_value,
            "at_quoted": at_quoted,
            "text": text,
            "text_not_in_repo": placeholder,
            "text_node": text_node,
            "at_node": at_node,
        }
        node.meta.tag = tag.attrs["tag"]
        node.meta.provenance = {"who": who.text, "at": at_value, "tag": tag.attrs["tag"]}
        node.meta.can_witness = False if placeholder else None
        return self.finish(node)

    def parse_piq(self):
        kw = self.expect("PIQ")
        ident = self.parse_id()
        if ident.attrs.get("form") != "piq":
            self.error("PIQ id must be PIQ:<name>", kw)
        self.expect(":")
        prop = self.take_string()
        fixed = check = source = collapsed = from_reading = None
        seems = None
        clauses = []
        seen = set()
        last_rank = -1
        while not self.at(";") and self.peek().kind != "eof":
            if self.at("FIXED") and "fixed" not in seen:
                last_rank = self._clause_order("PIQ", "FIXED", 0, last_rank)
                kwf = self.expect("FIXED")
                text = self.take_string()
                fixed = text.attrs["value"]
                clause = Node("fixed", span=(kwf.start, text.span[1]))
                clause.adopt(text)
                clause.attrs = {"text": fixed}
                clauses.append(clause)
                seen.add("fixed")
            elif self.at("SEEMS") and "seems" not in seen:
                last_rank = self._clause_order("PIQ", "SEEMS", 1, last_rank)
                kws = self.expect("SEEMS")
                word = self.expect_name()
                if word.text not in ("viable", "unclear"):
                    self.error("SEEMS must be viable or unclear", word)
                seems = word.text
                clause = Node("seems", span=(kws.start, word.end))
                clause.attrs = {"text": seems}
                clauses.append(clause)
                seen.add("seems")
            elif self.at("CHECK") and "check" not in seen:
                last_rank = self._clause_order("PIQ", "CHECK", 2, last_rank)
                kwc = self.expect("CHECK")
                text = self.take_string()
                check = text.attrs["value"]
                clause = Node("check", span=(kwc.start, text.span[1]))
                clause.adopt(text)
                clause.attrs = {"text": check}
                clauses.append(clause)
                seen.add("check")
            elif self.at("SOURCE") and "source" not in seen:
                last_rank = self._clause_order("PIQ", "SOURCE", 3, last_rank)
                kws = self.expect("SOURCE")
                source, end = self.parse_source(allow_string=True)
                clause = Node("source", span=(kws.start, end))
                clause.attrs = {"source": source}
                clauses.append(clause)
                seen.add("source")
            elif self.at("COLLAPSED") and "collapsed" not in seen:
                last_rank = self._clause_order("PIQ", "COLLAPSED", 4, last_rank)
                kwc = self.expect("COLLAPSED")
                self.expect("TO")
                target = self.parse_id()
                collapsed = target.attrs["text"]
                clause = Node("collapsed_to", span=(kwc.start, target.span[1]))
                clause.adopt(target)
                clause.attrs = {"id": collapsed}
                clauses.append(clause)
                seen.add("collapsed")
            elif self.at("FROM") and "from" not in seen:
                last_rank = self._clause_order("PIQ", "FROM", 5, last_rank)
                kwf = self.expect("FROM")
                self.expect("READING")
                reading = self.parse_id()
                from_reading = reading.attrs["text"]
                clause = Node("from_reading", span=(kwf.start, reading.span[1]))
                clause.adopt(reading)
                clause.attrs = {"id": from_reading}
                clauses.append(clause)
                seen.add("from")
            else:
                self.error("expected a PIQ clause or ';'")
        for required in ("fixed", "seems", "check"):
            if required not in seen:
                self.error(f"PIQ is missing {required.upper() if required != 'seems' else 'SEEMS'}")
        semi = self.parse_semi()
        node = Node("piq", span=(kw.start, semi.span[1]))
        node.adopt(ident)
        node.adopt(prop)
        for clause in clauses:
            node.adopt(clause)
        node.adopt(semi)
        node.attrs = {
            "id": ident.attrs["text"],
            "proposition": prop.attrs["value"],
            "fixed": fixed,
            "seems": seems,
            "check": check,
            "source": source,
            "collapsed_to": collapsed,
            "from_reading": from_reading,
            "text_node": prop,
        }
        node.meta.piq_state = "open" if not collapsed else "collapsed"
        return self.finish(node)

    def _clause_order(self, kind, keyword, rank, last_rank):
        """Section 4.3 (amended 2026-12-29): LINK and PIQ clauses appear in EBNF order."""
        if rank < last_rank:
            orders = {
                "LINK": "CONTEXT, SCOPE, WITNESS, ECHO, GIVEN, BEARS_ON, SESSION",
                "PIQ": "FIXED, SEEMS, CHECK, SOURCE, COLLAPSED TO, FROM READING",
            }
            self.error(
                f"{kind} clause {keyword} is out of section 4.3 order ({orders[kind]})"
            )
        return max(rank, last_rank)

    def parse_witness(self):
        kw = self.expect("WITNESS")
        tag = self.parse_tag()
        kind = self.expect_name()
        source = None
        span_range = None
        if self.at("PMID", "PMC", "COMMIT", "HAND_IN"):
            source, _end = self.parse_source()
        elif self.peek().kind == "string":
            nxt = self.tokens[self.i + 1] if self.i + 1 < len(self.tokens) else None
            if nxt is not None and (nxt.text == "@" or nxt.kind == "string"):
                source, _end = self.parse_source(allow_string=True)
        if self.at("@"):
            span_range, _end = self.parse_span_range()
        text = self.take_string()
        node = Node("witness", span=(kw.start, text.span[1]))
        node.adopt(tag)
        node.adopt(text)
        node.attrs = {
            "tag": tag.attrs["tag"],
            "kind": kind.text,
            "text": text.attrs["value"],
            "source": source,
            "span_range": span_range,
            "text_node": text,
        }
        node.meta.tag = tag.attrs["tag"]
        node.meta.provenance = {
            "kind": kind.text, "source": source, "span": span_range, "tag": tag.attrs["tag"],
        }
        node.meta.can_witness = True
        return node

    def parse_echo(self):
        kw = self.expect("ECHO")
        note = None
        if self.accept("independent_of"):
            refs = [self.parse_id()]
            while self.accept(","):
                refs.append(self.parse_id())
            if self.peek().kind == "string":
                note_node = self.take_string()
                note = note_node.attrs["value"]
                end = note_node.span[1]
            else:
                end = refs[-1].span[1]
            attrs = {"form": "independent_of", "refs": [r.attrs["text"] for r in refs], "note": note}
        elif self.accept("reflection_of"):
            ref = self.parse_id()
            self.expect("EXTRA_R")
            num = self.peek()
            if num.kind != "number":
                self.error("EXTRA_R must be a number", num)
            self.advance()
            extra = self._to_number(num)
            end = num.end
            if self.peek().kind == "string":
                note_node = self.take_string()
                note = note_node.attrs["value"]
                end = note_node.span[1]
            attrs = {
                "form": "reflection_of", "ref": ref.attrs["text"],
                "extra_r": extra, "extra_r_text": num.text, "note": note,
            }
        elif self.accept("unchecked"):
            end = kw.end
            if self.peek().kind == "string":
                note_node = self.take_string()
                note = note_node.attrs["value"]
                end = note_node.span[1]
            attrs = {"form": "unchecked", "note": note}
        else:
            self.error("expected independent_of, reflection_of, or unchecked")
        node = Node("echo", span=(kw.start, end))
        node.attrs = attrs
        return node

    def parse_link(self):
        kw = self.expect("LINK")
        ident = self.parse_id()
        self.expect(":")
        phase = self.parse_phase()
        self.expect("(")
        subject = self.parse_id()
        self.expect(",")
        verb = self.parse_id()
        self.expect(",")
        obj = self.parse_id()
        self.expect(")")
        witnesses = []
        bears = []
        given = None
        scope = None
        context = None
        session = None
        echo = None
        extras = []
        seen = set()
        last_rank = -1
        while not self.at(";") and self.peek().kind != "eof":
            if self.at("WITNESS"):
                last_rank = self._clause_order("LINK", "WITNESS", 2, last_rank)
                wit = self.parse_witness()
                witnesses.append(wit)
                extras.append(wit)
            elif self.at("CONTEXT") and "context" not in seen:
                last_rank = self._clause_order("LINK", "CONTEXT", 0, last_rank)
                kwc = self.expect("CONTEXT")
                self.expect("{")
                pairs = self.parse_kv_list("}")
                if not pairs:
                    self.error("CONTEXT requires at least one key: value pair", kwc)
                brace = self.expect("}")
                context_node = Node("context", span=(kwc.start, brace.end))
                context_node.attrs = {"pairs": pairs, "map": dict(pairs)}
                context = context_node.attrs
                extras.append(context_node)
                seen.add("context")
            elif self.at("SCOPE") and "scope" not in seen:
                last_rank = self._clause_order("LINK", "SCOPE", 1, last_rank)
                kws = self.expect("SCOPE")
                text = self.take_string()
                scope_node = Node("scope", span=(kws.start, text.span[1]))
                scope_node.adopt(text)
                scope_node.attrs = {"text": text.attrs["value"]}
                scope = text.attrs["value"]
                extras.append(scope_node)
                seen.add("scope")
            elif self.at("ECHO") and "echo" not in seen:
                last_rank = self._clause_order("LINK", "ECHO", 3, last_rank)
                echo_node = self.parse_echo()
                echo = echo_node.attrs
                extras.append(echo_node)
                seen.add("echo")
            elif self.at("GIVEN") and "given" not in seen:
                last_rank = self._clause_order("LINK", "GIVEN", 4, last_rank)
                kwg = self.expect("GIVEN")
                ref = self.parse_id()
                given_node = Node("given", span=(kwg.start, ref.span[1]))
                given_node.adopt(ref)
                given_node.attrs = {"id": ref.attrs["text"]}
                given = ref.attrs["text"]
                extras.append(given_node)
                seen.add("given")
            elif self.at("BEARS_ON") and "bears_on" not in seen:
                last_rank = self._clause_order("LINK", "BEARS_ON", 5, last_rank)
                kwb = self.expect("BEARS_ON")
                refs = [self.parse_id()]
                while self.accept(","):
                    refs.append(self.parse_id())
                bears_node = Node("bears_on", span=(kwb.start, refs[-1].span[1]))
                for ref in refs:
                    bears_node.adopt(ref)
                bears_node.attrs = {"refs": [r.attrs["text"] for r in refs]}
                bears = bears_node.attrs["refs"]
                extras.append(bears_node)
                seen.add("bears_on")
            elif self.at("SESSION") and "session" not in seen:
                last_rank = self._clause_order("LINK", "SESSION", 6, last_rank)
                kws = self.expect("SESSION")
                tok = self.expect_name()
                session_node = Node("session", span=(kws.start, tok.end))
                session_node.attrs = {"text": tok.text}
                session = tok.text
                extras.append(session_node)
                seen.add("session")
            else:
                self.error("expected a LINK clause or ';'")
        semi = self.parse_semi()
        node = Node("link", span=(kw.start, semi.span[1]))
        node.adopt(ident)
        node.adopt(phase)
        node.adopt(subject)
        node.adopt(verb)
        node.adopt(obj)
        for extra in extras:
            node.adopt(extra)
        node.adopt(semi)
        node.attrs = {
            "id": ident.attrs["text"],
            "sign": phase.attrs["sign"],
            "magnitude": phase.attrs["magnitude"],
            "magnitude_text": phase.attrs.get("magnitude_text"),
            "subject": subject.attrs["text"],
            "verb": verb.attrs["text"],
            "object": obj.attrs["text"],
            "witnesses": [_plain(w.attrs) for w in witnesses],
            "bears_on": bears,
            "given": given,
            "scope": scope,
            "context": None if context is None else context["map"],
            "session": session,
            "echo": echo,
            "phase_node": phase,
        }
        node.meta.sign = phase.attrs["sign"]
        node.meta.magnitude = phase.attrs["magnitude"]
        return self.finish(node)

    def parse_say(self):
        kw = self.expect("SAY")
        who = self.expect_name()
        ons = []
        if self.accept("ON"):
            ons.append(self.parse_id())
            while self.accept(","):
                ons.append(self.parse_id())
        tag = self.parse_tag()
        text = self.take_string()
        semi = self.parse_semi()
        node = Node("say", span=(kw.start, semi.span[1]))
        for ref in ons:
            node.adopt(ref)
        if tag is not None:
            node.adopt(tag)
        node.adopt(text)
        node.adopt(semi)
        node.attrs = {
            "who": who.text,
            "on": [r.attrs["text"] for r in ons],
            "tag": None if tag is None else tag.attrs["tag"],
            "text": text.attrs["value"],
            "text_node": text,
        }
        node.meta.tag = node.attrs["tag"]
        return self.finish(node)

    def parse_count(self):
        kw = self.expect("COUNT")
        self.expect("ON")
        ref = self.parse_id()
        tag = self.parse_tag()
        pairs = self.parse_kv_list(";")
        if not pairs:
            self.error("COUNT requires at least one key: value pair", kw)
        semi = self.parse_semi()
        node = Node("count", span=(kw.start, semi.span[1]))
        node.adopt(ref)
        if tag is not None:
            node.adopt(tag)
        node.adopt(semi)
        node.attrs = {
            "on": ref.attrs["text"],
            "tag": None if tag is None else tag.attrs["tag"],
            "pairs": pairs,
        }
        node.meta.tag = node.attrs["tag"]
        return self.finish(node)

    def parse_answer(self):
        kw = self.expect("ANSWER")
        ident = self.parse_id()
        self.expect("OF")
        piq = self.parse_id()
        self.expect("FROM")
        self.expect("READING")
        reading = self.parse_id()
        self.expect("LINK")
        link = self.parse_id()
        check = by = at = embedding = None
        while not self.at(";") and self.peek().kind != "eof":
            if self.at("CHECK") and check is None:
                self.expect("CHECK")
                check = self.take_string().attrs["value"]
            elif self.at("BY") and by is None:
                self.expect("BY")
                by = self.expect_name().text
            elif self.at("AT") and at is None:
                self.expect("AT")
                if self.peek().kind == "string":
                    at = self.take_string().attrs["value"]
                else:
                    at = self.expect_name().text
            elif self.at("EMBEDDING") and embedding is None:
                self.expect("EMBEDDING")
                word = self.expect_name()
                if word.text not in ("RESOLVED", "DEF_OPEN", "UNRESOLVED"):
                    self.error("EMBEDDING must be RESOLVED, DEF_OPEN, or UNRESOLVED", word)
                embedding = word.text
            else:
                self.error("expected an ANSWER clause or ';'")
        semi = self.parse_semi()
        node = Node("answer", span=(kw.start, semi.span[1]))
        node.adopt(ident)
        node.adopt(piq)
        node.adopt(reading)
        node.adopt(link)
        node.adopt(semi)
        node.attrs = {
            "id": ident.attrs["text"],
            "of": piq.attrs["text"],
            "from_reading": reading.attrs["text"],
            "link": link.attrs["text"],
            "check": check,
            "by": by,
            "at": at,
            "embedding": embedding,
        }
        node.meta.embedding = embedding
        return self.finish(node)

    def parse_searched(self):
        kw = self.expect("SEARCHED")
        self.expect("(")
        subject = self.parse_id()
        self.expect(",")
        verb = self.parse_id()
        self.expect(",")
        obj = self.parse_id()
        self.expect(")")
        self.expect("IN")
        where = self.expect_name()
        self.expect("QUERY")
        query = self.take_string()
        self.expect("HITS")
        hits = self.expect_name()
        hit_n = self._to_ascii_int(hits, "HITS")
        session = None
        if self.accept("SESSION"):
            session = self.expect_name().text
        semi = self.parse_semi()
        node = Node("searched", span=(kw.start, semi.span[1]))
        node.adopt(subject)
        node.adopt(verb)
        node.adopt(obj)
        node.adopt(query)
        node.adopt(semi)
        node.attrs = {
            "subject": subject.attrs["text"],
            "verb": verb.attrs["text"],
            "object": obj.attrs["text"],
            "in": where.text,
            "query": query.attrs["value"],
            "hits": hit_n,
            "session": session,
        }
        node.meta.sign = None
        return self.finish(node)

    def parse_gg(self):
        """Flat GG envelope. A v1 extension; not a v0.4.1 statement."""
        kw = self.expect("GG")
        self.expect("FROM")
        origin = self.expect_name()
        self.expect("TO")
        dest = self.expect_name()
        self.expect("TRUST")
        trust = self.expect_name()
        self.expect("AT")
        if self.peek().kind == "string":
            at = self.take_string().attrs["value"]
        else:
            at = self.expect_name().text
        self.expect("TTL")
        ttl = self.expect_name()
        self.expect("CARRIES")
        carries = self.parse_id()
        semi = self.parse_semi()
        node = Node("gg", span=(kw.start, semi.span[1]))
        node.adopt(carries)
        node.adopt(semi)
        node.attrs = {
            "from": origin.text,
            "to": dest.text,
            "trust": trust.text,
            "at": at,
            "ttl": ttl.text,
            "carries": carries.attrs["text"],
        }
        return self.finish(node)

    def _compact_part(self):
        if self.peek().kind in _NAME_KINDS and (
            self.tokens[self.i + 1].text == ":" if self.i + 1 < len(self.tokens) else False
        ):
            ident = self.parse_id()
            return ident.attrs["text"], ident
        token = self.expect_name()
        node = Node("id", span=(token.start, token.end))
        node.attrs = {"text": token.text, "form": "bare", "name": token.text}
        return token.text, node

    def parse_compact(self):
        phase = self.parse_phase()
        parts = []
        nodes = []
        while not self.at(";") and self.peek().kind != "eof":
            text, node = self._compact_part()
            parts.append(text)
            nodes.append(node)
        if len(parts) not in (2, 3):
            self.error("compact form needs two or three terms (A [verb] B)")
        semi = self.parse_semi()
        node = Node("compact", span=(phase.span[0], semi.span[1]))
        node.adopt(phase)
        for part in nodes:
            node.adopt(part)
        node.adopt(semi)
        verb = None
        subject, obj = parts[0], parts[-1]
        if len(parts) == 3:
            verb = parts[1]
        node.attrs = {
            "sign": phase.attrs["sign"],
            "magnitude": phase.attrs["magnitude"],
            "magnitude_text": phase.attrs.get("magnitude_text"),
            "subject": subject,
            "verb": verb,
            "object": obj,
            "parts": parts,
            "phase_node": phase,
        }
        node.meta.sign = phase.attrs["sign"]
        node.meta.magnitude = phase.attrs["magnitude"]
        return self.finish(node)

    def parse_infix_compact(self):
        left_text, left = self._compact_part()
        phase = self.parse_phase()
        if phase.attrs["sign"] != "?":
            self.error("the infix compact form is only the undecided '?'")
        right_text, right = self._compact_part()
        semi = self.parse_semi()
        node = Node("compact", span=(left.span[0], semi.span[1]))
        node.adopt(left)
        node.adopt(phase)
        node.adopt(right)
        node.adopt(semi)
        node.attrs = {
            "sign": "?",
            "magnitude": None,
            "subject": left_text,
            "verb": None,
            "object": right_text,
            "parts": [left_text, right_text],
            "infix": True,
            "phase_node": phase,
        }
        node.meta.sign = "?"
        return self.finish(node)


    def parse_supersede(self):
        kw = self.expect("SUPERSEDE")
        target = self.parse_id()
        self.expect("WITH")
        successor = self.parse_id()
        self.expect("REASON")
        reason = self.take_string()
        witnesses = []
        while self.at("WITNESS"):
            witnesses.append(self.parse_witness())
        semi = self.parse_semi()
        node = Node("transition", span=(kw.start, semi.span[1]))
        node.adopt(target)
        node.adopt(successor)
        node.adopt(reason)
        for witness in witnesses:
            node.adopt(witness)
        node.adopt(semi)
        node.attrs = {
            "op": "supersede",
            "id": "supersede:" + target.attrs["text"],
            "target": target.attrs["text"],
            "successor": successor.attrs["text"],
            "reason": reason.attrs["value"],
            "witnesses": [_plain(w.attrs) for w in witnesses],
        }
        return self.finish(node)

    def parse_retract(self):
        kw = self.expect("RETRACT")
        target = self.parse_id()
        self.expect("REASON")
        reason = self.take_string()
        witnesses = []
        while self.at("WITNESS"):
            witnesses.append(self.parse_witness())
        semi = self.parse_semi()
        node = Node("transition", span=(kw.start, semi.span[1]))
        node.adopt(target)
        node.adopt(reason)
        for witness in witnesses:
            node.adopt(witness)
        node.adopt(semi)
        node.attrs = {
            "op": "retract",
            "id": "retract:" + target.attrs["text"],
            "target": target.attrs["text"],
            "successor": None,
            "reason": reason.attrs["value"],
            "witnesses": [_plain(w.attrs) for w in witnesses],
        }
        return self.finish(node)


def _is_sha256(text):
    return len(text) == 64 and all(c in "0123456789abcdef" for c in text)


def _plain(attrs):
    """Copy attrs without live node pointers, for nested records."""
    out = {}
    for key, value in attrs.items():
        if key.endswith("_node") or isinstance(value, Node):
            continue
        out[key] = value
    return out
