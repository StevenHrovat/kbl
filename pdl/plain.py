"""Plain-English six-action (. , ; : ! ?) front-end for PDL v0.4.1.

Translates plain-English PDL lines (as written in pdl/DEFINITIONS.md and
docs/proposals/rd-pdl-walkthrough.md) into strict PDL v0.4.1 text, which
then runs through the existing strict parser and form gate unchanged.

This module sits in front of the strict gate; it never weakens or bypasses
the gate. Where a plain-English construct is not settled by the docs
(notably ';' as a decidability edge), it does not invent semantics and
records an explicit 'open' note or raises PlainTranslationError.

OEWN 2025 verb synsets used below were verified against the pinned E0
file (SHA-256 9ca6d1dcb75f822fdd66617f7d9da48142ace38dd544d6ad5e2feca1674ad3fe):
  - v:state     = oewn-01011267-v ("express in words")
  - v:correlate = oewn-02665057-v ("to bear a reciprocal or mutual relation")
  - v:relate    = oewn-02730292-v ("be in a relationship with")

Created with AI assistance.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field

from pdl.parser import parse
from pdl.pipeline import Context, run

E0_PIN_TOKEN = "oewn-2025"
E0_PIN_SHA256 = "9ca6d1dcb75f822fdd66617f7d9da48142ace38dd544d6ad5e2feca1674ad3fe"

_VERBS = {
    "v:state": ("oewn-01011267-v", "source", "claim", "express in words"),
    "v:correlate": ("oewn-02665057-v", "premise", "consequence", "to bear a reciprocal or mutual relation"),
    "v:relate": ("oewn-02730292-v", "a", "b", "be in a relationship with"),
}

_LAYER_RE = re.compile(r"^[A-Za-z][A-Za-z0-9_-]*$")
_WHO_RE = re.compile(r"^[A-Za-z0-9_/@.-]+$")
_LINK_ID_PREFIX_RE = re.compile(r"^([A-Z][A-Za-z0-9_-]*[0-9][A-Za-z0-9_-]*)\s*([.!])\s+(.+)$")
_READING_STANDALONE_RE = re.compile(r"^Reading\s+\[(A|P|R|AI)\]\s*:\s*(.+)$")
_READING_INLINE_RE = re.compile(r"\bReading\s+\[(A|P|R|AI)\]\s*:")
_SEARCHED_RE = re.compile(r"^Searched\s*:\s*(.+)$")
_CONFIDENCE_RE = re.compile(r"^r\s*=\s*(.+)$", re.IGNORECASE)
_NUMBER_RE = re.compile(r"^[+-]?[0-9]+(?:\.[0-9]+)?$", re.ASCII)
_PHASE_RE = re.compile(
    r"^(?:recorded\s+)?phase\s+(yes|no|open|undecided)(?:\b\s*(.*))?$",
    re.IGNORECASE,
)
_WITNESS_TAG_RE = re.compile(r"\[(A|P|R|AI)\]")
_HITS_RE = re.compile(r"^([0-9]+)\s+hits?$", re.IGNORECASE)
_SESSION_PARENS_RE = re.compile(r"\(([A-Za-z0-9_-]+/[A-Za-z0-9_./-]+)\)")
_CONTEXT_PHRASES = frozenset({
    "human",
    "humans",
    "mouse",
    "mice",
    "rat",
    "rats",
    "pig",
    "pigs",
    "human and pig",
    "human trial",
    "mouse model",
    "in vitro",
    "in vivo",
    "ex vivo",
    "clinical trial",
    "cross-sectional",
    "longitudinal",
})
_CONTEXT_KV_RE = re.compile(r"^(species|study|cohort|model|context)\s*:\s*(.+)$", re.IGNORECASE)


class PlainTranslationError(ValueError):
    """Raised when plain-English PDL cannot be translated unambiguously."""

    def __init__(self, message: str, line: int = 1, filename: str | None = None):
        self.detail = message
        self.line = line
        self.filename = filename
        loc = f"{filename or '<plain>'}:{line}: {message}"
        super().__init__(loc)


@dataclass
class PlainNote:
    severity: str
    code: str
    line: int
    message: str

    def format(self) -> str:
        return f"[{self.severity}] {self.code} (line {self.line}): {self.message}"

    def to_dict(self) -> dict:
        return {
            "severity": self.severity,
            "code": self.code,
            "line": self.line,
            "message": self.message,
        }


@dataclass
class PlainResult:
    pdl: str
    layer: str
    notes: list[PlainNote] = field(default_factory=list)
    statement_count: int = 0


def _quote(text: str) -> str:
    escaped = (
        text.replace("\\", "\\\\")
        .replace('"', '\\"')
        .replace("\n", "\\n")
        .replace("\r", "\\r")
        .replace("\t", "\\t")
    )
    return f'"{escaped}"'


def _slug(text: str, max_len: int = 40) -> str:
    s = re.sub(r"[^a-z0-9]+", "-", text.lower()).strip("-")
    if not s:
        s = "item"
    return s[:max_len].rstrip("-") or "item"


def _find_outside_quotes(text: str, pattern: re.Pattern) -> re.Match | None:
    """Find first regex match whose start index is outside double quotes and backticks."""
    in_dq = False
    in_bt = False
    masked = []
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if in_dq:
            masked.append(" ")
            if ch == "\\" and i + 1 < n:
                masked.append(" ")
                i += 2
                continue
            if ch == '"':
                in_dq = False
            i += 1
            continue
        if in_bt:
            masked.append(" ")
            if ch == "`":
                in_bt = False
            i += 1
            continue
        if ch == '"':
            in_dq = True
            masked.append(" ")
            i += 1
            continue
        if ch == "`":
            in_bt = True
            masked.append(" ")
            i += 1
            continue
        masked.append(ch)
        i += 1
    return pattern.search("".join(masked))


def _split_top_level(text: str, seps: str) -> list[tuple[str, str]]:
    """Split text on any char in seps outside quotes, backticks, and parentheses.

    Returns list of (piece, separator_before_piece).
    """
    parts: list[tuple[str, str]] = []
    buf: list[str] = []
    sep_before = ""
    in_dq = False
    in_bt = False
    depth = 0
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if in_dq:
            buf.append(ch)
            if ch == "\\" and i + 1 < n:
                buf.append(text[i + 1])
                i += 2
                continue
            if ch == '"':
                in_dq = False
            i += 1
            continue
        if in_bt:
            buf.append(ch)
            if ch == "`":
                in_bt = False
            i += 1
            continue
        if ch == '"':
            in_dq = True
            buf.append(ch)
            i += 1
            continue
        if ch == "`":
            in_bt = True
            buf.append(ch)
            i += 1
            continue
        if ch == "(":
            depth += 1
            buf.append(ch)
            i += 1
            continue
        if ch == ")" and depth > 0:
            depth -= 1
            buf.append(ch)
            i += 1
            continue
        if depth == 0 and ch in seps:
            parts.append(("".join(buf).strip(), sep_before))
            buf = []
            sep_before = ch
            i += 1
            continue
        buf.append(ch)
        i += 1
    parts.append(("".join(buf).strip(), sep_before))
    return parts


def _find_action_colon(text: str) -> int | None:
    """Find a PDL ':' action (':' followed by whitespace) outside quotes/parens.

    Ratios like 'CSF:plasma' (no space after ':') are not action colons.
    """
    in_dq = False
    in_bt = False
    depth = 0
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if in_dq:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_dq = False
            i += 1
            continue
        if in_bt:
            if ch == "`":
                in_bt = False
            i += 1
            continue
        if ch == '"':
            in_dq = True
        elif ch == "`":
            in_bt = True
        elif ch == "(":
            depth += 1
        elif ch == ")" and depth > 0:
            depth -= 1
        elif depth == 0 and ch == ":" and i + 1 < n and text[i + 1].isspace():
            return i
        i += 1
    return None


def _extract_quoted_strings(text: str, line_no: int, filename: str | None) -> tuple[list[str], str]:
    """Extract one or more double-quoted strings separated by 'and' / ',' / whitespace.

    Returns (quotes, remainder_after_last_quote).
    """
    quotes: list[str] = []
    i = 0
    n = len(text)
    while i < n:
        while i < n and text[i].isspace():
            i += 1
        if i >= n:
            break
        if quotes:
            m_sep = re.match(r"^(?:and\b|,)\s*", text[i:], re.IGNORECASE)
            if m_sep:
                i += m_sep.end()
            elif text[i] == ".":
                i += 1
                while i < n and text[i].isspace():
                    i += 1
                break
            else:
                break
            while i < n and text[i].isspace():
                i += 1
            if i >= n:
                break
        if text[i] != '"':
            break
        j = i + 1
        buf: list[str] = []
        while j < n:
            if text[j] == "\\" and j + 1 < n:
                nxt = text[j + 1]
                buf.append({"n": "\n", "t": "\t", "r": "\r", "\\": "\\", '"': '"'}.get(nxt, nxt))
                j += 2
                continue
            if text[j] == '"':
                j += 1
                break
            buf.append(text[j])
            j += 1
        else:
            raise PlainTranslationError("unterminated quote in witness", line_no, filename)
        quotes.append("".join(buf))
        i = j
    return quotes, text[i:].strip()


def _parse_source_spec(raw: str, line_no: int, filename: str | None) -> tuple[str, str, str]:
    """Parse a plain-English witness source into (strict_source, ek_slug, ek_label)."""
    s = raw.strip()
    if not s:
        raise PlainTranslationError("witness is missing a source before ':'", line_no, filename)
    m_pmid = re.fullmatch(r"PMID\s+(\S+)", s)
    if m_pmid:
        val = m_pmid.group(1)
        return f"PMID {val}", f"pmid-{_slug(val)}", f"PMID {val}"
    m_pmc = re.fullmatch(r"PMC\s+(\S+)", s)
    if m_pmc:
        val = m_pmc.group(1)
        return f"PMC {val}", f"pmc-{_slug(val)}", f"PMC {val}"
    m_commit = re.fullmatch(r"COMMIT\s+(\S+)(?:\s+(\S+))?", s)
    if m_commit:
        h, path = m_commit.group(1), m_commit.group(2)
        strict = f"COMMIT {h} {path}" if path else f"COMMIT {h}"
        return strict, f"commit-{_slug(h)}", strict
    m_hand = re.fullmatch(r"HAND_IN\s+(\S+)", s)
    if m_hand:
        val = m_hand.group(1)
        return f"HAND_IN {val}", f"hand-in-{_slug(val)}", f"HAND_IN {val}"
    return _quote(s), f"src-{_slug(s)}", s


def _parse_witnesses(witness_text: str, line_no: int, filename: str | None) -> list[dict]:
    """Parse one or more '[TAG] <source>: "<quote>" [and "<quote>"]' clauses."""
    positions: list[tuple[int, int, str]] = []
    in_dq = False
    i = 0
    n = len(witness_text)
    while i < n:
        ch = witness_text[i]
        if in_dq:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_dq = False
            i += 1
            continue
        if ch == '"':
            in_dq = True
            i += 1
            continue
        if ch == "[":
            m = _WITNESS_TAG_RE.match(witness_text, i)
            if m:
                positions.append((m.start(), m.end(), m.group(1)))
                i = m.end()
                continue
        i += 1

    if not positions:
        raise PlainTranslationError("expected a [P], [A], [R], or [AI] witness", line_no, filename)

    out: list[dict] = []
    for idx, (start, end, tag) in enumerate(positions):
        chunk_end = positions[idx + 1][0] if idx + 1 < len(positions) else len(witness_text)
        chunk = witness_text[end:chunk_end].strip()
        colon_idx = _find_action_colon(chunk)
        if colon_idx is None:
            c2 = chunk.find(":")
            if c2 >= 0 and c2 + 1 < len(chunk) and chunk[c2 + 1] == '"':
                colon_idx = c2
        if colon_idx is None:
            raise PlainTranslationError(
                f"witness [{tag}] must have '<source>: \"<quote>\"'", line_no, filename
            )
        src_raw = chunk[:colon_idx].strip()
        quote_part = chunk[colon_idx + 1 :].strip()
        quotes, remainder = _extract_quoted_strings(quote_part, line_no, filename)
        if not quotes:
            raise PlainTranslationError(
                f"witness [{tag}] is missing a quoted verbatim text", line_no, filename
            )
        if remainder:
            raise PlainTranslationError(
                f"unexpected trailing text after witness quote: {remainder!r}", line_no, filename
            )
        if tag in ("P", "A"):
            strict_src, src_slug, src_label = _parse_source_spec(src_raw, line_no, filename)
            kind = "source_quote" if tag == "P" else "author_words"
        else:
            strict_src = _quote(src_raw) if src_raw else None
            src_slug = f"src-{_slug(src_raw)}" if src_raw else None
            src_label = src_raw or None
            kind = "reading" if tag == "R" else "model_output"
        for q in quotes:
            out.append({
                "tag": tag,
                "kind": kind,
                "source": strict_src,
                "source_slug": src_slug,
                "source_label": src_label,
                "text": q,
            })
    return out


def _is_context_clause(clause: str) -> tuple[str, str] | None:
    """Return (key, value) if clause is a recognized species/study context clause."""
    m_kv = _CONTEXT_KV_RE.match(clause)
    if m_kv:
        return m_kv.group(1).lower(), m_kv.group(2).strip()
    if clause.lower() in _CONTEXT_PHRASES:
        return "context", clause
    return None


def translate_plain(
    source: str,
    *,
    layer: str = "plain",
    who: str = "desk",
    filename: str | None = None,
) -> PlainResult:
    """Translate plain-English six-action PDL text to strict PDL v0.4.1 text."""
    if not _LAYER_RE.fullmatch(layer):
        raise PlainTranslationError(f"invalid layer name {layer!r}", 1, filename)
    if not _WHO_RE.fullmatch(who):
        raise PlainTranslationError(f"invalid author token {who!r}", 1, filename)

    if isinstance(source, (bytes, bytearray)):
        source = bytes(source).decode("utf-8")

    notes: list[PlainNote] = []
    used_verbs: list[str] = []
    ek_terms: dict[str, tuple[str, str | None]] = {}
    statements: list[str] = []

    link_counter = 0
    reading_counter = 0
    piq_counter = 0
    search_counter = 0
    last_link_id: str | None = None
    used_reading_ids: set[str] = set()

    def use_verb(vid: str) -> str:
        if vid not in used_verbs:
            used_verbs.append(vid)
        return vid

    def add_term(slug: str, label: str, def_source: str | None = None) -> str:
        tid = f"ek:{layer}:{slug}"
        if tid not in ek_terms:
            ek_terms[tid] = (label, def_source)
        return tid

    for line_no, raw_line in enumerate(source.splitlines(), start=1):
        line = raw_line.strip()
        if not line or line.startswith("--"):
            continue

        # 1. Standalone Reading [R/A/P/AI]: ...
        m_read = _READING_STANDALONE_RE.match(line)
        if m_read:
            tag, body = m_read.group(1), m_read.group(2).strip()
            if not body:
                raise PlainTranslationError("Reading has no text", line_no, filename)
            reading_counter += 1
            if last_link_id and f"{layer}:{last_link_id}-reading" not in used_reading_ids:
                rid = f"{layer}:{last_link_id}-reading"
            else:
                rid = f"{layer}:reading-{reading_counter}"
            used_reading_ids.add(rid)
            statements.append(f"READING {rid} BY [{tag}] {who} {_quote(body)} ;")
            continue

        # 2. Searched: <engine> `<query>` ...
        m_search = _SEARCHED_RE.match(line)
        if m_search:
            body = m_search.group(1).strip()
            m_eng = re.match(r"^([A-Za-z0-9_.-]+)\s+(.+)$", body)
            if not m_eng:
                raise PlainTranslationError("Searched line must name a search engine and query", line_no, filename)
            engine = m_eng.group(1)
            rest = m_eng.group(2).strip()
            if rest.startswith("`"):
                end_bt = rest.find("`", 1)
                if end_bt < 0:
                    raise PlainTranslationError("unterminated backtick query in Searched line", line_no, filename)
                query = rest[1:end_bt]
                after_query = rest[end_bt + 1 :].strip()
            elif rest.startswith('"'):
                qs, after_query = _extract_quoted_strings(rest, line_no, filename)
                if not qs:
                    raise PlainTranslationError("unterminated quoted query in Searched line", line_no, filename)
                query = qs[0]
            else:
                raise PlainTranslationError(
                    "Searched query must be wrapped in backticks (`...`) or double quotes (\"...\")",
                    line_no,
                    filename,
                )
            if after_query.startswith(","):
                after_query = after_query[1:].strip()

            first_sent = after_query
            followup = ""
            dot_parts = _split_top_level(after_query, ".")
            if len(dot_parts) > 1:
                first_sent = dot_parts[0][0]
                followup = ". ".join(p for p, _ in dot_parts[1:] if p).strip()
                if followup and not followup.endswith("."):
                    followup += "."

            hits: int | None = None
            session: str | None = None
            extra_notes: list[str] = []
            for clause, _ in _split_top_level(first_sent, ","):
                if not clause:
                    continue
                m_sess = _SESSION_PARENS_RE.search(clause)
                if m_sess:
                    session = m_sess.group(1)
                    clause = (clause[: m_sess.start()] + clause[m_sess.end() :]).strip()
                m_hits = _HITS_RE.match(clause)
                if m_hits:
                    hits = int(m_hits.group(1))
                elif clause:
                    extra_notes.append(clause)
            if hits is None:
                raise PlainTranslationError("Searched line is missing a hit count (e.g. '7 hits')", line_no, filename)

            search_counter += 1
            sid = f"search-{search_counter}"
            subj = add_term(f"{sid}-query", f"{engine} search {search_counter}")
            obj = add_term(f"{sid}-target", "join target (plain-English search)")
            vid = use_verb("v:relate")
            sess_clause = f" SESSION {session}" if session else ""
            statements.append(
                f"SEARCHED ({subj}, {vid}, {obj}) IN {engine} QUERY {_quote(query)} HITS {hits}{sess_clause} ;"
            )
            note_parts = []
            if extra_notes:
                note_parts.append(", ".join(extra_notes) + ".")
            if followup:
                note_parts.append(followup)
            if note_parts:
                rid = f"{layer}:{sid}-note"
                used_reading_ids.add(rid)
                statements.append(
                    f"READING {rid} BY [R] {who} {_quote(' '.join(note_parts))} ;"
                )
            last_link_id = None
            continue

        # 3. Open question ending in '?' (optionally followed by 'Open.')
        m_wtag = _find_outside_quotes(line, _WITNESS_TAG_RE)
        if m_wtag is None:
            m_q = re.match(r"^(.+\?)\s*(?:Open\.?)?$", line)
            if m_q:
                q_text = m_q.group(1).strip()
                piq_counter += 1
                pid = f"PIQ:{layer}-q{piq_counter}"
                statements.append(
                    f"PIQ {pid} : {_quote(q_text)} "
                    'FIXED "open (plain-English question; fixed terms not yet declared)" '
                    "SEEMS unclear "
                    'CHECK "open (check not yet specified in plain-English input)" ;'
                )
                last_link_id = None
                continue

        # 4. Sourced plain-English link line (with optional inline Reading [R]: ...)
        inline_reading: tuple[str, str] | None = None
        m_inline = _find_outside_quotes(line, _READING_INLINE_RE)
        work = line
        if m_inline is not None:
            r_tag = m_inline.group(1)
            r_body = line[m_inline.end() :].strip()
            if not r_body:
                raise PlainTranslationError("inline Reading has no text", line_no, filename)
            inline_reading = (r_tag, r_body)
            work = line[: m_inline.start()].strip()

        m_first_tag = _find_outside_quotes(work, _WITNESS_TAG_RE)
        if m_first_tag is None:
            raise PlainTranslationError(
                "plain-English statement is missing a [P] or [A] source witness "
                "(use '?' for an open question, 'Reading [R]:' for a reading, or 'Searched:' for a search)",
                line_no,
                filename,
            )

        claim_part = work[: m_first_tag.start()].strip()
        witness_part = work[m_first_tag.start() :].strip()
        if not claim_part:
            raise PlainTranslationError("missing claim text before witness", line_no, filename)

        explicit_id: str | None = None
        m_id = _LINK_ID_PREFIX_RE.match(claim_part)
        if m_id:
            explicit_id = m_id.group(1)
            claim_body = m_id.group(3).strip()
        else:
            claim_body = claim_part

        if not claim_body:
            raise PlainTranslationError("empty claim body", line_no, filename)

        if claim_body.endswith("?"):
            raise PlainTranslationError(
                "a '?' question cannot carry a signed witness on the same statement", line_no, filename
            )
        if not (claim_body.endswith(".") or claim_body.endswith("!")):
            raise PlainTranslationError(
                "plain-English claim must end with '.' (end of sentence) or '!' (states) before the witness",
                line_no,
                filename,
            )
        claim_body = claim_body[:-1].strip()
        if not claim_body:
            raise PlainTranslationError("empty claim body before '.'/'!'", line_no, filename)

        witnesses = _parse_witnesses(witness_part, line_no, filename)

        raw_clauses = _split_top_level(claim_body, ",;")
        if any(sep == ";" for _, sep in raw_clauses):
            notes.append(PlainNote(
                severity="open",
                code="semicolon-open",
                line=line_no,
                message="';' as a decidability edge is open in pdl/DEFINITIONS.md; "
                        "split as a plain-English clause separator without inventing semantics",
            ))

        magnitude_text: str | None = None
        sign: str = "+"
        scope_note: str | None = None
        context_pairs: list[tuple[str, str]] = []
        claim_clauses: list[str] = []

        for clause, _ in raw_clauses:
            if not clause:
                continue
            m_conf = _CONFIDENCE_RE.match(clause)
            if m_conf:
                val = m_conf.group(1).strip()
                if not _NUMBER_RE.fullmatch(val):
                    raise PlainTranslationError(f"confidence 'r = {val}' is not a valid number", line_no, filename)
                if magnitude_text is not None:
                    raise PlainTranslationError("duplicate 'r = ...' confidence in one sentence", line_no, filename)
                magnitude_text = val
                continue
            m_phase = _PHASE_RE.match(clause)
            if m_phase:
                pword = m_phase.group(1).lower()
                if pword == "no":
                    sign = "-"
                elif pword == "yes":
                    sign = "+"
                else:
                    sign = "?"
                tail = (m_phase.group(2) or "").strip()
                if tail:
                    scope_note = f"phase {pword} {tail}"
                continue
            ctx_kv = _is_context_clause(clause)
            if ctx_kv is not None:
                context_pairs.append(ctx_kv)
                continue
            claim_clauses.append(clause)

        if not claim_clauses:
            raise PlainTranslationError("claim sentence has no claim text after metadata clauses", line_no, filename)

        claim_text = ", ".join(claim_clauses)

        if sign in ("+", "-") and magnitude_text is None:
            raise PlainTranslationError(
                "signed claim is missing recorded confidence 'r = <0..1>'; "
                "refusing to invent '+1' (invariant 4)",
                line_no,
                filename,
            )

        if explicit_id:
            link_local = explicit_id
        else:
            link_counter += 1
            link_local = f"plain-{link_counter}"
        link_id = f"{layer}:{link_local}"
        last_link_id = link_local

        action_colon = _find_action_colon(claim_text)
        if action_colon is not None:
            premise = claim_text[:action_colon].strip()
            consequence = claim_text[action_colon + 1 :].strip()
            if not premise or not consequence:
                raise PlainTranslationError("':' action requires both premise and consequence", line_no, filename)
            subj = add_term(f"{_slug(link_local)}-premise", premise)
            obj = add_term(f"{_slug(link_local)}-consequence", consequence)
            vid = use_verb("v:correlate")
        else:
            primary = witnesses[0]
            if primary["source_slug"]:
                def_src = primary["source"] if primary["tag"] in ("P", "A") else None
                subj = add_term(primary["source_slug"], primary["source_label"], def_source=def_src)
            else:
                subj = add_term(f"{_slug(link_local)}-source", "unspecified source")
            obj = add_term(f"{_slug(link_local)}-claim", claim_text)
            vid = use_verb("v:state")

        sphase = "?" if sign == "?" else f"{sign}{magnitude_text}"

        parts = [f"LINK {link_id} : {sphase} ({subj}, {vid}, {obj})"]
        if context_pairs:
            kv_str = ", ".join(f"{k}: {_quote(v)}" for k, v in context_pairs)
            parts.append(f"CONTEXT {{ {kv_str} }}")
        if scope_note:
            parts.append(f"SCOPE {_quote(scope_note)}")
        for w in witnesses:
            src_seg = f" {w['source']}" if w["source"] else ""
            parts.append(f"WITNESS [{w['tag']}] {w['kind']}{src_seg} {_quote(w['text'])}")
        statements.append(" ".join(parts) + " ;")

        if inline_reading is not None:
            r_tag, r_body = inline_reading
            rid = f"{layer}:{link_local}-reading"
            used_reading_ids.add(rid)
            statements.append(f"READING {rid} BY [{r_tag}] {who} {_quote(r_body)} ;")

    doc_lines: list[str] = [
        "-- Translated from plain-English PDL by pdl.plain (PDL v0.4.1 target). Created with AI assistance.",
    ]
    if used_verbs or ek_terms:
        doc_lines.append(f"E0 PIN {E0_PIN_TOKEN} SHA256 {E0_PIN_SHA256} ;")
    for vid in used_verbs:
        synset, a1, a2, gloss = _VERBS[vid]
        doc_lines.append(f"VERB {vid} = SENSE {synset} ARGS ({a1}, {a2}) ;   -- OEWN 2025: {gloss}")
    if ek_terms:
        doc_lines.append(f"EK {layer} OVER E0 @{E0_PIN_TOKEN} HASH <not-computed> {{")
        for tid, (label, def_src) in ek_terms.items():
            def_clause = def_src if def_src else "NOT_WRITTEN"
            doc_lines.append(f"  TERM {tid} = {_quote(label)} DEF {def_clause} ;")
        doc_lines.append("}")
    if statements:
        doc_lines.append("")
        doc_lines.extend(statements)

    pdl_text = "\n".join(doc_lines) + "\n"
    return PlainResult(pdl=pdl_text, layer=layer, notes=notes, statement_count=len(statements))


def parse_plain(
    source: str,
    *,
    layer: str = "plain",
    who: str = "desk",
    filename: str | None = None,
):
    """Translate plain-English PDL and parse with the unchanged strict parser."""
    result = translate_plain(source, layer=layer, who=who, filename=filename)
    doc = parse(result.pdl, filename=filename)
    return doc, result


def validate_plain(
    source: str,
    *,
    layer: str = "plain",
    who: str = "desk",
    ctx: Context | None = None,
    filename: str | None = None,
):
    """Translate plain-English PDL and run the unchanged strict parser + form gate."""
    result = translate_plain(source, layer=layer, who=who, filename=filename)
    doc = run(result.pdl, ctx=ctx, filename=filename)
    errors = [f for f in doc.findings if f.severity == "error"]
    return doc, errors, result
