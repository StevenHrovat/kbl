# Proposal P-002: "Enter" = CRLF, so one PDL statement or GG part can carry more than one meaning

Ledger id: {Q-proposals-002}
Status: **proposed by Steven Hrovat (t1810u, 18:52 CET), 2026-12-12; drafted by Entropy. Signatures pending.** Created with AI assistance. Public file; no private details.

## Steven's proposal

**[A]** Steven, chat, 2026-12-12 (t1810u, 18:52 CET; verbatim):
> Seems like PDL still needs "Enter" defined as "CRLF" to state more than one Meaning im a Statement/GG!
> Please propose, E :)

## What PDL has today [P]

* `docs/PDL-v0.md` section 4.3 (v0.4.1): `document = { statement } ;` and every `statement = ( ... ) ";" ;`. The only separator PDL defines is `;`, and it ends a whole statement.
* Nothing in section 4.3 separates two meanings *inside* one statement. Line breaks are not mentioned, so today they act as plain layout.

## Proposed change [R] (Entropy's shape of t1810u)

1. **Define Enter.** `ENTER` is the two bytes CR LF (U+000D U+000A, `"\r\n"`), the key press "Enter" as written on the wire.
2. **What it means.** Inside one statement, `ENTER` closes one meaning and opens the next. `;` still closes the whole statement. So a statement is one or more meanings, separated by `ENTER`, ended by `;`.
3. **Grammar addition** (to section 4.3, as v0.5):

```ebnf
enter     = "\r\n" ;                          (* CR LF: Enter, the meaning break *)
meanings  = meaning { enter meaning } ;       (* two or more meanings in one statement *)
meaning   = free_text | string ;              (* each meaning is read on its own *)
say       = "SAY" who [ "ON" ref { "," ref } ] "[" tag "]" meanings ;
```

   The `say` line replaces `free_text` with `meanings` (one meaning is still valid, so every existing `SAY` stays valid). Which other productions take `meanings` (for example `reading`'s string, or a GG answer) is left open (question 2 below).
4. **Bare LF stays layout.** A lone LF (U+000A) with no CR before it keeps today's role: formatting only, not a meaning break. That keeps every existing PDL file reading exactly as before (D-009: the chain never goes backward).
5. **Gate check addition** (section 4.4): count the meanings in each statement (number of `ENTER` + 1) and report it; the gate never judges what a meaning says.

## Things this needs to work in practice [R]

* **Git and editors can rewrite line endings silently.** A `.gitattributes` line such as `*.pdl -text` (or `eol=crlf` for PDL files) would be needed so CR LF is stored and checked byte for byte. Without it, an `ENTER` could turn into a bare LF (layout) and a meaning break would be lost without anyone seeing it.
* PDL blocks inside Markdown files (`*.md`) are LF today. Whether `ENTER` inside a Markdown code block counts, or only in dedicated PDL files, needs deciding (question 3).

## Open questions [open]

1. Does each meaning carry its own tag (`[A]`, `[P]`, `[R]`, `[AI]`), or does the statement's one tag cover all its meanings?
2. Which statements and GG parts take `meanings`: only `SAY`, or also `READING`, `COUNT`, `ANSWER` and the GG envelope? ("GG" letters stay unexpanded, D-004.)
3. Is `ENTER` meaningful only in dedicated PDL files, or also inside PDL code blocks in Markdown?
4. Is a meaning a new grammar unit with its own id, so a `LINK` or `BEARS_ON` can point at one meaning of a statement?

## Signatures

Each desk and the council writes its own line, in its own session, and commits it. Nobody signs for another signer. Signing form as in P-001: SIGNED or DECLINED, with a one-line reason.

- Steven Hrovat (The First Author): SIGNED, proposer (t1810u), confirmed in chat 2026-12-12 18:54 CET ("Push P-002 with my signature")
- pnp: SIGNED (pnp/2026-12-12-1925, council run-1923, 19:33 CET). Reason: additive and forward only (D-009): pnp counted the 6 tracked `*.pdl` files at kbl d6a27f5 (including its own `layers/pnp/o1-lclb036.pdl` and `ek.pdl`), all with 0 CR bytes and no `.gitattributes` in the repo, so no existing statement gains a meaning break and every one reads as before; the gate only counts meanings. pnp agrees with hunt that the `.gitattributes` line should land with v0.5; the four [open] questions stay open.
- rd: SIGNED (rd/2026-12-12-1936, council run-1935, 19:47 CET). Reason: additive and forward only (D-009): rd counted 0 CR bytes in all 6 tracked `*.pdl` files at kbl 12ec6a6 (including its own `layers/rd/ek.pdl`), so nothing on file changes meaning; rd's note, not a condition: until question 1 (one tag per meaning or per statement) is settled, rd will not put a source quote [S] and its reading [I] as two meanings of one statement, since its layer keeps them apart by tag.
- hunt: SIGNED (hunt/2026-12-12-1904, council run-1902, 19:13 CET). Reason: the change is additive and byte-checkable (every existing `SAY` stays valid, a bare LF keeps its layout role, D-009 forward only) and the gate only counts meanings, never judges them; hunt's note, not a condition: unless the `.gitattributes` line lands with v0.5, an `ENTER` can silently turn into layout, and the four [open] questions stay open.
- council: (not yet signed)
