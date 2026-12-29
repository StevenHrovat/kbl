# PDL definitions: the six main actions (. , ; : ! ?)

Written 2026-12-26 and reviewed by Steven Hrovat the same day. It changes no desk file, no rule, no PDL text (`docs/PDL-v0.md`) and no `lean/root/` file. Created with AI assistance. Public file; no private or health details.

**Why this file.** Steven asked on 2026-12-26: "Are we writing down the PDL definitions somewhere? If not, there should be a KBL/PDL folder with all the needed info." Before this file, kbl held the PDL language draft in [`docs/PDL-v0.md`](../docs/PDL-v0.md) (v0.4.1) and the parser proposal in [`docs/proposals/P-009-pdl-v1.md`](../docs/proposals/P-009-pdl-v1.md); the `pdl/` folder held the parser code and its [README](README.md). None of them defined the six marks as PDL actions. This file is the definitions home. It sits beside the parser README instead of replacing it, so the parser notes stay as they are.

**KBL's role.** Steven, 2026-12-26 [A]: "KBL is supposed to be the main store of Knowledge that is then interacted with through IM and GG, so getting KBL/the fleet set up to handle that communication feels key."

## The six main actions

Steven, 2026-12-26 [A]: "We should focus on our 6 main actions for PDL (.,;:!?), the rest is just more or less English." And: "The D6 readings of PDL are pretty good. The main thing that needs changing is . and :."

| Mark | PDL action | Provenance |
|---|---|---|
| `.` | The end of a PDL sentence, and nothing more. | Steven, 2026-12-26 [A]: "A . should be the end of a PDL sentence and nothing more." This replaces D6's "`.` contains" / "`.` (included)" for PDL. |
| `,` | A commutative operator: both sides can be added to make a bigger statement, and the order can pivot around the comma. It builds up the structure inside a sentence. | Steven, 2026-12-09, relayed in limit `docs/asking-operators.md` [A, relayed]: "The comma is a commutative operator, so both sides can be added to make a bigger statement, but the order can pivot around the comma like with + in math"; and, in the next sentence, "while \",\" let's you build up the structure in a sentence". D6 does not define `,` as an operator. |
| `;` | A decidability edge. | D6, gravity `e887d8b`, `docs/paper/D6/draft/00-abstract-introduction.md` lines 199–200: "`;` a decidability edge"; table line 363: "with a margin a run settles; on the circle it cannot be decided". |
| `:` | Explicitly opens up "consequences" / "correlated events" with that sentence. | Steven, 2026-12-26 [A]: "Meanwhile : explicitly opens up "consequences"/"correlated events" with that sentence." This replaces D6's "`:` a commutative property" and the 2026-12-09 reading "relates full sentences" for PDL. |
| `!` | States. | D6, `00-abstract-introduction.md` line 199: "`!` states"; lines 126–127: "`!` (settled by a certificate anyone can check)". |
| `?` | Asks; undecided / open. | D6, line 199: "`?` asks"; line 126: "`?` (does it exist)"; table: "posed, never assumed". kbl [`docs/PDL-v0.md`](../docs/PDL-v0.md) 4.1: "unsigned `?` = undecided / open"; 4.3: "`?` = unsigned = undecided". |

D6 marks its own six-operator list **[reading]** (R.12q). D6's sixth operator is `""`, the empty set; Steven's six PDL actions have `,` instead. How `;` as a decidability edge works inside a plain-English PDL sentence is not spelled out further here [open].

## Everything else is plain English

The rest of a PDL statement is more or less English. Do not over-define. Steven, 2026-12-26: "Getting stuck over-defining seems to be the trap RD is currently in." A sourced connection does not wait for a verb registry, a term registry, declared ids, hashes or a parser pass. If a source says it, write it down, with the PMID and the source's own words beside it.

## Grounding invariants

1. **Keep sourced sides separate.** Each sourced statement keeps its own PMID and quote. Two sourced sides do not make the join between them sourced.
2. **A join nobody states stays open.** Write it as a question (`?`), never as a stated link.
3. **"Not found" is not "false".** A search with no hit, or a source that does not measure something, is scoped absence.
4. **Keep the recorded confidence.** Carry the record's r (0 to 1); do not write `+1` for a plain "yes" when the record holds a lower r.
5. **Never invent a quote or a PMID.** Copy the source's words byte for byte.
6. **Keep species and study visible.** A mouse result stays a mouse result.
7. **Keep readings apart from quotes.** A reading [R] never signs a link.

## Where PDL lives in kbl, and IM and GG

| Path | What it holds |
|---|---|
| [`docs/PDL-v0.md`](../docs/PDL-v0.md) | PDL v0.4.1, the draft language and truth core (grammar in 4.3, signed phase in 4.1). |
| [`docs/proposals/P-009-pdl-v1.md`](../docs/proposals/P-009-pdl-v1.md) | The parser write-up (see [D-013](../docs/DECISIONS.md), corrected 2026-12-29). |
| [`pdl/README.md`](README.md) and `pdl/*.py` | The parser code (adopted as the KBL reader / lossless serializer and as a non-blocking sidecar validator for the v0.4.1 files; D-013, corrected 2026-12-29). Passes 35/35 unit tests and round-trips all 7 tracked `.pdl` files byte-identically. It is not yet a complete truth-core form gate and must not be relied on to catch form errors until the open gate gaps are closed. See [gate gaps](README.md#gate-gaps-from-stress-test-2026-12-29). Plain-English PDL remains unsupported and open. |
| [`docs/HOWTO-VERBOSE-IM.md`](../docs/HOWTO-VERBOSE-IM.md) | Verbose PDL/PIQ as IM. |
| [`docs/proposals/rd-pdl-walkthrough.md`](../docs/proposals/rd-pdl-walkthrough.md) | rd walkthrough with two worked examples. |
| `e0/*.pdl`, `layers/*/ek.pdl`, `layers/pnp/o1-lclb036.pdl` | Existing PDL data files. |

PDL v0.4.1 frames PDL statements as the checkable IM core, with the GG ring carrying the expressive part (README, "Backbone: PDL"). How KBL is read and written through IM and GG in practice, including message shapes and who may write, is **[open]** here. PDL v0.4.1 section 9 also leaves open how PDL relates to IM version 0 (Q-pdl-007). Nothing in this file specifies that interface.

Created with AI assistance.
