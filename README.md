# KBL: Knowledge Beyond LIMIT

A new knowledge-retrieval **MCP / vAPI** approach, built in the open. Status: **PDL v0.4.1 is the draft truth core. The PDL parser in [`pdl/`](pdl/README.md) (proposal [P-009](docs/proposals/P-009-pdl-v1.md)) is on `main` and passes its unit tests (48/48, `python3 -m unittest pdl.tests.test_pdl_v1`, checked 2026-12-29); after the gate hardening and Steven's two spec decisions of 2026-12-29 (card t2685s10012) it is the adopted truth-core form gate for PDL v0.4.1 ([D-013](docs/DECISIONS.md)). All 7 tracked `.pdl` files validate with 0 errors and round-trip byte-identically (checked 2026-12-29). On the 130-case negative battery of the [stress test](docs/PARSER-TEST-2026-12-29.md) it now rejects 130/130, with 0 accepted and 0 crashes (it was 91/130 at the stress test). Still open: meaning-checking is out of scope by design, the plain-English front-end, and the formal mint ([gate gaps and open steps](pdl/README.md#gate-gaps-from-stress-test-2026-12-29)). The round-14 limit stands: the gate certifies form and bytes, not joins or meaning. It parses the strict v0.4.1 grammar, not the plain-English six-action PDL of 2026-12-26 (see `pdl/README.md`, open steps). Nothing is scored yet.** (Created with AI assistance.)

## Backbone: PDL (Problem Definition Language)
KBL is built on **[docs/PDL-v0.md](docs/PDL-v0.md)** (v0.4.1, 2026-12-11), which is the draft language of KBL's truth core. In short:
* **Two rings, one gate** (the DMP IM / MW / GG split): PDL statements are the checkable **IM core**, a gate (**MW**) checks their form (not their meaning), and the **GG** ring carries everything expressive: council talk (`SAY`), count content (`COUNT`), the spent reading of a checked problem (`ANSWER`), provenance and trust.
* **One sentence = one LINK** `(A, verb, B)` with a **signed phase**: sign = truth direction (`+` yes, `−` no, `?` undecided), magnitude in [0, 1] = confidence.
* **E0** = Open English WordNet 2025 (pinned, [e0/pin.pdl](e0/pin.pdl)); each hyper-meaning-layer adds its own **Ek** for terms WordNet lacks (e.g. [layers/rd/ek.pdl](layers/rd/ek.pdl), a stub).
* **PIQ** = the one open assumption of a problem; its CHECK (the π/2 quarter-turn, Steven's "could be") collapses a viable reading into a signed LINK.
* Steven's reserved decisions are listed as open items in PDL section 9 and the round-14 review in section 13.

**Known limit (council round 14, both members):** the gate certifies form and bytes, not joins or meaning; a well-formed link can still be false. Before relying on it, show that the gate catches real errors.

## Layout
| Path | What | Status |
|---|---|---|
| `docs/PDL-v0.md` | the language (truth core) | draft v0.4.1 |
| `pdl/` | the PDL parser, selective serializer, gate and HTML5+RDFa adapter (Python 3, standard library only); six-action definitions in `pdl/DEFINITIONS.md` | adopted truth-core form gate for PDL v0.4.1 (D-013, updated 2026-12-29); form and bytes only, not meaning; draft, not scored |
| `ocb/` | the OCB (Ordinality Corrected Bibliography) intake: idempotent-upsert SQLite seeder, OCB-QL queries (plain SQL) and tests; the "knowing" layer under KBL ([D-014](docs/DECISIONS.md)). Reads saved dumps from outside the repository; the generated `ocb/ocb.db` is gitignored | draft, graduated from the PoC 2026-12-29; not scored |
| `docs/DESK-TEMPLATE.md` | the generic desk operating structure (the council's working discipline, copyable into any new desk layer) | draft |
| `docs/HOWTO-VERBOSE-IM.md` | verbose PDL/PIQ as IM: spell GG parts and relations (Steven t1607); before/after on L104 | draft |
| `docs/BLANK-METHOD.md` | the single how-to for the BLANK approach (Steven's constructive reductio): his #26 quotes, four moves, short worked example, the og command to copy | draft |
| `docs/CHARTER.md`, `docs/DESIGN-v0.md` | goal, lineage, primitives; earlier design round | draft; DESIGN-v0 annotated where PDL supersedes it |
| `docs/DECISIONS.md` | dated decision log named in CHARTER section 8 (D-001 Label; D-002 desks hold; D-003 desk loop wired; D-004 verbose IM + de-nanny; … D-013 PDL parser adopted as the truth-core form gate) | running |
| `e0/` | E0 pin (OEWN 2025) and the declared verb stub | stub |
| `layers/rd/` | rare-disease layer: `DESK.md` (operating structure), `links.jsonl` (81 records), hunt file, Ek stub | data in **legacy tags** (see below) |
| `layers/fusion/` | the O1 fusion test | legacy tags |
| `layers/pnp/` | `DESK.md` (operating structure); an O1 from L-clb-036 in the L-meta-000 shape: PDL (one open PIQ + proved links), pnp Ek stub, unsent fleet proposal text; Lean in `lean/toolkit/O1LClb036.lean` | draft, new tags |
| `layers/hunt/` | `DESK.md` only: operating structure of the DMP-block hunt desk (council Front C) | draft |
| `layers/ref/` | a targeted reference reading: CMOS-DMP/cmos as the core repo and its working Discussions forum, plus unsent fleet note text | draft, new tags |
| `layers/council/` | council PDL data (GG ring: SAY, COUNT, ANSWER) | empty, rules only |
| `harness/` | the council harness (tooling), see GOVERNANCE | unchanged |
| `lean/toolkit/` | Lean bricks, parked | unchanged |

KBL starts from two earlier pieces of work by the same group (Steven Hrovat, the assistant Moin, and the advisors Claude Opus 5.5 and Gemini 4 Neon, "the council"):

* [StevenHrovat/adhara](https://github.com/StevenHrovat/adhara): a knowledge warehouse turned into a read-only MCP server, with a why-link probe whose phase says yes (0) or no (pi).
* [StevenHrovat/limit](https://github.com/StevenHrovat/limit): DMP-native arms on the LIMIT retrieval benchmark (runs 9 to 11).

Read first: [docs/PDL-v0.md](docs/PDL-v0.md) (the backbone). Then [docs/CHARTER.md](docs/CHARTER.md) (goal, lineage, the primitives quoted verbatim, evaluation discipline, open steps).
And: [docs/DESIGN-v0.md](docs/DESIGN-v0.md) (draft; the council's architecture proposals, disagreements kept).

## Rules of this repo
* Every claim is tagged (tag set decided by Steven, 2026-12-11; PDL section 2): **[A]** the author's own words, verbatim, with source; **[P]** from a verifiable, paper-like source; **[R]** a viable reading, before verification; **[AI]** raw AI/model output. Steven, verbatim: "Once a system is truly +AI, it can simply switch to [A], so we already have that easily baked in 😊"
* **Legacy tags.** Files written before 2026-12-11 (CHARTER, DESIGN-v0, everything under `layers/`, `links.jsonl`) still use the old set: [S] Steven's words (rd layer: also a paper quote, `kind: source_quote`), [I] interpretation, **[R] a measured result (with commit and file)**. **An old [R] is not a new [R].** They are not migrated: where old measured results go needs Steven's yes (PDL open item 4), and the council found the migration not purely mechanical (PDL section 13).
* Evaluations are pre-registered and committed before scoring; every method is run against controls (shuffled labels, phase off, scrambled phase, a plain baseline); negative results are reported as plainly as positive ones.
* Nothing is invented: if a source does not say it, the charter lists it as an open step.

Tooling: [harness/](harness/README.md), the council harness (briefs, worker calls, locks, step logs, pace). It is part of KBL and maintained by the council; see [harness/GOVERNANCE.md](harness/GOVERNANCE.md).

Licence: Apache License 2.0 (see `LICENSE`), from the start and in perpetuity (Steven Hrovat, 2026-12-10).
