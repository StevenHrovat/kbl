# PDL parser (`pdl/`)

**What it is.** A clean-room Python 3 parser, selective serializer, form gate and HTML5+RDFa adapter for [PDL v0.4.1](../docs/PDL-v0.md), the draft language of KBL's truth core. Standard library only; no install step. It was proposed as [P-009](../docs/proposals/P-009-pdl-v1.md) (2026-12-18) and is a **form gate** for the v0.4.1 truth core covering duplicate/conflicting ids, E0/Ek term and endpoint resolution (`LAYER USES`), source/synset/hash formats and `LAYER`/`EK` hash agreement, compact statements, `ANSWER` reading checks, exact `[0, 1]` magnitude bounds, numeric parse safety, witness string sources, required `SAY`/`COUNT` tags, non-empty `CONTEXT`/`COUNT`, unique optional `LINK` clauses, ASCII spans/digits, NUL rejection, `--repo` external validation, quoted `SAY` text, and `LINK`/`PIQ` clause order ([D-013](../docs/DECISIONS.md), updated 2026-12-29). It is the **adopted truth-core form gate for PDL v0.4.1**. It passes 48/48 unit tests and rejects 130/130 negative stress cases with 0 crashes and 0 accepted, and all 7 tracked `.pdl` files validate with 0 errors and round-trip byte-identically (checked 2026-12-29). See [Gate gaps (from stress test 2026-12-29)](#gate-gaps-from-stress-test-2026-12-29). PDL v0.4.1 stays a draft, and nothing here is scored. Created with AI assistance.

**Known limit (council round 14, both members):** the gate certifies form and bytes, not joins or meaning; a well-formed link can still be false. Even a complete form check says nothing about whether claims are true. Still open: meaning-checking is out of scope by design, remaining plain-English front-end questions (`Q-decisions-030`, partial front-end in `pdl/plain.py`), and the formal mint (`Q-decisions-029`); CR-only comments and mixed-script identifiers generally are also still undecided (`Q-decisions-040`).

The definitions of the six main PDL actions (`. , ; : ! ?`) are kept in [DEFINITIONS.md](DEFINITIONS.md) (2026-12-26).

## Run the tests

From the repository root:

```
python3 -m unittest pdl.tests.test_pdl_v1 pdl.tests.test_plain
```

Checked 2026-12-29 on `main` (Python 3.13.5): 80 tests (48 strict v0.4.1 + 32 plain-English front-end), all passing.

## Command line

From the repository root:

```
python3 -m pdl parse layers/rd/ek.pdl
python3 -m pdl validate layers/pnp/o1-lclb036.pdl
python3 -m pdl validate layers/pnp/o1-lclb036.pdl --format problem+json
python3 -m pdl validate /path/outside/checkout.pdl --repo /path/to/kbl
python3 -m pdl roundtrip e0/pin.pdl
python3 -m pdl to-html layers/council/ek.pdl
python3 -m pdl from-html page.html
python3 -m pdl collapse --help
python3 -m pdl plain notes.plain.pdl --layer rd --validate
python3 -m pdl og-validate saved-og-dump.json --format json
```

* `parse` prints a versioned JSON summary of the statements (`schema_version` `pdl/v1`).
* `validate` runs Ek binding, the G0 root check and the form gates of PDL v0.4.1 section 4.4, and exits 1 only on an error. `open`, `warning` and `info` findings do not fail it: for example, `layers/rd/ek.pdl` reports `def: open` and an open Ek hash, with 0 errors.
* `roundtrip` exits 1 unless `serialize(parse(file))` is byte-identical to the file. All 7 `.pdl` files tracked in the repo round-trip byte-identically (checked 2026-12-29).
* `collapse` performs the PIQ quarter-turn on request and writes the result to standard output.

Checked 2026-12-29: `validate` on each of the 7 tracked `.pdl` files (`e0/pin.pdl`, `e0/verbs.pdl`, `layers/council/ek.pdl`, `layers/pnp/ek.pdl`, `layers/pnp/o1-lclb036.pdl`, `layers/rd/ek.pdl`, `layers/ref/cmos-reference-reading.pdl`) exits 0 with 0 errors.

## Python quickstart

Run from the repository root (so that `pdl` is importable), for example with `python3 -` and this on standard input:

```python
import pdl
from pdl.pipeline import context_for

path = "layers/pnp/o1-lclb036.pdl"
source = pdl.read_source(path)
doc = pdl.parse(source, filename=path)
print(len(doc.statements()), "statements")
print("round trip byte-identical:", pdl.serialize(doc) == source)

doc, errors = pdl.validate(doc, context_for(path))
for f in doc.findings:
    print(f.format())
print(len(errors), "error(s)")
```

Output, checked 2026-12-29:

```
12 statements
round trip byte-identical: True
INFO    g0-verified: grounded through G0-b992de3723fa
INFO    span-unchecked [pnp:bridge-reductio] @3071..3336: pnp:bridge-reductio span @268..268 was not byte-checked
INFO    span-unchecked [pnp:bridge-construction] @3338..3615: pnp:bridge-construction span @283..283 was not byte-checked
INFO    span-unchecked [pnp:one-tick-refutes] @3617..3891: pnp:one-tick-refutes span @217..217 was not byte-checked
INFO    span-unchecked [pnp:root-bridge] @3893..4148: pnp:root-bridge span @57..57 was not byte-checked
0 error(s)
```

`context_for(path)` loads the sibling `layers/*/ek.pdl`, `e0/verbs.pdl` and `harness/ROOT-G0.json` of the checkout. `pdl.load(path)` reads, parses and analyses a file in one call. Public names are listed in `pdl.__all__` (`pdl/__init__.py`).

## Plain-English front-end (`pdl/plain.py`)

A translation layer sitting **in front of** the unchanged strict parser and form gate. It translates plain-English six-action PDL (`. , ; : ! ?`, per [DEFINITIONS.md](DEFINITIONS.md) and [docs/proposals/rd-pdl-walkthrough.md](../docs/proposals/rd-pdl-walkthrough.md)) into strict PDL v0.4.1 text, which then passes through the existing strict `parse` and `validate` gate unchanged. It never weakens or bypasses the gate.

### Run it

```
python3 -m pdl plain notes.plain.pdl --layer rd
python3 -m pdl plain notes.plain.pdl --layer rd --validate
python3 -m pdl plain notes.plain.pdl --layer rd --validate --repo /path/to/kbl --format json
```

* Without `--validate`, prints strict PDL v0.4.1 to standard output (and any `[open]` translation notes to standard error).
* With `--validate`, runs the unchanged strict parser and form gate on the translated output and exits 1 on any error.

### Six-action mapping implemented

| Mark | `DEFINITIONS.md` action | Current front-end mapping | Status |
|---|---|---|---|
| `.` | End of a PDL sentence, and nothing more. | Ends a plain-English claim, reading, search, or open note; maps to strict `;`. | Implemented |
| `,` | Commutative operator; builds structure inside a sentence. | Splits top-level clauses inside a claim sentence in any order (`r = <num>`, phase cue, species/study context, claim text). | Implemented for single-claim sentences; multi-claim `,` is open |
| `;` | A decidability edge (D6). | Split as a plain-English clause separator and flagged with `[open] semicolon-open` without inventing decidability-edge semantics. | Open (not settled in `DEFINITIONS.md`) |
| `:` | Opens up "consequences" / "correlated events" with that sentence; also structural separator in `PMID N: "..."`, `Reading [R]: ...`, `Searched: ...`. | Structural colons bind source/label to body; an action colon (`<premise>: <consequence>`, space after `:`; ratios like `CSF:plasma` are untouched) maps to `v:correlate` (OEWN 2025 `oewn-02665057-v`). | Implemented; directed consequence vs symmetric correlation is open |
| `!` | States (D6). | Ends a stated claim (`L12! ...` or `<claim>!`), producing a signed `LINK` only with a `[P]`/`[A]` witness and explicit `r = <0..1>`. Unwitnessed `!` or missing `r =` is rejected. | Implemented; whether `!` may carry a default confidence is open |
| `?` | Asks; undecided / open (D6; PDL 4.1). | Maps `<question>? [Open.]` (with no signed witness) to an open `PIQ` (`SEEMS unclear`, explicit open placeholders for `FIXED`/`CHECK`). | Implemented; `PIQ` vs undecided `?` `LINK` is open |

Verified 2026-12-29: all **9/9** blockquoted lines in `docs/proposals/rd-pdl-walkthrough.md` (sections 4 and 5) translate individually and combined, validate with 0 errors through the unchanged strict gate, and round-trip byte-identically. The front-end is **partial**, not complete: see the open questions below and `Q-decisions-030` in [docs/DECISIONS.md](../docs/DECISIONS.md). The round-14 limit still stands: form and bytes only, not meaning or joins; PDL v0.4.1 stays a draft.

### Plain-English open questions (under `Q-decisions-030`)

1. **`;` decidability edge:** how `;` should work inside a plain-English PDL sentence (currently flagged `[open] semicolon-open`).
2. **`:` directionality:** whether `:` should stay symmetric (`v:correlate`) or distinguish directed consequences.
3. **`,` multi-claim sentences:** whether `,` can join two independent claims into multiple `LINK`s in one sentence.
4. **`?` target form:** whether a plain-English question should map to an open `PIQ` (with placeholder `FIXED`/`CHECK`) or to an undecided `?` `LINK`.
5. **Default `LINK` shape and `READING` author:** claims without an action colon currently emit `(source, v:state, claim)` with `DEF NOT_WRITTEN` (avoiding invented NLP splits) and default `READING` author `desk` (`--who`).
6. **`!` without `r = ...`:** currently refused per invariant 4 (never invent `+1`); whether `!` should ever imply a default confidence.

## How it works

Stages, in order: tokenizer, parser, optional syntax transforms, then the postprocessors `ek_bind`, `g0_root`, `piq_collapse` (only when a quarter-turn is requested), and `gates`.

Documents are `pdl/v1`. Audit records (`[A]`, `[P]`, `[R]`, `LINK`, `ANSWER`, `PIQ`) are not hard-deleted; `supersede` and `retract` append a forward statement. Mutations take an idempotency key and `if_match` / `if_none_match`. Failures are RFC 9457 problem objects (`--format problem+json`).

## Read next

* [docs/PDL-v0.md](../docs/PDL-v0.md): the language, grammar (section 4.3), gate checks (section 4.4), open questions (section 9), round-14 review (section 13).
* [docs/proposals/P-009-pdl-v1.md](../docs/proposals/P-009-pdl-v1.md): the full write-up of this package.
* [DEFINITIONS.md](DEFINITIONS.md): the six main PDL actions and the plain-English direction (2026-12-26).
* [docs/PARSER-TEST-2026-12-29.md](../docs/PARSER-TEST-2026-12-29.md): the stress test of 2026-12-29.
* [docs/proposals/rd-pdl-walkthrough.md](../docs/proposals/rd-pdl-walkthrough.md): two worked plain-English rd examples.

## Open steps (named, not decided)

1. **Strict grammar vs plain-English PDL (`Q-decisions-030`).** The strict parser (`python3 -m pdl parse`) still reads only the declared-statement grammar of PDL v0.4.1 section 4.3 and rejects plain-English input directly. A separate plain-English front-end (`pdl/plain.py`, `python3 -m pdl plain`) now sits in front of the unchanged strict parser and gate, translating all 9/9 rd walkthrough lines cleanly into strict PDL v0.4.1. It is partial: see [Plain-English open questions](#plain-english-open-questions-under-q-decisions-030) above.
2. **The six marks inside the grammar.** In the v0.4.1 grammar, `;` ends a statement, `,` separates list items, `:` separates an id from its body, and `?` is the unsigned phase. `.` is only part of the `..` span syntax or of a word. `!` is not a token: the tokenizer rejects it ("unexpected character '!'"). So the marks do not carry the DEFINITIONS.md actions (`.` sentence end, `,` commutative operator, `;` decidability edge, `:` consequences / correlated events, `!` states). [open]
3. **`;` as a decidability edge** inside a plain-English PDL sentence is not spelled out (DEFINITIONS.md; rd walkthrough section 6, point 1). [open]
4. **Formal mint.** D-013, as updated 2026-12-29, records the parser as the adopted truth-core form gate for PDL v0.4.1. No mint was run for it, and no desk or council signature lines exist for P-009. Whether the adoption should also be carried by a mint is left to the council's mint process. [open]

## Gate gaps (from stress test 2026-12-29)

Stress-tested 2026-12-29 ([docs/PARSER-TEST-2026-12-29.md](../docs/PARSER-TEST-2026-12-29.md)); hardened 2026-12-29 (`d852d64`, `a769034`, `2fcc482`). Negative battery: **130/130 caught cleanly, 0 crashes, 0 accepted** (up from 127/130 after the hardening, and from 91/130 caught, 1 crash, 38 accepted at the stress test). Robustness crashes: **0** (down from 2).

**Resolved (2026-12-29):**
* **Duplicate and conflicting ids** (`Q-decisions-032`, retired): duplicate statement/symbol, `EK`, `LAYER`, and `E0 PIN` ids within a document are rejected.
* **Term and endpoint resolution** (`Q-decisions-033`, retired): undeclared `e0:` terms, bare/wrong-namespace endpoints, cross-layer `ek:` terms without `USES`, and `EK`/`TERM` layer mismatches are rejected.
* **Sources, synsets, pins and hashes** (`Q-decisions-034`, retired): `synset`, `PMID`/`PMC`/`COMMIT`/`HAND_IN` formats, `EK`/`E0 PIN` hashes, and `LAYER`/`EK` hash agreement are checked per section 4.3/3.6 (unspecified lengths are not invented).
* **Compact statements** (`Q-decisions-035`, retired): signed/undecided compact statements and expanded compact links run through the LINK form gate.
* **`ANSWER` reading check** (`Q-decisions-036`, retired): `ANSWER FROM READING` must name an existing `READING`.
* **Unhandled numeric exceptions** (`Q-decisions-037`, retired): nonnumeric `EXTRA_R`, invalid dotted numbers, and >4000-digit numeric literals produce located `ParseError`s.
* **Exact magnitude bounds** (`Q-decisions-038`, retired): signed magnitudes and `EXTRA_R 0` are compared exactly against `[0, 1]` / `0`.
* **Files outside the checkout** (`Q-decisions-041`, retired): `python3 -m pdl validate FILE --repo PATH` loads KBL libraries from the given checkout root.
* **`SAY` free text** (`Q-decisions-039`, retired): Steven decided on 2026-12-29 (card t2685s10012) to keep it a quoted string. Section 4.3 now writes `string` where it wrote `free_text`; unquoted `SAY` text is rejected ("expected a string").
* **`LINK`/`PIQ` clause order** (part of `Q-decisions-040`): Steven decided on 2026-12-29 (card t2685s10012) to require the exact section 4.3 order. Out-of-order `LINK` and `PIQ` clauses are now rejected with a located `ParseError`.

**Still open (named, not decided):**
* **Lexical edge cases** (`Q-decisions-040`): CR-only comments, and mixed-script identifiers generally. Steven's clause-order decision of 2026-12-29 did not cover these; the spec does not define them, and they were not among the accepted battery cases.
* **Plain-English PDL** (`Q-decisions-030`): partial front-end added (`pdl/plain.py`, 9/9 walkthrough lines translate and validate through the unchanged strict gate); six design questions remain open (see above).
* **Formal mint of the adoption** (`Q-decisions-029`): not run; see open step 4 above.
* **Meaning:** out of scope by design. The round-14 limit stands: the gate certifies form and bytes, not joins or meaning.

## OpenGoat bridge (sidecar)

**What it does.** `pdl/bridge.py` and the `og-validate` command read **saved** OpenGoat dumps, map them onto PDL v0.4.1 statements, and run the produced document through the unchanged strict parser and form gate. It is non-blocking: it reads and validates only, never calls `og`, and changes nothing in the fleet. It was built while OpenGoat was in its deep-research pause, from dumps saved under `/workspace/og-fleet-share/drafts/rd-synthesis/work/` (not committed here). Created with AI assistance.

**Honest skeleton.** The dumps carry no confidence, no field that decides a sign, and only a relation *word* (not a verb synset). So the bridge **never emits a signed LINK** and never invents a sign, a magnitude or a verb synset. It emits undecided `?` statements plus open mapping flags. Upgrading a passed hand-in to a signed LINK waits on Steven's rules (below).

### Run it

```
python3 -m pdl og-validate SAVED_DUMP [--kind auto|row|handin|board|mine] [--format text|json|problem+json]
python3 -m pdl og-validate passed-claims.json --verdicts mine-all.txt --passed-only
python3 -m pdl og-validate mine-all.txt --claims passed-claims.json --passed-only
python3 -m pdl og-validate kids/<hunt>.json --show-items
python3 -m pdl og-validate board-all.json -o bridge-out.pdl
```

* `--kind auto` detects a board (`verb: board` with `tasks`), a show row (`task` object), hand-in records (a list with `task` and `answer`), or a `mine-all.txt` listing (lines starting `MINE`).
* `mine-all.txt` lists only hand-in id, task id and verdict. `--claims` joins the hand-in records (for example `passed-claims.json`) by task id; `--verdicts` supplies the verdicts to hand-in records. `--passed-only` keeps hand-ins whose verdict is `passed`.
* `--piq-fixed`, `--piq-seems` and `--piq-check` let the caller supply the three PIQ clauses a row does not carry. They are flagged `piq-clauses-caller-supplied`.
* The exit code is 0 once the dump is read, whatever the report says (non-blocking); 2 means the input could not be read or its kind detected.

### og -> PDL mapping implemented

| Saved og data (real field) | PDL emitted | Open flag |
|---|---|---|
| hand-in `subject`, `object` (e.g. `HGNC:7127`, `ORPHA:443909`) | Ek terms `ek:rd:hgnc-7127`, label from the ask phrase "state that A … B?", `DEF NOT_WRITTEN` | `def: open` (gate) |
| hand-in subject + object with relation word (`answer.relation`, `relation`, or the ask phrase) | compact `? A B ;` (no verb) | `verb-synset-open` |
| `answer.stated` + verdict from `mine-all.txt` | nothing signed; phase stays `?` | `sign-rule-open`, `magnitude-missing` |
| `ids` paper (PMC/PMID) + `answer.spans[].quote` | `LINK rd:og-<task>-states : ? (paper, v:state, claim)` with `WITNESS [P] source_quote PMC n @start..end "quote"` (the plain-English front-end's shape; `v:state` = `oewn-01011267-v`) | `witness-shape-open` |
| paper named but no span quote / `ids` empty | no witness written | `witness-quote-missing` / `witness-paper-missing` |
| hand-in reading (`stated`, `relation`, `effect`, `note`, verdict) | `READING rd:og-<task>-handin BY [R] og-rd "…"` | — |
| counter / whole-paper hand-in | only the `READING` | `kind-not-a-link` / `kind-paper-pairs` |
| hub row (`task.kind` hunt, claim, paper, direction, goal; `task.ask.plain`) | PIQ candidate kept in the report; written only with caller-supplied FIXED/SEEMS/CHECK | `piq-fixed-missing`, `piq-seems-missing`, `piq-check-missing` |

### Counts on the saved rd dumps (2026-12-29)

| Input | Items | Valid `?` statement through the gate | Flagged | Unmapped | Gate errors |
|---|---|---|---|---|---|
| `live/passed-claims.json` joined to `mine-all.txt`, passed only | 274 | 271 (compact `? A B`; 116 of them also get the `[P]` witness LINK) | 274 | 0 | 0 |
| `mine-all.txt` alone, passed only | 277 (274 passed hand-ins + 3 proposals) | 0 | 0 | 277 | 0 |
| `mine-all.txt` + `--claims live/passed-claims.json`, passed only | 277 | 271 | 274 | 3 (proposals) | 0 |
| `kids/*.json` (33 hunt + 3 direction rows) | 36 | 0 (36 PIQ candidates in the report) | 0 | 36 | 0 |
| `show-*.json` (7 direction, 1 goal, 1 claim) | 9 | 0 (9 PIQ candidates) | 0 | 9 | 0 |
| `board-all.json` (3012 paper + 3 claim tasks) | 3015 | 0 (3015 PIQ candidates) | 0 | 3015 | 0 |

No item is "ok" (mapped with no open flag), and no signed LINK was emitted. Main flag reasons for the 274 passed hand-ins: `magnitude-missing` 271, `verb-synset-open` 271, `sign-rule-open` 268, `witness-quote-missing` 127, `witness-shape-open` 116, `witness-paper-missing` 28, `answer-missing` 3, `kind-not-a-link` 2, `kind-paper-pairs` 1. The 3 passed hand-ins without a `?` statement are the 2 counter and 1 whole-paper reads. `mine-all.txt` alone: `hand-in-body-missing` 274. Rows: every row lacks FIXED, SEEMS and CHECK; 2 hunt rows and 1 board task are flagged `row-blocked`; direction and goal rows are also flagged `row-kind-not-one-question`.

### Open mapping questions for Steven

1. **Verb:** which verb and synset should each og relation word get (`associated_with`, `causes`, `inhibits`, `treats`, `modulates`, `binds`, `activates`, "acts on", "is linked to")?
2. **Sign:** what sign should a passed reading get: `stated` → `+`, and `not_stated` → `−` (scoped to that paper) or `?`? And what about `stated_differently`?
3. **Magnitude:** what confidence should a passed hand-in carry? `layers/rd/links.jsonl` records 0.67 and 0.5, but those values are not in the og dumps.
4. **Witness placement:** may the `[P]` quote sit on the "(paper, v:state, claim)" LINK, or should it attach to (A, verb, B)? The compact form cannot carry a witness.
5. **PIQ clauses:** what should a hunt or claim row's PIQ use for FIXED, SEEMS and CHECK? Is the row's `accept` rule acceptable as CHECK?
6. **Other kinds:** how should counter and whole-paper hand-ins map? They have no (A, verb, B).

**Caveats.** The bridge emits undecided `?` statements only, until Steven sets the sign, magnitude and verb rules. The gate checks form and bytes, not meaning (round-14 limit). It reads saved dumps, not the live fleet. PDL v0.4.1 is a draft.
