# PDL parser (`pdl/`)

**What it is.** A clean-room Python 3 parser, selective serializer, form gate and HTML5+RDFa adapter for [PDL v0.4.1](../docs/PDL-v0.md), the draft language of KBL's truth core. Standard library only; no install step. It was proposed as [P-009](../docs/proposals/P-009-pdl-v1.md) (2026-12-18) and is a **form gate** for the v0.4.1 truth core covering duplicate/conflicting ids, E0/Ek term and endpoint resolution (`LAYER USES`), source/synset/hash formats and `LAYER`/`EK` hash agreement, compact statements, `ANSWER` reading checks, exact `[0, 1]` magnitude bounds, numeric parse safety, witness string sources, required `SAY`/`COUNT` tags, non-empty `CONTEXT`/`COUNT`, unique optional `LINK` clauses, ASCII spans/digits, NUL rejection, `--repo` external validation, quoted `SAY` text, and `LINK`/`PIQ` clause order ([D-013](../docs/DECISIONS.md), updated 2026-12-29). It is the **adopted truth-core form gate for PDL v0.4.1**. It passes 48/48 unit tests and rejects 130/130 negative stress cases with 0 crashes and 0 accepted, and all 7 tracked `.pdl` files validate with 0 errors and round-trip byte-identically (checked 2026-12-29). See [Gate gaps (from stress test 2026-12-29)](#gate-gaps-from-stress-test-2026-12-29). PDL v0.4.1 stays a draft, and nothing here is scored. Created with AI assistance.

**Known limit (council round 14, both members):** the gate certifies form and bytes, not joins or meaning; a well-formed link can still be false. Even a complete form check says nothing about whether claims are true. Still open: meaning-checking is out of scope by design, the plain-English front-end (`Q-decisions-030`), and the formal mint (`Q-decisions-029`); CR-only comments and mixed-script identifiers generally are also still undecided (`Q-decisions-040`).

The definitions of the six main PDL actions (`. , ; : ! ?`) are kept in [DEFINITIONS.md](DEFINITIONS.md) (2026-12-26).

## Run the tests

From the repository root:

```
python3 -m unittest pdl.tests.test_pdl_v1
```

Checked 2026-12-29 on `main` (Python 3.13.5): 46 tests, all passing.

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

1. **Strict grammar vs plain-English PDL.** This parser reads the declared-statement grammar of PDL v0.4.1 section 4.3 (`LINK`, `PIQ`, `READING`, declared `VERB`s and Ek terms, each statement ended by `;`). Steven's direction of 2026-12-26 ([DEFINITIONS.md](DEFINITIONS.md)) is six main actions (`. , ; : ! ?`) with the rest "more or less English". Plain-English PDL is unsupported and remains open. In the 2026-12-29 stress test, all 9 tested walkthrough lines were rejected. Checked 2026-12-29: the plain-English examples in the rd walkthrough (section 4, "L72. Pathogenic HTT carriers ..."; section 5, "Does one source follow ...? Open.") are rejected by `python3 -m pdl parse` with exit 1 ("expected a statement"). How the parser and gate should treat plain-English PDL is open; nothing is changed here.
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
* **Plain-English PDL** (`Q-decisions-030`): unsupported; see open step 1 above.
* **Formal mint of the adoption** (`Q-decisions-029`): not run; see open step 4 above.
* **Meaning:** out of scope by design. The round-14 limit stands: the gate certifies form and bytes, not joins or meaning.
