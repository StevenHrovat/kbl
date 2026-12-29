# PDL parser (`pdl/`)

**What it is.** A clean-room Python 3 parser, selective serializer, form gate and HTML5+RDFa adapter for [PDL v0.4.1](../docs/PDL-v0.md), the draft language of KBL's truth core. Standard library only; no install step. It was proposed as [P-009](../docs/proposals/P-009-pdl-v1.md) (2026-12-18) and is adopted as the KBL reader / lossless serializer and as a non-blocking sidecar validator for the v0.4.1 files ([D-013](../docs/DECISIONS.md), corrected 2026-12-29). It passes its 35/35 unit tests, and all 7 tracked `.pdl` files validate with 0 errors and round-trip byte-identically (checked 2026-12-29). It is **not yet a complete truth-core form gate** and must not be relied on to catch form errors until the open gate gaps are closed. See [Gate gaps (from stress test 2026-12-29)](#gate-gaps-from-stress-test-2026-12-29). PDL v0.4.1 stays a draft, and nothing here is scored. Created with AI assistance.

**Known limit (council round 14, both members):** the gate certifies form and bytes, not joins or meaning; a well-formed link can still be false. Even a complete form check would say nothing about whether claims are true, and the current form check is incomplete: a clean `validate` does not show that the file is free of form errors.

The definitions of the six main PDL actions (`. , ; : ! ?`) are kept in [DEFINITIONS.md](DEFINITIONS.md) (2026-12-26).

## Run the tests

From the repository root:

```
python3 -m unittest pdl.tests.test_pdl_v1
```

Checked 2026-12-29 on `main` (Python 3.13.5): 35 tests, all passing.

## Command line

From the repository root:

```
python3 -m pdl parse layers/rd/ek.pdl
python3 -m pdl validate layers/pnp/o1-lclb036.pdl
python3 -m pdl validate layers/pnp/o1-lclb036.pdl --format problem+json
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
4. **Formal mint.** D-013, as corrected, records the adoption of the parser as reader, serializer and non-blocking sidecar. No mint was run for it, and no desk or council signature lines exist for P-009. Whether the adoption should also be carried by a mint is left to the council's mint process. [open]

## Gate gaps (from stress test 2026-12-29)

Tested on kbl `72d7e23`; full evidence in [docs/PARSER-TEST-2026-12-29.md](../docs/PARSER-TEST-2026-12-29.md). Of 130 malformed inputs, 91 were rejected cleanly with a diagnostic, 1 only by an unhandled exception, and 38 were accepted. Some clean rejections were incidental. All items below remain open; they are the work remaining to make this a complete form gate. The same items are recorded in D-013 with ledger ids. The parser code was not changed by this documentation correction.

1. **Duplicate and conflicting ids.** Seven of eight duplicate cases passed silently, including two LINKs with the same id and opposite signs; the eighth failed for an unrelated reason. In a further test, a PIQ collapsed to a duplicated id and released a dependent link as positive. Remaining: reject or flag duplicate definitions. (D-013: Q-decisions-032)
2. **Undeclared terms and endpoints.** Every `e0:` id is assumed resolved, so undeclared E0 terms passed, as did bare endpoints and endpoints in the wrong namespace. Another layer's Ek term could be used without `USES`. Full LINKs with undeclared Ek endpoints were flagged, but compact statements with undeclared Ek terms were not. Remaining: reject or openly flag unresolved E0 terms, malformed endpoints and cross-layer terms. (D-013: Q-decisions-033)
3. **Sources, synsets, pins and hashes.** Malformed PMID/PMC, COMMIT/HAND_IN, synsets and E0 pins passed; two conflicting E0 pins passed; a LAYER could name an EK hash different from its EK block's hash; arbitrary non-hex EK hashes were treated like the documented `<not-computed>` placeholder. Remaining: check these forms and check that LAYER and EK pins agree. (D-013: Q-decisions-034)
4. **Compact statements bypass the gate.** In an additional test outside the 130 inputs, a signed compact statement with no witness, an undeclared verb and an undeclared Ek term passed with no diagnostic, also when expanded through the Python pipeline. Remaining: apply the LINK gate to compact statements, including expanded ones. (D-013: Q-decisions-035)
5. **ANSWER references.** When the PIQ itself had no FROM READING, an ANSWER naming a nonexistent reading passed. Remaining: check that the named reading exists. (D-013: Q-decisions-036)
6. **Unhandled exceptions.** Non-numeric `EXTRA_R`, an invalid fractional ECHO value and extremely large numbers raised unhandled exceptions instead of clean parse errors. Remaining: convert these into parse errors with diagnostics. (D-013: Q-decisions-037)
7. **Inexact magnitude bounds.** The magnitude `+1.000000000000000000001` was accepted because it rounds to 1.0 as a float. Remaining: compare magnitudes exactly against [0, 1]. (D-013: Q-decisions-038)
8. **Grammar coverage.** The parser rejects quoted string sources on LINK witnesses, which section 4.3 of docs/PDL-v0.md allows, and unquoted SAY text, for which the spec leaves `free_text` undefined. Remaining: support string sources on witnesses or amend the grammar, and settle the SAY form. (D-013: Q-decisions-039)
9. **Other deviations and underspecified forms.** Reordered LINK and PIQ clauses, repeated SCOPE, empty CONTEXT and COUNT lists, and SAY or COUNT without the required tag were accepted, as were reversed spans, a span written with an underscore, NUL characters in strings, Arabic-Indic digits in a magnitude, mixed-script identifiers and a CR-only comment case. Remaining: decide which are allowed and make the grammar and parser agree. (D-013: Q-decisions-040)
10. **Files outside the checkout.** The CLI cannot point a file outside the checkout at the repository libraries; such a file fails with unresolved terms. Remaining for native fleet integration: provide a way to supply that library context. (D-013: Q-decisions-041)

Not adopted as the complete truth-core form gate until these are closed. Even after closing them, the round-14 limit remains: the gate certifies form and bytes, not joins or meaning.

Created with AI assistance.
