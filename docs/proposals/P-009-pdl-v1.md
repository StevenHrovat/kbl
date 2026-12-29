# Proposal P-009: a PDL v1 parser, selective serializer, and HTML5+RDFa adapter

Ledger id: {Q-proposals-009}
Status: **the adopted truth-core form gate for PDL v0.4.1, recorded in [D-013](../DECISIONS.md) as updated 2026-12-29 (48/48 unit tests; 130/130 of the negative stress battery rejected, 0 crashes). From 2026-12-29 until that update it was recorded as adopted as the KBL reader / lossless serializer and as a non-blocking sidecar validator for the v0.4.1 files, because the gate gaps were still open. The earlier wording of the same day, based on a reading of t2683u, called it the adopted parser for the truth core; that overstated it. It round-trips all 7 tracked `.pdl` files byte-identically. Still open: meaning-checking is out of scope by design, the plain-English front-end, and the formal mint. See the [stress test](../PARSER-TEST-2026-12-29.md) and the [gate gaps](../../pdl/README.md#gate-gaps-from-stress-test-2026-12-29). Plain-English PDL is unsupported and open. PDL v0.4.1 stays a draft. The round-14 limit stands: the gate certifies form and bytes, not joins or meaning. Before 2026-12-29: offered, not ordered. Formal mint of the adoption: not run, open (D-013 open step 1). The proposal text below is kept as written on 2026-12-18; where it says "No parser exists" or describes itself as a proposal, that was the state then.** Created with AI assistance. Public file; no private details.

## 0. What this is

PDL v0.4.1 says "No parser exists." This proposal adds one, as a self-contained Python 3 package at `pdl/`, using only the standard library. It parses the grammar in PDL v0.4.1 section 4.3 and the `.pdl` files already in the repo. It does not decide any open item in PDL section 9. Where the repo's own files already depart from the EBNF (placeholder hashes, `COMMIT repo@rev path`, no semicolon after an `EK` block, `AT` values that are strings), the parser accepts the file as written and the gate reports the open state instead of inventing a resolution.

The code is clean-room. The selective serializer and the HTML adapter follow the *shape* of a source-span serializer and of HTML5+RDFa with an out-of-band attribute. No Wikimedia code was copied.

## 1. Pipeline

```
source text
  -> tokenizer          comments and whitespace stay in the source, not in the token stream
  -> parser             concrete syntax tree; every node keeps a source span
  -> transformers       optional; compact sugar expands only when asked
  -> ek_bind            explicit ids are bound, never rewritten
  -> g0_root            root record checked; the pointer is metadata
  -> piq_collapse       the quarter-turn, only when a caller requests the act
  -> gates              PDL v0.4.1 section 4.4, form only
```

`python3 -m pdl validate FILE` runs that pipeline against the file, loading sibling `layers/*/ek.pdl`, `e0/verbs.pdl`, and `harness/ROOT-G0.json` when they sit in the same checkout. Exit 0 when there is no error. `open` and `warning` do not fail the process: an Ek `HASH <not-computed>` stays open, which is the same reading `harness/pin-check` already prints.

## 2. IR, and what stays out of band

A node carries three things:

* the surface, in `attrs` (the id, the quote, the written sign);
* a source span, `(start, end)` as Unicode code-point offsets into the original string (slicing that string and encoding UTF-8 is byte-identical, including the `↔` in `layers/pnp/o1-lclb036.pdl`);
* `meta`, which the gate may fill without dirtying the node.

`meta` holds the ring (`IM` or `GG`), the tag, the G0 id, the Ek binding, `def: open`, the PIQ state, the quarter-turn flag, the voting hold, and the gate's embedding stamp. None of that is written back into an untouched span. A `SAY` is tagged `ring=GG`, `can_change_sign=false`, `can_collapse=false`, `can_witness=false`. The gate reads `SAY`, `COUNT`, `ANSWER`, and a `GG` envelope only to record that, then keeps them out of checks 1–6. Check 8 still stamps an `ANSWER`.

## 3. Selective serialization

A clean node is emitted as its original slice. A dirty node that still has a span is rebuilt by copying the gaps between its children and splicing each child. A node that was never in the source is rendered from its attributes.

So:

* `parse` then `serialize`, with no edit, is byte-identical for every `.pdl` file in the repo, comments included.
* Marking a statement dirty without changing it splices back to the same bytes.
* Replacing one `READING`'s text, or appending a `[P]` witness to one `LINK`, leaves every other span in place. The `[A]` quotes, including the backslash-escaped quotes in `pnp:o1-definition`, are the original bytes.
* A PIQ quarter-turn inserts `COLLAPSED TO`, a signed `LINK`, and an `ANSWER`. The reading it came from is not edited. A link `GIVEN` that PIQ keeps its written sign; on a false collapse its voting phase becomes `?` in `meta` only.

The quarter-turn refuses `[R]` and `[AI]`, an unclear PIQ, a second collapse, a magnitude outside `[0, 1]`, and an `[A]` witness with no source. `π/2` is recorded as `meta.quarter_turn` on the act. No resting link stores it.

## 4. Gates that are implemented

From section 4.4, as form checks:

1. A `LINK` verb must be declared in the file or in `e0/verbs.pdl`. An `ek:` id must be declared in the document or in that layer's Ek. `DEF NOT_WRITTEN` is `def: open` (severity open, not a failure). E0 itself is not vendored. A caller may pass a label-to-synset map; surface lookup is E0 first, then the layer Ek, and a collision if both exist and the term does not say `OVERRIDES`. An id already written is never changed.
2. A signed magnitude must lie in `[0, 1]`. A signed `0` is a warning (question 9.14), not a silent rewrite to `?`.
3. A `[P] source_quote` with no source is an error. Any other `[P]` witness with no source is a warning. A span is byte-checked only when the caller supplies the text; otherwise it is reported unchecked.
4. A signed link needs a `[P]` or `[A]` witness. `[R]` and `[AI]` alone cannot sign one. An `[A]` witness needs a source and verbatim text. `TEXT_NOT_IN_REPO` is never a witness.
5. `ECHO reflection_of` requires `EXTRA_R 0`.
6. A link `GIVEN` a PIQ that is not collapsed to `+` is held at `?` for voting. The written sign stays.
7. `SAY`, `COUNT`, `ANSWER`, and the GG envelope never change a sign, never collapse a PIQ, and are never witnesses.
8. `COLLAPSED TO` must name a signed link in the document. An `ANSWER` must name that PIQ, that reading, and that link. `EMBEDDING` is recomputed (`RESOLVED`, `DEF_OPEN`, `UNRESOLVED`). A value the author wrote that disagrees is an error. A missing stamp is reported, not invented into the source.
9. A `-` link that shares a triple with a `SEARCHED` and has no `[P]` or `[A]` witness is an error. `SEARCHED` itself has no sign.

Ek `HASH` values that are not 64 lowercase hex digits stay open (PDL open item 13e). This proposal does not compute an Ek hash.

## 5. G0

`g0_root` loads a root record and checks that its id is `G0-` plus the first 12 hex digits of `root_sha256`. Every `G0-` plus 12 hex digits cited in the source must be that id. The repo record `harness/ROOT-G0.json` is `G0-b992de3723fa`, and `e0/pin.pdl` cites it. The id is then stored on `meta.g0_id`. The pass does not rewrite the file.

## 6. HTML5 + RDFa

`to-html` writes a document with `prefix="pdl: https://kbl.local/ns/pdl#"` and `data-pdl-version="1"`. That URI is a placeholder for this proposal, not a registered namespace. The visible text is the claim or the quote. Sign, magnitude, tag, source, G0, ring, binding, and PIQ state are RDFa (`typeof`, `about`, `property`, `rel`, `resource`, `content`) plus one `data-pdl` JSON attribute per node. `from-html` rebuilds an IR from that. The quotes come back as decoded text. Original byte offsets are not recovered through HTML; that is what the selective serializer is for.

A flat `GG FROM … TO … TRUST … AT … TTL … CARRIES … ;` is accepted so an envelope can be parsed and round-tripped. PDL v0.4.1 section 13 keeps that envelope out of `statement`. It is a v1 extension, it is GG-ring, and it adds no gate check. A brace block inside the envelope is not accepted.

## 7. Resources and commands

The core is resource-shaped. A **Document** holds **Record**s. An **Ek** is the layer vocabulary. A **PIQ** and a **Link** are records with their own commands. The commands are `validate`, `collapse`, `supersede`, and `retract` (`pdl/commands.py`). They are in-process hooks with the same refusal rules an HTTP handler would use. This proposal does not open a socket.

Audit records — a `[A]`, `[P]`, `[R]`, or `[AI]` claim, and every `READING`, `WITNESS`, `LINK`, `ANSWER`, and `PIQ` — are not hard-deleted. `refuse_hard_delete` returns 409, and the serializer refuses to drop one that was flagged deleted. Forward motion is a new statement, so the old span stays byte-identical:

```
SUPERSEDE rd:lens WITH rd:next REASON "a later source"
  WITNESS [P] source_quote PMID 1 "quoted later" ;
RETRACT rd:next REASON "withdrawn"
  WITNESS [A] author_words COMMIT abc n.md "quoted later" ;
```

`REASON` and an `[A]` or `[P]` witness are required. The target's `meta.record_state` becomes `superseded` or `retracted`. The bytes of the target, including an untouched `[A]` quote, are copied through. A second identical call returns the first transition and does not write another one. v0.4.1 does not have these two statements; they are a v1 extension, in the GG ring, and they do not change a sign.

## 8. Version, idempotency, concurrency, problems

Every document is stamped `schema_version` `pdl/v1`. JSON bodies from the CLI are envelopes with that field. HTML carries `data-pdl-version="1"` on the document, and the same version inside `data-pdl`. A fragment that says version `2` is a 400 problem. A document with no version attribute is read as v1, so the files already in the repo still round-trip.

Mutations take an optional `idempotency_key`. The same key and the same body return the record that was created the first time, including a retried `collapse`: one `LINK`, one `ANSWER`. The same key with a different body is a 409. With no key, the operation is still deduped by a fingerprint of its body, and a `PIQ` that already collapsed to that same link is a replay rather than a second pair of nodes.

`document_etag` is the quoted SHA-256 of the serialized text. `serialize`, `collapse`, `supersede`, `retract`, and `add_record` take `if_match` and `if_none_match`. A stale `If-Match` is a 409 conflict and does not write. An `If-None-Match` that hits the current tag is a 412 and does not write. `If-Match` here is reported as a conflict (409) so a desk can tell a lost update from a malformed request; RFC 9110 would use 412 for both.

Parse errors, gate refusals, conflicts, and validation failures share one problem object: `type`, `title`, `status`, `detail`, and `instance`, plus `span` when the failure sits on a source offset, plus `schema_version`. The CLI flag is `--format problem+json` (or `json` for a versioned envelope). `validate --format problem+json` prints that object and exits 1 when the gate reported an error.

## 9. What was run

`python3 -m unittest pdl.tests.test_pdl_v1`: 35 tests, all passing.

`harness/ledger-ids lint`: 208 distinct ids, 0 problems (this file's id is the new one).

`harness/pin-check` (no `--copy`): 1 E0 pin, 3 Ek headers, 0 failing. The three Ek hashes stay OPEN, as they did before this proposal.

The unit tests cover:

* tokenization of `+0.5`, comments, `<not-computed>`, a 64-hex pin, and `\"` inside a quote;
* byte-identical round trip of every `.pdl` file under `e0/` and `layers/`, and the same after every statement is marked dirty;
* the real Ek term lists (rd 3, pnp 10, council 3, including `COMMIT gravity@e887d8b`), the o1 file (4 links, 3 readings, 1 PIQ), and the ref file (6 readings);
* `validate` on those files: no errors; rd Ek is `def: open` and hash-open; the pin's G0 citation verifies;
* an edit to one reading, and an added `[P]` witness, with the surrounding bytes and the `[A]` quotes unchanged, then parsed again;
* the gate failures above, including that a `SAY` whose text talks about flipping a sign does not flip one;
* a refused `[R]` collapse (the document stays clean), a `+` collapse that stamps `EMBEDDING DEF_OPEN`, a second collapse refused, and a `-` collapse that holds a `GIVEN` link without changing its written `+`;
* label collision versus `OVERRIDES`, and a G0 record that does not match its own hash;
* compact `+0.9 glass brittleness` and infix `glass ? tasty`, and expansion that leaves a neighbouring `[A]` reading in place;
* HTML export and import of `o1-lclb036.pdl` and `layers/rd/ek.pdl`;
* the CLI: `parse`, `validate`, `roundtrip`, `to-html`, `from-html`, including a versioned JSON envelope and `--format problem+json`;
* supersede and retract, which keep `[A]` bytes and refuse a second copy of the same transition;
* a refused hard-delete of a `PIQ`;
* collapse idempotency (one `LINK` and one `ANSWER` on retry; 409 when the same key is reused with another magnitude);
* ETag stability, a stale `If-Match` that does not write, and `If-None-Match` 412;
* HTML `data-pdl-version="1"`, and a 400 problem for version `2`.

## 10. What this does not do

* It does not vendor OEWN, and it does not resolve a surface label against WordNet unless the caller passes a map.
* It does not hash an Ek block, and it does not fetch a PMID to check quote bytes.
* It does not migrate `links.jsonl` or any legacy tag.
* It does not add a `NOTEBOOK` or `PAGE` statement. Those words stay `DEF NOT_WRITTEN` in the v0 text.
* It does not run `odp mint`, and it does not edit a desk.

Offered to the desks: take it, change it, or decline it.
