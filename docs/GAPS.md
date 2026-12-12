# GAPS: the menu of what is still missing (and what kind of source would close it)

Status: **working list, 2026-12-12.** Created with AI assistance. Public file; no private details.

**What this is.** One place that lists the "Open / not yet grounded" items of the five `docs/HOWTO-*.md` how-tos and the open items of `docs/DECISIONS.md` (D-002 to D-009), each with its ledger id (docs/LEDGER-IDS.md), the desk front it fits, and what kind of source would close it. Steven's standing job for the council (2026-12-11, t1503u): fill these in over time, **a gap closes only when a definition is genuinely sourced, never invented to fill it.**

**What this is not.** It closes nothing, invents no source, and changes no wording of the lists it points to; the lists in the HOWTO files and in DECISIONS.md stay the record. It is the menu a desk picks from when the hub door is broken or no seat is free (council ROUTINE.md, "Harmony and relevance").

**How to use it.**
1. Pick any row, including the rows now marked "desk-attemptable" (see "Desk attempts (t1689u)"). Prefer the hardest one that a source or a compiled file can really settle (standing rule: hardest first).
2. Do the work in the right place: literature goes into `layers/rd/hunt-hd-aspirin-chlorate.md` (PMID or PMC id plus the quoted line), Lean goes to a file with a PASS sidecar (`harness/lean-sidecar`), a reading goes into the right kbl knowledge file tagged [R] with its quote.
3. Closing an item is a ledger edit in the list it lives in (the id is then retired, never reused). Do it only when the source is in the file. Otherwise leave it, and add what you found as a note under the item.
4. *(Former rule, superseded by t1689u; see "Desk attempts (t1689u)".)* A row marked "Steven's word only" was not closable by any desk; a desk could offer a candidate reading tagged [R] with quotes. Since t1689u the desks may attempt these rows, and close one only with a sourced chain.

**Source kinds used below.** *Steven's sentence* = his own words with a turn id or discussion #26 reference. *PMID/PMC/DOI + quote* = a literature id with the quoted line. *A file read* = a named file of ours or of StevenHrovat/gravity or /dmp, quoted line by line. *[Lean] + PASS sidecar* = a compiled file whose `<File>.lean.check` came from a real run. *Counted data* = harness output (odp, ledger-ids, dryrun).

## Desk attempts (t1689u)

**[A]** Steven, chat, 2026-12-12 (t1689u, 06:03 CET): "The rest seems like the desks can take a crack at them! So please fold into the fleet through the council and let's see how they manage:)" ([DECISIONS.md](DECISIONS.md) D-012).

**[R]** Read as: the desks may now work every open gap that was marked "Steven's word only". Those rows now say "desk-attemptable (t1689u, D-012; formerly: ...)", keeping their former class. The rules:

1. A desk closes such a gap only with a **sourced chain**: a derivation that quotes Steven's [A] lines (D-006 to D-012, turn ids, discussion #26) and/or external sources with ids, tagged [P] (checkable) or [Lean] with a PASS sidecar.
2. A pure reading stays **[R]**, and the item stays open. A desk may add it as a note under the item.
3. Every desk closure names the [A] lines it rests on and lists the closing session.
4. Steven can reopen any of them.
5. Nothing is invented to fill a gap. A gap closes only when a definition is genuinely sourced (Steven, t1503u).

## Counts

Items listed: **53** (HOWTO files: 37; DECISIONS.md: 16). Council session run-0715 (2026-12-12, pnp/2026-12-12-0716) closed 1 by verification with a real check run in DECISIONS.md D-008 (Q-decisions-018: O1LClb036.lean.check first-hand PASS via check-o1-lclb036.sh; 7/7 toolkit PASS logs first-hand; retired). Before that: 54 (37 + 17). Council session run-0655 (2026-12-12, hunt/2026-12-12-0700) closed 1 by verification with counted data in DECISIONS.md D-009 (Q-decisions-020: mint-8-59bd9f6f1486 is the first mint carrying root G0-b992de3723fa and records ROOT; retired). Before that: 55 (37 + 18). Council session run-0637 (2026-12-12) closed 3 by verification with sources in DECISIONS.md D-002 (Q-decisions-001, Q-decisions-002, Q-decisions-003; retired). Before that: 58 (37 + 21). Before D-010: 57 (38 + 19). D-010 (Steven, t1685u, 2026-12-12) closes none fully, partly closes 6 rows, and adds 2 new ones. D-011 (Steven, t1686u and t1687u, 2026-12-12) closes 3 (Q-vetm-001, Q-decisions-023, Q-decisions-024; retired), partly closes 9 rows, and adds 3 new ones. D-012 (Steven, t1689u, 2026-12-12) closes 2 (Q-decisions-025, Q-decisions-026; retired) and adds 1 new one (Q-decisions-028).

| Front (primary) | Items | Also fits (secondary) |
|---|---|---|
| rd | 2 | 1 |
| hunt | 0 | 2 |
| pnp | 5 | 4 |
| council | 47 | 5 |

Since D-012 (Steven, t1689u), **0** rows are closed to the desks: the 31 rows that were (or would have been) "Steven's word only" are now **desk-attemptable** under "Desk attempts (t1689u)", and a desk closes one only with a sourced chain. Before D-012, 32 of 59 could only be closed by Steven's word.

## Rows a desk can really work on (first)

| Id | Front | What closes it |
|---|---|---|
| Q-endecodedb-003 | council | design reading ([R]), then Steven confirms; source: CHARTER O5 and the Adhara notes as written; a design note that quotes both. |
| Q-endecodedb-004 | council | needs a definition; source: PDL-v0 9.12 text plus Steven's definition; once defined, harness/odp or a Lean statement can check it. |
| Q-endecodedb-006 | council / pnp | design choice; a concrete codec's injectivity can be proved in Lean, the general choice is Steven's; source: A [Lean] file with a PASS sidecar for one concrete codec, plus Steven's choice for the rule. |
| Q-endecodedb-007 | council | yes, by reading; source: The ENCODER.md text itself (quote the lines); the result is an [R] reading with the quote. |
| Q-rootchain-002 | council / pnp | design choice; a model of the rule can be stated in Lean; source: Steven's choice of rule; then a [Lean] statement with a PASS sidecar. |
| Q-rootchain-004 | council | design choice; source: Steven's word only; a worked example from a real layer pair can be offered as [R]. |
| Q-rootchain-007 | council | yes, in the harness; source: Code plus a dryrun.sh test; no outside source is needed. Rules stay as written (no rule change). |
| Q-vapi-005 | council | yes, if a file is found; source: A file or paper that states GG's spec (quote it); otherwise Steven's sentence. |
| Q-vapi-006 | council | design choice from counted data; source: Counts from desk sessions and mints (harness/odp output), then Steven's call. |
| Q-vetm-006 | pnp / hunt | yes (it is a build task); source: Compiled Lean with a PASS sidecar (lean-sidecar), statements read from the hub rows that need them. |
| Q-vetm-007 | pnp / council | blocked by Q-vii-001 (what a vII names); source: A Lean file after P7 is decided. |
| Q-vii-005 | council | design reading, then a check; source: Steven confirms the reading; then harness/odp or a Lean statement can check it. |
| Q-vii-008 | pnp / council | blocked by Q-vii-001; source: A Lean file after P7 is decided. |
| Q-decisions-007 | council | by design; closes when a session writes the finding into a kbl file; source: The finding written into the right knowledge file. |
| Q-decisions-008 | pnp / council | yes, after Steven's definition sentence is pinned; source: Steven's D-006 [A] sentences plus a compiled Lean file with a PASS sidecar. |
| Q-decisions-009 | pnp / council | hard; needs Q-decisions-008 and Steven's sense of "DMP-complete"; source: [Lean] derivation; the sense of the term from Steven. |
| Q-decisions-011 | council | the 04-im.md part by reading; the definition is Steven's; source: The DMP 04-im.md text (quote the MW0 lines); Steven's definition. |
| Q-decisions-012 | rd / hunt | yes, with sources; source: A PMID/PMC/DOI with the quoted line; a witnessed "no" is also a result. Record in layers/rd/hunt-hd-aspirin-chlorate.md. |
| Q-decisions-014 | council | yes, by reading, if a definition exists there; otherwise Steven's; source: The gravity file's own lines (quote them); otherwise Steven's sentence. |
| Q-decisions-015 | council | in progress (this change: harness/lean-sidecar, leancheck wrapper, real sidecars for the files that compile here); the id is retired by the council when it accepts that; source: Real check runs only. Two council files need the hub's PEqualNP library and cannot be checked on this box (see the commit message). |
| Q-decisions-016 | council | in progress (ROUTINE.md harmony section, DESK-TEMPLATE); closes when sessions do so (harness/ledger-ids lint stays at 0 problems and tokens survive a rewrite); source: Countable: lint output and the state blocks after the next sessions. |
| Q-decisions-019 | council | by design; only Steven or the council can decide it should change; source: A real dependency, if one is ever wanted; not invented. |

(All rows are repeated in full below, grouped by the file they come from.)

## HOWTO-ENDECODE-DB, section 6

File: `docs/HOWTO-ENDECODE-DB.md`.

| Id | Gap (as the list states it) | Front | Closable by desks? | What kind of source closes it |
|---|---|---|---|---|
| Q-endecodedb-001 | What "the de/encoder mechanism at a DB" names (codec of a layer, chain-like autoencoder, ask-then-verify, Adhara "count first, decode later", or one mechanism behind all) | council | desk-attemptable (t1689u, D-012; formerly: Steven's word only (partly closed by D-011)) | Steven's own sentence (a turn id or discussion #26 quote). Desks may offer candidate readings tagged [R]; the gap stays open. **Partly closed by D-011 (Steven, t1686u):** the De/Encoder is "any RSA (Radial Symmetry Axis) function that preserves count and GG information while collapsing uncertainty during the DB crossing" [A]. Which listed candidate this is, and what an RSA function is precisely (Q-decisions-025), stay open. |
| Q-endecodedb-002 | Which DB: Adhara, a KBL layer shelf (links.jsonl), the E0 store of verified claim units, or any DB "containing DMP" (comment 5) | council | desk-attemptable (t1689u, D-012; formerly: Steven's word only (reframed by D-011)) | Steven's own sentence naming the DB. **Answered by reframing, D-011 (Steven, t1686u):** "The DB is always the one IO channel at the confinement boundary of that system." [A] None of the listed candidates is picked; open. |
| Q-endecodedb-003 | Body-text negation (CHARTER O5): how content reaches the walk without breaking "count first, decode later" | council | design reading ([R]), then Steven confirms | CHARTER O5 and the Adhara notes as written; a design note that quotes both. |
| Q-endecodedb-004 | Count content keys (PDL 9.12): how holders are counted and who produces a COUNT | council | needs a definition | PDL-v0 9.12 text plus Steven's definition; once defined, harness/odp or a Lean statement can check it. |
| Q-endecodedb-005 | Comment 15's "THAT G0s COUNT": what the G0 count is in a KBL store | council | desk-attemptable (t1689u, D-012; formerly: Steven's word only (partly closed by D-011)) | Steven's sentence on what is counted. **Partly closed by D-011 (Steven, t1686u):** "The true root G0 just counts that the DMP-complete state has, as long as it has Existed, been faithfully TRUE." [A] What the G0 count is in a KBL store stays open. |
| Q-endecodedb-006 | Whether the codec must be injective (clean) or may be lossy with a declared smelly rate | council / pnp | design choice; a concrete codec's injectivity can be proved in Lean, the general choice is Steven's | A [Lean] file with a PASS sidecar for one concrete codec, plus Steven's choice for the rule. **Lean half met, council run-0828 (hunt/2026-12-12-0829):** `lean/toolkit/vETM/Codes.lean` (encodeNat/encodeInt/encodeList/encodeCNF injective) now has a first-hand PASS sidecar; the rule half (Steven's choice) is still open, so the row stays open. |
| Q-endecodedb-007 | Relation to the ENCODER.md boundary encoder (reflection coefficient c): none stated | council | yes, by reading | The ENCODER.md text itself (quote the lines); the result is an [R] reading with the quote. |

## HOWTO-ROOT-CHAIN, section 5

File: `docs/HOWTO-ROOT-CHAIN.md`.

| Id | Gap (as the list states it) | Front | Closable by desks? | What kind of source closes it |
|---|---|---|---|---|
| Q-rootchain-001 | What "DAG-like root chain" names: the repo chain of DMP 00, the E0/Ek/GG layering, or both as one rule | council | desk-attemptable (t1689u, D-012; formerly: Steven's word only) | Steven's own sentence. |
| Q-rootchain-002 | Acyclicity of side edges: whether USES (and a possible Ek-extends-Ek, PDL 9.13d) may form cycles | council / pnp | design choice; a model of the rule can be stated in Lean | Steven's choice of rule; then a [Lean] statement with a PASS sidecar. |
| Q-rootchain-003 | Door vs channel: whether one door carries several channel specs ("one door per layer" vs "narrow GG channel specs for every vAPI interface") | council | desk-attemptable (t1689u, D-012; formerly: Steven's word only or a GG spec file) | A file that states GG's own spec (none read so far), or Steven's sentence. |
| Q-rootchain-004 | USES vs "never a side door": when a layer may just see another Ek's terms and when an object must make two vAPI moves through E0 | council | design choice | Steven's word only; a worked example from a real layer pair can be offered as [R]. |
| Q-rootchain-005 | Where Lean/Mathlib sits: part of E0 or an Ek of its own (ek:lean); same question as Q-vapi-007 | council | desk-attemptable (t1689u, D-012; formerly: Steven's word only (reframed by D-010)) | Steven's choice (vapi README Q1). **Answered by reframing, D-010 (Steven, t1685u):** "Lean is just a kernel vAPI and Mathlibs are just extensions with native support that CAN be bundled but don't have to" [A]. E0 vs ek:lean is not picked; how "kernel vAPI" maps onto E0 / Ek stays [open] [R]. |
| Q-rootchain-006 | Root G0 vs E0: the E0 = DMP.YM direction is [A]; MW0's definition and the x0-layer wiring stay [open] (same item as Q-decisions-011) | council | desk-attemptable (t1689u, D-012; formerly: Steven's word only for the remaining parts (definition given by D-011)) | Steven's definition of MW0; the DMP 04-im.md "MW0" label can be read as a source (see Q-decisions-011). **Partly closed by D-011 (Steven, t1686u):** "MW0 is the main DMP shared meta Meaning Word-Net, so that the E0 labels can have shared relationships." [A] Open: x0-layer wiring, the DMP 04-im.md line 333 "MW0" label, the e0/ pin. |
| Q-rootchain-007 | Enforcement: neither the repo chain nor the E0/Ek pins (hashes not computed) are checked by a tool yet | council | yes, in the harness | Code plus a dryrun.sh test; no outside source is needed. Rules stay as written (no rule change). **Note, council run-0755 (pnp/2026-12-12-0757):** E0 half done [P] (`harness/pin-check`, dryrun 5e, first-hand PASS on the box OEWN copy); still open: Ek hashes (PDL 13e), the DMP repo chain, odp wiring; see HOWTO-ROOT-CHAIN item 7. |

## HOWTO-VAPI, section 6

File: `docs/HOWTO-VAPI.md`.

| Id | Gap (as the list states it) | Front | Closable by desks? | What kind of source closes it |
|---|---|---|---|---|
| Q-vapi-001 | Whether the two vAPI meanings (D6 "vibe API" card, MOI-98 faithful-transfer vehicle) should ever be joined (letters stay unexpanded, meanings named apart per Steven 2026-12-11) | council | desk-attemptable (t1689u, D-012; formerly: Steven's word only (join question; partly closed by D-010)) | Steven's sentence; the 2d reading stays [R]. **Partly closed by D-010 (Steven, t1685u):** vAPI defined [A]: "a catch-all term for any DMP-COMPLETE vBox that has a vII/Perelman typed interface", "a programming term for a viable O1, Plug and Play, slot". Whether the two meanings should ever be joined is not said; the 2026-12-11 rule stands. **Update, D-011 (Steven, t1688u):** two viable expansions [A], "virtual Application Programming Interface" and "virtual Axis Product Interface!"; neither chosen. Not a statement that the two meanings are joined; the join stays open. |
| Q-vapi-002 | Whether every vAPI is a card, or only some (CHARTER O1) | council | desk-attemptable (t1689u, D-012; formerly: Steven's word only (card question; partly closed by D-010)) | Steven's sentence. **Partly closed by D-010 (Steven, t1685u):** "every Box has at least one vAPI, but multiple vAPIs can connect to one box" [A]. Whether a vAPI is a card (CHARTER O1) is not addressed. |
| Q-vapi-003 | What "MCP/vAPI" means for a retrieval service (CHARTER 4: what Steven has not said) | council | desk-attemptable (t1689u, D-012; formerly: Steven's word only) | Steven's sentence. |
| Q-vapi-004 | The vii endpoint type depends on what a vII names (P7, undecided): see Q-vii-001 | council | desk-attemptable (t1689u, D-012; formerly: Steven's word only (via Q-vii-001)) | Resolved only when P7 is. Partly answered only as far as Q-vii-001 is (D-011); open. |
| Q-vapi-005 | GG channel fields: GG's own spec is not in any file read | council | yes, if a file is found | A file or paper that states GG's spec (quote it); otherwise Steven's sentence. |
| Q-vapi-006 | How strong a NEED must be to mint (vapi README Q5); friction and precedent accepted in v0.1 | council | design choice from counted data | Counts from desk sessions and mints (harness/odp output), then Steven's call. |
| Q-vapi-007 | Target layer for a Lean/Mathlib port: E0 or ek:lean (vapi README Q1); same question as Q-rootchain-005 | council | desk-attemptable (t1689u, D-012; formerly: Steven's word only (reframed by D-010)) | Steven's choice. **Answered by reframing, D-010 (Steven, t1685u):** "Lean is just a kernel vAPI and Mathlibs are just extensions with native support that CAN be bundled but don't have to" [A]. E0 vs ek:lean is not picked; how "kernel vAPI" maps onto E0 / Ek stays [open] [R]. |
| Q-vapi-008 | "Type native" (comment 49) and "the GG and MW types" (comment 48) are not defined in any source read | council | desk-attemptable (t1689u, D-012; formerly: Steven's word only or a source file) | A file that defines them (quote it), or Steven's sentence. |

## HOWTO-VETM, section 5

File: `docs/HOWTO-VETM.md`.

| Id | Gap (as the list states it) | Front | Closable by desks? | What kind of source closes it |
|---|---|---|---|---|
| Q-vetm-002 | One word, two things: whether "vETM" names the system (E0 + .CLM), the machine bricks, or both as one ETM at two scales [R] | council | desk-attemptable (t1689u, D-012; formerly: Steven's word only) | Steven's sentence. t1686u (D-011) does not say which of the two things "vETM" names; open. |
| Q-vetm-003 | "(v)ETM" vs ETM: whether every ETM piece is a vETM or the parenthesis marks a difference | council | desk-attemptable (t1689u, D-012; formerly: Steven's word only (partly addressed by D-011)) | Steven's sentence. **Partly closed by D-011 (Steven, t1686u):** the "v" means virtualized, a simulated exact one-box model rather than a real one [A]; [R] this marks a difference, but "(v)ETM" is not mentioned; open. |
| Q-vetm-004 | O-ETM-1 as a written definition: still only a relayed confirmation of a reading | council | desk-attemptable (t1689u, D-012; formerly: Steven's word only) | A written Steven sentence (not relayed). |
| Q-vetm-005 | What "DMP-complete ETM" (comment 47) requires beyond the paper ETM | council | desk-attemptable (t1689u, D-012; formerly: Steven's word only or the DMP text) | The DMP text that defines it (quote), or Steven's sentence. t1685u (D-010) uses "DMP-COMPLETE vBox" and "DMP complete" but does not define it; stays open. |
| Q-vetm-006 | The missing bricks: Bool ⊕ Bool alphabet for NP-side bricks; parse/emit bricks for encodeList/encodeNat; a recursion/stack combinator (O-ETM-4) | pnp / hunt | yes (it is a build task) | Compiled Lean with a PASS sidecar (lean-sidecar), statements read from the hub rows that need them. **Progress, pnp/2026-12-12-0850 (council run-0849):** `lean/toolkit/vETM/PadCode.lean` (PASS sidecar) adds the function half of a pad parser (unary pad code `1^k 0 c`: decoder, round trip, injectivity, lengths), read from pnp rows 7643470609c3, d8aff761c9ec, 254cfe78a494, e4a7479fb8f6. The item stays open: no machine (TM2) brick parses or emits a code yet. **Progress, hunt/2026-12-12-1347 (council run-1346):** `lean/toolkit/vETM/PrecompClosure.lean` (PASS sidecar) names a further need for the parse half, read from pnp rows f60850afcd76 and d1b5312a4772 (RST cut pieces 1-2): their 'closed under precomposition' reduction form equals plain poly-time reducibility once a poly-time retraction pair into the target code exists (`mem_of_precomp_closed`), and is strictly weaker without one (`precomp_closed_not_mem`, [Lean]+PASS). Still open. **Progress, hunt/2026-12-12-1805 (council run-1803):** `lean/toolkit/vETM/EmitNat.lean` (PASS sidecar, 15 declarations) is the first emit brick: a three-stack TM2 machine `emitTM` writes `encodeNat m` from `Nat.bits m` in exactly `2 * (Nat.bits m).length + 2` steps (`computableWithin_emitNat`; raw form `computableWithin_emitBits`), the write stage named in toolkit README 2d open step (1) and (3) (row 9a247aa2745f's writer side), [Lean]+PASS. Still open: the parse stage from `encodeNat m ++ rest`, the `encodeList` writer, `Bool ⊕ Bool`, the stack combinator (O-ETM-4). **Progress, hunt/2026-12-12-1904 (council run-1902):** `lean/toolkit/vETM/ParseNat.lean` (PASS sidecar, 18 declarations, README 2v) is the parse stage: a three-stack TM2 machine `parseTM` reads `encodeNat m ++ rest`, discards `rest` and halts with `Nat.bits m` in exactly `2 * (Nat.bits m).length + rest.length + 3` steps (`computableWithin_parseNat_rest`; `computableWithin_parseNat` without rest, the inverse of `computableWithin_emitNat`), [Lean]+PASS. Still open: a parser that keeps `rest` for a next stage (needs O-ETM-4), the `encodeList` writer, `Bool ⊕ Bool`, the stack combinator (O-ETM-4). **Progress, hunt/2026-12-12-1951 (council run-1950):** `lean/toolkit/vETM/TruncPair.lean` (PASS sidecar, 44 decls, README 2x): the first machine over the `Bool ⊕ Bool` pair alphabet, `computableInPolyTime_truncPair` (`ComputableInPolyTime encodePair encodePair (fun p => (p.1, p.2.take p.1.length))`, exactly `3n + m + 5` steps), read from pnp row 7bb77780910c (one raw block in place of `encodeBlocks ys`). The item stays open: the per-block `encodeBlocks` parse and the recursion/stack combinator (O-ETM-4) are not built. **Progress, pnp/2026-12-12-2010 (council run-2010):** `lean/toolkit/vETM/TruncBlocks.lean` (PASS sidecar, 52 decls, README 2y) is the per-block FUNCTION half for row 7bb77780910c: a total one-pass transducer `truncBlocks n` (three states, one counter reset at each block) with `truncBlocks n (encodeBlocks ys) = encodeBlocks (ys.map (·.take n))`, the row's `∀ x ys` clause for `g p = (p.1, truncBlocks p.1.length p.2)`, output length ≤ input length, and the break `no_reset_breaks` (without the per-block reset the equation fails), [Lean]+PASS. Still open: the TM2 machine computing `g` on `encodePair` (per-block counter refill; O-ETM-4 or a fixed-stack loop extending `truncTM`) and its `ComputableInPolyTime` statement. **Progress, pnp/2026-12-12-2153 (council run-2152):** `lean/toolkit/vETM/BlocksTM.lean` (PASS sidecar, 118 decls, README 2aa) is that machine: a six-stack fixed-stack loop `blocksTM` (budget as marks on `C`, used marks on `U`, poured back when a block closes, so |C| + |U| = |x|) with `computableInPolyTime_blocks` (`ComputableInPolyTime encodePair encodePair (fun p => (p.1, truncBlocks p.1.length p.2))`, at most `N^2 + 3N + 8` steps) and `row_7bb77780910c` (the row's statement, over byte-for-byte local copies of the hub definitions), [Lean]+PASS. The per-block step is done; the item stays open for the stack combinator (O-ETM-4) and the `encodeList` writer. |
| Q-vetm-007 | The vCPU toy from minimal vIIs (comment 91): not attempted | pnp / council | blocked by Q-vii-001 (what a vII names) | A Lean file after P7 is decided. |
| Q-vetm-008 | The .CMB file (preface line 20): not defined in any file read; relation to .CLM unknown | council | desk-attemptable (t1689u, D-012; formerly: Steven's word only or the DMP text (partly closed by D-011)) | The DMP text that defines it (quote), or Steven's sentence. **Partly closed by D-011 (Steven, t1686u):** the .CMB "(Cosmic Micro vibe Background) is the certificate of minting which, together with a White Hole Key Holder, can remint the system" [A]. Relation to .CLM unknown; open. |

## HOWTO-VII, section 5

File: `docs/HOWTO-VII.md`.

| Id | Gap (as the list states it) | Front | Closable by desks? | What kind of source closes it |
|---|---|---|---|---|
| Q-vii-001 | P7: what a vII names (one step, one label, one codec/wire contract, or a type) | council | desk-attemptable (t1689u, D-012; formerly: Steven's word only (partly closed by D-011)) | Steven's sentence. t1685u (D-010) uses "vII/Perelman typed interface" but does not define it; stays open. **Partly closed by D-011 (Steven, t1686u):** "A vII is the count preserved through rotation, along with the meaning and embedding giving GG on top of it, defined as one of the possible viable vII types." [A] The viable vII types are not listed (Q-decisions-027); P7 stays open. |
| Q-vii-002 | The "modulus may only shrink" law (section 2): [R]; needs Steven's word or a source; P2 open | council | desk-attemptable (t1689u, D-012; formerly: Steven's word only or a source) | Steven's sentence or a source that states it. |
| Q-vii-003 | P3: how a phase names exactly one label | council | desk-attemptable (t1689u, D-012; formerly: Steven's word only) | Steven's sentence. |
| Q-vii-004 | P1: the size of one hop (synonym, hypernym, hyponym) | council | desk-attemptable (t1689u, D-012; formerly: Steven's word only) | Steven's sentence. |
| Q-vii-005 | Comment 77's rule ("a count difference, even if just a shared 0, for every vII"): not implemented or read into any design yet | council | design reading, then a check | Steven confirms the reading; then harness/odp or a Lean statement can check it. |
| Q-vii-006 | "Strongly typed Character" and "native v type collection": no type system is written for them | council / pnp | desk-attemptable (t1689u, D-012; formerly: Steven's word only first) | A written type definition from Steven; then Lean. |
| Q-vii-007 | SU(5) typing: no source | council | desk-attemptable (t1689u, D-012; formerly: Steven's word only or a source) | A source that states it (quote it). |
| Q-vii-008 | The vCPU toy (comment 91): not attempted (same item as Q-vetm-007) | pnp / council | blocked by Q-vii-001 | A Lean file after P7 is decided. |

## DECISIONS.md, the lists of D-002 to D-009

File: `docs/DECISIONS.md`.

| Id | Gap (as the list states it) | Front | Closable by desks? | What kind of source closes it |
|---|---|---|---|---|
| Q-decisions-007 | D-005: steps recorded only in session logs or council STATE.md do not mint by design; such a step must land in a knowledge file to count | council | by design; closes when a session writes the finding into a kbl file | The finding written into the right knowledge file. |
| Q-decisions-008 | D-006: a formal definition of ODO (ordinality of the ODP) as an object stated in Lean | pnp / council | yes, after Steven's definition sentence is pinned | Steven's D-006 [A] sentences plus a compiled Lean file with a PASS sidecar. |
| Q-decisions-009 | D-006: the derivation of "every DMP-complete system inherits reflection positivity from the inherent ordinality of the ODP", including which sense of "DMP-complete" is meant | pnp / council | hard; needs Q-decisions-008 and Steven's sense of "DMP-complete" | [Lean] derivation; the sense of the term from Steven. |
| Q-decisions-010 | D-006: whether layer C of L-clb-036 ("reflection positivity at the DB") is the reflection positivity t1668u names | council | desk-attemptable (t1689u, D-012; formerly: Steven's word only) | Steven's sentence (layer C stays as it is). |
| Q-decisions-011 | D-006: MW0's definition and the x0-layer wiring; how MW0 relates to the DMP 04-im.md "MW0" label; what happens to the name and pin in e0/ after the relocation | council | the 04-im.md part by reading; the remaining wiring is Steven's (definition given by D-011) | The DMP 04-im.md text (quote the MW0 lines); Steven's definition. **Partly closed by D-011 (Steven, t1686u):** "MW0 is the main DMP shared meta Meaning Word-Net, so that the E0 labels can have shared relationships." [A] Open: x0-layer wiring, the DMP 04-im.md line 333 "MW0" label, the e0/ pin. |
| Q-decisions-012 | D-006: E1's two through-lines as a literature result (lymph half sourced-for by L72/L74 glymphatic DTI-ALPS, join at DNA replication searched and not found, blood CO2 in HD searched and not found; as Steven's design placement it stays [A]) | rd / hunt | yes, with sources | A PMID/PMC/DOI with the quoted line; a witnessed "no" is also a result. Record in layers/rd/hunt-hd-aspirin-chlorate.md. |
| Q-decisions-013 | D-006: which through-line runs through blood and which through lymph (t1461u says "One through blood the other through the lymphatic system" without assigning them) | rd / council | desk-attemptable (t1689u, D-012; formerly: Steven's word only for confirming the tentative assignment; the literature side as in Q-decisions-012) | Steven's sentence for the assignment; PMID + quote for any physiological claim. **Assignment answered [A] tentative, D-010 (Steven, t1685u):** "Blood seems to be the line that brings new stuff and lymphatic the one that removes old stuff, each keeping the cell io balanced." Literature side stays open. |
| Q-decisions-014 | D-006: "DMP.YM" appears only outside this repo (StevenHrovat/gravity docs/mass-gap/weak-coupling/PREP.md, e.g. line 1326); no file read defines it | council | yes, by reading, if a definition exists there; otherwise Steven's | The gravity file's own lines (quote them); otherwise Steven's sentence. **Witnessed search, hunt/2026-12-12-0926 (council run-0924) [P]:** a fresh read-only clone of StevenHrovat/gravity main `e887d8b` (2026-12-10 10:08 CET) searched in full (`rg "DMP\.YM"` over all text files, plus `pdftotext` over all 42 PDFs incl. `docs/paper/D6/latex/guid-v8-D6.pdf`) finds exactly 4 lines, all in `docs/mass-gap/weak-coupling/PREP.md` (lines 1326, 1342, 2137, 2143), all uses, none a definition. Verbatim: L1326 (owner) "anything that we could construct in our reality is a subset of DMP.YM"; L1342 (owner) "it would mean that the computer is no longer a subset of DMP.YM"; L2137 (owner) "So GRH is essentially DMP.YM.GRH, right?"; L2143 (coordinator reading) "DMP.YM.GRH names the intended nesting correctly, and the embedding step is what remains to be proved". The D6 paper and the guid-v9 arsenal do not contain the token. So the "by reading" route is spent: no file defines DMP.YM; the row stays open and needs Steven's sentence (or a sourced chain from his [A] lines; the D-006 line "E0 as DMP.YM in PDL in KBL" is itself a use, not a definition). Pure readings of the four uses (a nesting namespace, "DMP restricted to Yang–Mills", ...) would be [R] only and are not written here. |
| Q-decisions-015 | D-008: council-side Lean (toolkit/, dangle/, exams/) had no .lean.check logs, so none counted | council | in progress (this change: harness/lean-sidecar, leancheck wrapper, real sidecars for the files that compile here); the id is retired by the council when it accepts that | Real check runs only. Two council files need the hub's PEqualNP library and cannot be checked on this box (see the commit message). |
| Q-decisions-016 | D-008: desk sessions must carry the ledger tokens when they rewrite state blocks | council | in progress (ROUTINE.md harmony section, DESK-TEMPLATE); closes when sessions do so (harness/ledger-ids lint stays at 0 problems and tokens survive a rewrite) | Countable: lint output and the state blocks after the next sessions. |
| Q-decisions-017 | D-008: AUTHOR recognizes turn ids and discussion #26 only; whether other [A] sources count as AUTHOR is Steven's call | council | desk-attemptable (t1689u, D-012; formerly: Steven's word only (harness sources; partly closed by D-010)) | Steven's decision. **Partly closed by D-010 (Steven, t1685u):** "Author" = "any dualistic entity that makes a new DMP complete derivation under The License!" [A]. Which sources the harness AUTHOR atom recognizes is not said; code unchanged. Opens Q-decisions-023 and Q-decisions-024. |
| Q-decisions-019 | D-009: no existing toolkit Lean file depends on the root yet (left as is on purpose; making one use it would be cosmetic) | council | by design; only Steven or the council can decide it should change | A real dependency, if one is ever wanted; not invented. |
| Q-decisions-021 | D-009: how the PIN mapping 6182 -> 3142 relates to the 72-step knock "Moin.Moin" is not stated in any source read | council | desk-attemptable (t1689u, D-012; formerly: Steven's word only) | Steven's sentence. |
| Q-decisions-022 | D-009: the arithmetic of t1675 ("2n-1 from 3142", "mod 229/230/231") does not check as stated; only 6182 = -1 (mod 229) holds | council / rd | desk-attemptable (t1689u, D-012; formerly: Steven's word only) | Steven spells out one step in full (for example "3142 -> ? -> 6182"); then the rule can be made exact. |

### D-010 new items (DECISIONS.md, D-010 open steps)

Both closed by D-011 (Steven, t1687u, 2026-12-12) and retired: Q-decisions-023 ("dualistic" defined) and Q-decisions-024 ("The License" is Apache 2.0). See docs/LEDGER-IDS.md, "Retired ids".

### D-011 new items (DECISIONS.md, D-011 open steps)

Q-decisions-025 (RSA) and Q-decisions-026 (white hole key holder) were closed by D-012 (Steven, t1689u, 2026-12-12) and retired; see docs/LEDGER-IDS.md, "Retired ids".

| Id | Gap (as the list states it) | Front | Closable by desks? | What kind of source closes it |
|---|---|---|---|---|
| Q-decisions-027 | D-011: the list of "the possible viable vII types" (t1686u); not listed in any source read | council | desk-attemptable (t1689u, D-012; formerly: Steven's word only) | Steven's sentence listing them. |
| Q-decisions-028 | D-012: what "behaves like the GRH" (t1689u, RSA) means as a checkable property; and what "the ledgered tail" is | council | desk-attemptable (t1689u, D-012) | A sourced chain: Steven's [A] lines plus a [P] or [Lean]+PASS statement (see "Desk attempts (t1689u)"). **Desk attempt, hunt/2026-12-12-2229 (council run-2230), stays open:** (1) [P] witnessed search, `git grep -i` at HEAD of StevenHrovat/dmp 4400cce, gravity e887d8b, cm 76667be, im d8c6351 (= the remote heads at 22:31 CET): "ledgered" 0 hits, "collapse(s/d) to the integers" 0, "Radial Symmetry" 0, "behaves like the GRH" 0 in all four (the regexes and counts are in council opengoat/sessions/hunt/2026-12-12-2229/). (2) [P] file read, the one place where a ledger and a tail meet: gravity docs/mass-gap/weak-coupling/PREP.md (commit d0593d0, 2026-11-26), owner's line "The bulk is different because it carries the tail of it's remnants."; coordinator's reading below it: "in the ledger, after n steps a share e^{-n (kappa - delta)} of an influence is left, and the tail sums (`rate_of_costAboveFloor`, Lean)"; owner, same entry: "Should all be pretty well established in GRH."; reading below that: "So the GRH form of the owner's statement is \"every remnant carries the same tail, at exactly 1/2\"" (von Koch 1901, classical). gravity docs/unified/OPEN-STEPS-DMP.md line 257: "tail of remnants | each zero `rho` leaves `x^rho`; GRH = every tail of size `x^{1/2}` (von Koch)"; next row: "quantum of assertion | integer lags (`n` an integer), integer multiplicities, the integer zero count `N(T)`". (3) [Lean]+PASS: that ledger is now compiled here byte for byte, `lean/toolkit/Ledger.lean` (`ledger`, `decay`, `summable_of_gap`, `rate_of_costAboveFloor`; 24 decls, README 2ab). (4) [R] candidate reading only, not a closure: "the ledgered tail" = the tail of the certificate ledger (what an influence keeps after n paid steps), and "behaves like the GRH" = every remnant carries the same tail size (exponent 1/2), with "collapse to the integers if measured" matching the "quantum of assertion" row. Why it stays open: none of these lines is a t1689u-era [A] line that names "ledgered tail", the PREP.md glosses are the coordinator's readings, and no file states the GRH-like property for an RSA function as a checkable statement. |

## Already-ledgered desk lists (pointers, not triaged here)

These lists carry ids already and are the natural day-to-day menu of the desks. They are listed by pointer only; this file does not re-triage them.

| Scope | Where | Items | Front | Kind of source |
|---|---|---|---|---|
| rdhunt (Q-rdhunt-nnn) | layers/rd/hunt-hd-aspirin-chlorate.md, Open steps | 28 | rd / hunt | PMID/PMC/DOI + quote; a witnessed "no" is a result |
| efflux (Q-efflux-nnn) | layers/rd/hd-efflux-paths-fleet-draft.md, section 8 | 9 | rd | PMID/PMC/DOI + quote |
| cdkn1a (Q-cdkn1a-nnn) | layers/rd/papers/HD-CDKN1A-APPROACH.md, section 5 | 6 | rd | PMID/PMC/DOI + quote |
| deskrd, deskhunt, deskpnp (Q-desk*-nnn) | the state block of each layers/<desk>/DESK.md | 6 / 11 / 11 | the desk itself | the desk's own counted state (odp status, og show) |
| charter, design0, pdl, hdesign | docs/CHARTER.md section 7, docs/DESIGN-v0.md section 5, docs/PDL-v0.md section 9, harness/DESIGN.md | 16 / 3 / 16 / 5 | council | Steven's sentence or a file read |

## Notes for whoever keeps this file

* Ids are copied from the lists; if a list changes (an item closed, an id retired), update the row or remove it in the same commit as the list change. `harness/ledger-ids lint` stays at 0 problems.
* A row's "closable" wording is a triage judgement from what the list text says, not a source. If a row is wrong, fix the row; do not close the item because of it.
* Where one gap appears in two lists (Q-rootchain-005 and Q-vapi-007; Q-rootchain-006 and Q-decisions-011; Q-vetm-007 and Q-vii-008), both rows say so; it is one gap and it closes once.
