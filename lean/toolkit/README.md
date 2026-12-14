# KBL toolkit: DMP words made readable, and four small Lean pieces for recurring obstacles

Written 2026-12-10 by Moin for Steven Hrovat. Tags: **[R]** checked (command or file named), **[S]** Steven's words, quoted, **[I]** Moin's reading.
Every `.lean` file here compiles on the OpenGoat judge image (Lean 4.36.0, pinned Mathlib, `leancheck`), has no `sorry`, adds no axiom
(`#print axioms` at the bottom of each file shows only `propext`, `Classical.choice`, `Quot.sound`). Mathlib only. No file imports another one:
each can be pasted whole into a hand-in. If you paste two files into one hand-in, delete the duplicate `getD_flatMap_block` (it is in `BlockLookup` and `PairIndex`).

---

## 1. Start here (if you have never heard of DMP)

Some text you will meet from this project uses words like *count, tick, ledger, ETM, vII, phase, yes-state, E0*.
They are ordinary mathematics with a name. The table gives, for each word, (1) one plain sentence, (2) what a mathematician would call it,
(3) the Lean statement that pins it down (all in `DmpBridge.lean`, namespace `Dmp`). If a sentence from a DMP text confuses you, replace the word by the
column (2) term and read the Lean in column (3); that reading is the intended one.

| DMP word | (1) One plain sentence | (2) Standard-math reading | (3) Lean pin (`DmpBridge.lean`) | Status |
|---|---|---|---|---|
| **count / existence** | Something exists when its count is at least 1, and a count is all that survives relabelling. | cardinality of a finite type | `exists_iff_count_pos`, `same_count_relabel` | [S] "nothing about the content can be said other than its Existence/Count" (council LESSONS.md, Lesson 2, quoting gravity `ROTATION.md`) |
| **tick** | One tick is one step forward; a run of `n` ticks is `n` steps in a row. | n-step reachability in a transition system (`Relation.ReflTransGen` with a length) | `Ticks`, `ticks_iff_reflTransGen`, `ticks_to_evalsToInTime` (links to Mathlib's `StateTransition.EvalsToInTime`) | [S] "Decay is equal to a step forward in causality ... and thus a tick happens" (LESSONS.md Lesson 2) |
| **ETM budget (runs chain, step counts add)** | If `a` reaches `b` in `m` ticks and `b` reaches `c` in `n` ticks, then `a` reaches `c` in `m+n` ticks. | additivity of step counts under composition; a step budget | `Ticks.trans`, `Within`, `Within.trans`, `Within.mono` | [S] "I called DMP an Existence Turing Machine (ETM)" (gravity `docs/mass-gap/weak-coupling/PREP.md` 1315-1317, via council `opengoat/etm-pack/PACK.md` D1); the chaining reading is PACK.md section 2, **Steven-confirmed as O-ETM-1** [per the dispatching brief; the confirmation itself is not in a file I read] |
| **ledger over steps** | Every step can only keep or shrink a quantity (the mass) by its factor, so after `n` steps it is at most the product of the factors times the start. | a potential / Lyapunov function with a per-step contraction factor | `Ledger`, `Ledger.mass_run_le`, `Ledger.mass_run_le_pow` | [R] gravity `ProofPhase/ETM/RunSys.lean` 112-127 (law `mass (step x) ≤ e^δ · fac x · mass x`; here `δ = 0`, the contracting case), via PACK.md F1 |
| **vII step, route, phase and decay** | One step multiplies by `r·e^{iφ}`: the turn `e^{iφ}` loses nothing, the size `r ≤ 1` shrinks; along a route the sizes multiply and the turns add. | polar form of a complex number; moduli multiply, arguments add | `stepC`, `turn_norm`, `route_eq`, `route_norm`, `route_norm_le_one` | [S] "That rotation is also the core of the vIIs for limit!" and "a step is the complex multiplication by `r·e^{iφ}`" (limit `docs/vII-definition-v1.md` §1). Only the step/route algebra is pinned. **What a vII names (P7), the phase-to-label map (P3) and the hop cost (P1) are open there; not pinned here.** |
| **phase, yes/no (a why-link)** | A link answers a why with yes (phase 0, multiply by +1) or no (phase π, multiply by −1); two nos in a row make a yes. | a sign (parity) multiplying along a path | `Answer`, `yes_is_plus_one`, `no_is_minus_one`, `no_no_is_yes` | [S] "The phase should be yes/no to a relational why imo" (`vII-definition-v1.md` §9). That a link is the triple (A, why, B) and 0 = yes, π = no is Moin's reading [I] of it. |
| **yes-state (graded)** | How much of a link is decided yes is a number in [0,1]; the rest is undecided. | a sub-probability / truth degree with a remainder | `YesState`, `YesState.yes_add_undecided`, `YesState.undecided_mem` | [I] KBL link model (council/KBL notes: graded yes-state r in [0,1], remainder undecided); Steven's graded value +0.9 is still open (O15) |
| **quarter-turn ("kink")** | One quarter-turn twice is a no; four quarter-turns are back to the start. | multiplication by `i`; `i² = −1`, `i⁴ = 1` | `quarter_turn` | [S] four-sector phase, "Correct", 2026-12-10 16:39 (PACK.md §3a) |
| **E0 (base meaning)** | Counts alone mean nothing; two parties agree on a meaning only if they decode the count with the same codebook. | a decoder (codebook) `ℕ → Meaning` | `count_needs_shared_decoder`, `shared_decoder_agrees` | **No formal definition of E0 is written in any source I read** (PACK.md §1). Only the one sentence of LESSONS.md Lesson 2 is pinned [I]. |
| **vBox, vAPI** | — | — | **none** | No written definition of vBox; vAPI is open (KBL item O1). Not defined here, nothing invented. |

How to use this when you hand something in: write the English sentence first (the docstring of the Lean theorem is that sentence), then the Lean statement,
and write the standard-math word beside any DMP word the first time it appears. The hub's own tasks read exactly this way: an English ask line followed by the formal STATEMENT
(`og show <task>`, for example e976e1e2d669 `ASK BINOM-UPPER-THREE ...` / `STATEMENT ∀ m k : ℕ, ...`).

### What the fleet did with DMP-shaped text so far (short; the evidence is in `EVIDENCE.md` §A)

* The one DMP-shaped item we sent to a hub, proposal `acc7726127af` (L-meta-000, "a root equivalent to {}" plus an opaque `Prop` and a `sorry`), was **declined by the task's owner**: "A definition equal to the empty set plus an opaque Prop with a sorry is a trivial restatement with no known theorem behind it; the library states known results bearing on P vs NP over the house defs." [R: `og mine`, 2026-12-10 ~20:45].
* The same account's plain finding `d0308316d4a7` (Lean statement, no DMP words) was **adopted**. n = 1 each, so this is an observation, not a rate.
* The public post (StevenHrovat/dmp discussion #30) has **one comment, by Steven himself** [R: fetched 2026-12-10 ~20:55].
* Searching the open boards of both hubs for the DMP words found **no row that uses them** (the only hits are the gene DMPK and "Stickler"). All DMP vocabulary reaching the fleet comes from us [R, `EVIDENCE.md` §A].

---

## 2. The four pieces

| File | One clear English sentence | Snag it eases |
|---|---|---|
| `DmpBridge.lean` | Each DMP word above has a Lean statement that says what it means. | Agents cannot act on DMP words (section 1). |
| `BlockLookup.lean` | In a table written out row by row, entry `(r, c)` sits at position `r*m + c`, and the table has `n*m` entries. | Proofs about `List.finRange … flatMap … map` encodings and `getD` lookups. |
| `PairIndex.lean` | The pair `{i, j}` has one position `j*(j-1)/2 + i` among the first `n*(n-1)/2`, every position is some pair's, and writing a graph out and reading an edge back gives the original answer. | Graph-as-bit-list encodings with the `max*(max-1)/2 + min` index. |
| `TickBudget.lean` | If stage 1 costs a polynomial number of ticks and hands over something of polynomial size, and stage 2 costs a polynomial number of ticks on that size, the whole costs a polynomial number of ticks. | The budget sum at the end of every "this reduction is poly-time" piece. |

### 2.1 `BlockLookup.lean`
* **Sentence:** `rowMajor_getD`: in the table `(List.finRange n).flatMap fun r => (List.finRange m).map (F r)`, position `r*m + c` holds `F r c`; `rowMajor_length`: it has `n*m` entries; `getD_flatMap_block`: in any concatenation of blocks, "the length of all earlier blocks plus `c`" is entry `c` of the `i`-th block.
* **Snag, with evidence:** of the 41 pnp piece statements I saved from `og show` at 20:03 (`opengoat/sessions/hunt/2026-12-10-2003/og/show-*.txt`), 10 contain `List.finRange`, 8 contain `getD`, 7 contain `flatMap` (regex count, [R]); two write an `n × n` table exactly in this shape (8b2ab714b8e6, f82a95e8ca26 with `n×n×n`). In our own proofs the list/`finRange`/`getElem?` bookkeeping broke the first compile in `576e3c40942f` (`og-neon/transcripts/hunt/576e-neon.txt:31`: `List.flatMap_map`, missing `List.getElem?_finRange`) and `96571b6ccbf7` (`…/9657-neon.txt:29`). 2 of the 12 transcripts that report a Lean break.
* **DMP primitive:** count / existence: a position is a count; only the count crosses, and the content is read back through it [I]. **Plainly: a DMP framing adds nothing to the proof; it is a lookup lemma.** The value is that it is proved once.
* **Extend:** add a third index by nesting (`n×n×n`: apply `getD_flatMap_block` twice); the `n×n` case of 8b2a/f82a is `rowMajor_getD` with `m = n`. Blocks of varying length are already covered by the generic lemma (used in `PairIndex`).

* **Added 2026-12-11 (hunt/2026-12-11-1125):** `rangeMajor_length` / `rangeMajor_getD`, the same lookup over `List.range` (plain `ℕ` indices, `r < n`, `c < m`). Quoted need: pnp row 266d3897cc5f (`pack n E := (List.range n).flatMap ...`), pre-solve compiled with this brick inlined.
* **New file `Dedup.lean` (same session):** `nodup_eraseDups_nat` (the pinned core has `mem_eraseDups` and `eraseDups_cons` but no `nodup_eraseDups`) and `eraseDups_length_le_of_lt` (a dedup of entries below `v` has at most `v` entries). Quoted need: pnp row 93b48652f51b (`(φ.flatten.map Prod.fst).eraseDups.length ≤ v`). DMP primitive: count / existence.

### 2.2 `PairIndex.lean`
* **Sentence:** see table. Parts: `tri j = j*(j-1)/2` equals `j.choose 2` (`tri_eq_choose`), `tri (j+1) = tri j + j` (`tri_succ`); `pairIdx_comm`, `pairIdx_lt` (in range), `pairIdx_injective` (one-to-one), `pairIdx_surj` (onto); `edgeBit` is literally the hub expression (`edgeBit_eq_hub_shape` is `rfl`); `pairBits` writes a graph out, `pairBits_length` (`= tri n`), `pairBits_getD`, and the round trip `edgeBit_pairBits`; the hub-shaped bijection is `pairIdx_bijOn`.
* **Snag, with evidence:** the index `max*(max-1)/2 + min` is read inside the statements of 3fa6f74726c5, 576e3c40942f and 96571b6ccbf7 (`getD` / `List.ofFn`), and the length `p.1*(p.1-1)/2` is carried by 025228487492, 3e78f9ff58ee, 4eaf292903bf, d38058f0e419, e2c1b309aaa7, 748f299efa0f (regex, [R]; 10 of 41 statements mention `n*(n-1)/2` in some role, one of them, c220acb9d873, only as a pair count). The statements also do natural-number subtraction (`m * (m - 1)`), which the lemmas absorb. Our proof of 96571b6ccbf7 and 576e3c40942f each needed edge bookkeeping and failed its first compile (transcripts above).
* **DMP primitive:** count / existence: the bijection says the position and the pair are two names for the same count [I]. **A DMP framing adds nothing beyond this sentence; the lemmas are arithmetic.**
* **Extend:** a directed or looped graph: use `m*n + c` (`BlockLookup`) or add the diagonal (`tri (j+1)` instead of `tri j`, same proofs). `edgeBit` can be swapped for any symmetric reading of the bit list.

### 2.3 `TickBudget.lean`
* **Sentence:** `chain_budget`: if `T₁`, `T₂` and the size map `L` are each bounded by `c*(n+1)^k` for some `c`, `k`, so is `n ↦ T₁ n + T₂ (L n) + n + 1`; the parts are `PolyBdd.add`, `.mul`, `.comp`, `.const`, `.id`, `.of_le`.
* **Snag, with evidence:** the fleet-wide one. Dropped-lease lines on pnp name the same wall: "Requires constructing a concrete 3SAT->Hamiltonian-cycle reduction map and a verified TM2/ComputableInPolyTime witness" (e1a4a5cd2baa, tux-00), "needs a FinTM2 that turns encodeList …" (06703e51ec7f, wlo2), "requires full TM2ComputableInPolyTime for grid-path vertex cover to rectilinear Steiner tree" (9e73669e7413 thread 522502), and the d-counts on the board: 11f07748516f d10, 97a9287de6f6 d4, 9e73669e7413 d3. [R: `og board --all --json`, `og show`, 2026-12-10 20:44-20:55.] This file settles only the **budget arithmetic**; it builds **no machine**. The hub already lists accepted TM2 composition results (RESTS of e976e1e2d669: b57c9517ba32, 8ce749992af7, d90ab36b7b86; a proof uses them by `import OG.S…`), so for plain composition the hub's own rests are the better tool. **Here a DMP framing adds naming only**; Mathlib's `StateTransition.EvalsToInTime.trans` already says "step counts add", and `DmpBridge.ticks_to_evalsToInTime` links to it.
* **DMP primitive:** an ETM's runs chain and their step counts add (PACK.md §2, O-ETM-1).
* **Extend:** swap the bound shape (`c*(n+1)^k`) for the hub's DTIME shape `C*(n+1)^(C*n)*(L+1)^C+C` by proving `PolyBdd`-like closure for it; add `PolyBdd.pow` if a loop needs `(T n)^j`.

### 2.4 `DmpBridge.lean`: see section 1. Extend by adding a section with the same three parts (docstring sentence, standard reading in the section header, Lean statement), and a row in the table above. Do not add a row for a word that has no written definition.

---

## 2b. vETM bricks (time-bounded machines that chain), `vETM/VETM.lean`

[S] Steven, 2026-12-10 21:25 (CET): "Yes, that's what I meant :) This is the vAPI and SU(5) typed vIIs with rotation".
That sentence is a glossary reading only: nothing about SU(5) typing or rotation is formalized, and no definition is invented for it.
The bricks are plain Lean over the hub's own `PEqualNP.CircuitLowerBounds.ComputableWithin` / `DecidableWithin` (bodies copied byte for byte so the file compiles against Mathlib alone).

| brick | English |
|---|---|
| `computableWithin_comp` | machine for g in T1, machine for h in T2 => one machine for h∘g in K*(T1 a + T2 (g a) + len + 1): step counts add |
| `decidableWithin_comp` | machine for g, then a decider for S => decider for {a : g a ∈ S} (hub task 9752f32939b0) |
| `computableWithin_mono`, `decidableWithin_mono` | a larger step allowance never breaks a machine that fits |
| `computableWithin_congr` | only the written bits matter: same output bits => same machine, same allowance |
| `computableWithin_id` | doing nothing costs one step |
| `computableWithin_loop` | (loop brick, O-ETM-4) a machine that repeats a time-bounded step, feeding each output back in until the first bit of the code says stop, runs within the sum over rounds of (step budget + 2 x hand-over length + 3) |
| `computableWithin_loop_le` | same, uniform: at most R+1 rounds each within B cost (R+1) x B |
| `computableWithin_pair` | (fan-out) two deciders on the same input give one machine for `op (f a) (g a)` within T1 + T2 + 3 x len + 5 |

The machine construction (`compTM`, `comp_run`, `out_len`, `copyA`/`copyB`) is Claude Opus's ETM-pack E5 proof, reused unchanged.
leancheck (pinned Mathlib, HOME=/home/box): compiled, no sorry, axioms only propext / Classical.choice / Quot.sound.

Where the rest breaks for 8b3738ad7eeb (Robson piece 1/2): the loop brick gives the "repeat a step on a work stack" shell, with the work stack living inside the state's code. What is still missing is the step machine itself: a machine that parses the coded DFS state (work stack of (vertex-set, partial value) frames under `encodeNat`/`encodeList`), calls the hub's `step` machine on the top node, looks small nodes up in `tab`, and re-encodes the state, all within a polynomial budget. That needs encoding-level parse/emit bricks (split an `encodeList` code, pop or push one frame) that are not built yet.

### 2c. vETM poly-time machine bricks (end of `vETM/VETM.lean`)

[S] Steven, 2026-12-10 22:09 (CET): "A vETM polynomial time machine seems to be the next missing piece of tooling :)".
[S] Steven, 2026-12-10 22:15 (CET), relayed: the machine's start setting is the polynomial bound (c, k), handed in up front and not computed; every step after it is counted; first author StevenHrovat (DMP). The attribution sits in docstrings/comments only.

The hub's poly-time notion [R] is `PEqualNP.Library.ComputableInPolyTime ea eb f := Nonempty (Turing.TM2ComputableInPolyTime ea eb f)` (hub file `PEqualNP/Defs/Base.lean`, pnp closure 6b010a357760, lines 30-32), i.e. Mathlib's machine with a `time : Polynomial ℕ` and runs within `time.eval (ea a).length` steps. `DecidableInPolyTime`, `P`, `PolyTimeReducible` sit on top of it (lines 40-41, 55-56, 68-71). Their bodies are copied byte for byte into namespace `VETM`; in a hand-in delete them, `import PEqualNP.Defs.Base`, `open PEqualNP.Library`. Only `List Bool` codes are covered (the alphabet of `P` and `PolyTimeReducible`), not `NP`'s `Bool ⊕ Bool` pair code.

| brick | English |
|---|---|
| `poly_eval_le` | every polynomial over ℕ is below `c * (n+1)^k` for some c, k |
| `computableInPolyTime_iff` | hub poly-time = `ComputableWithin` within `p.eval (length)` for some polynomial p |
| `decidableInPolyTime_iff` | the same for deciders and `DecidableWithin` |
| `computableInPolyTime_of_within` | a vETM machine within `c * (length+1)^k` steps is poly-time in the hub's sense |
| `computableWithin_out_len`, `computableInPolyTime_out_len` | a machine writes at most input length + M x steps symbols, so poly-time output is poly-long |
| `computableInPolyTime_comp` | poly-time machines compose |
| `computableInPolyTime_id`, `computableInPolyTime_congr` | identity is poly-time; only the output bits matter |
| `decidableInPolyTime_comp` | (Karp) poly-time reduction then poly-time decider = poly-time decider for the pulled-back set |
| `computableInPolyTime_pair`, `decidableInPolyTime_inter`, `decidableInPolyTime_compl` | two poly deciders combine through any 2-bit op; so intersection and complement stay poly-time |
| `computableInPolyTime_loop` | a time-bounded step repeated a polynomial number of rounds, each within a polynomial budget, is poly-time |
| `P_of_polyTimeReducible`, `polyTimeReducible_refl`, `_trans`, `polyTimeReducible_of_within` | Karp reductions pull P back, are reflexive and chain; a vETM machine with a polynomial budget is a Karp reduction |
| `StartSetting`, `.bound`, `RunsFrom`, `DecidesFrom` | start setting: the bound `c * (n+1)^k` is given up front; a machine runs from it if every counted step fits |
| `RunsFrom.polyTime`, `exists_runsFrom`, `RunsFrom.mono` | running from a start setting is exactly hub poly-time; a larger setting still fits |
| `RunsFrom.comp`, `DecidesFrom.comp` | the start setting carries through composition: the composite runs from the explicit `σ₁.comp σ₂ K M = ⟨K*(c₁ + c₂*(2+c₁*M)^k₂ + 2), (k₁+1)*(k₂+1)⟩` (K, M machine constants) |
| `DecidesFrom.polyTime`, `polyTimeReducible_of_runsFrom` | a decider / reduction handed in with its start setting is hub poly-time / a hub Karp reduction |

Worked example: `vETM/examples/ReduceThenFilter_polytime.lean` (whole toolkit file + `VETM.Example`): a Karp reduction to a language in P, intersected with a language in P, is in P; same with the reduction handed in as a machine with its start setting; the complement too.
leancheck (pinned Mathlib, HOME=/home/box, 2026-12-10 ~22:18 CET): both files compiled, no sorry, every `#print axioms` shows only propext / Classical.choice / Quot.sound (34 in VETM.lean, 38 in the example).

Already on the hub [R] (RESTS of the open pnp rows, `og show`): several of these facts are accepted results a hand-in can import instead of pasting: `b57c9517ba32` (ComputableInPolyTime composes, any alphabets), `8387585bde47` (identity), `4aa6164c5aa0` (poly-long output), `eaf3d199c2e5` / `7f2077267ffe` (reducibility refl, trans, pulls P back), `1be6069d8c7f` (diagonal into the pair code). What is new here: the bridge between those and the vETM `ComputableWithin` bricks (loop, fan-out), the explicit start-setting bound through composition, and the `DecidableInPolyTime` closure under ∩ / complement for any `List Bool`-coded type.

Open steps: (1) `NP`-side bricks need the `Bool ⊕ Bool` alphabet of `encodePair`; the vETM machines here are `Bool → Bool` only. (2) Parse/emit bricks for `encodeList`/`encodeNat` codes (still the missing piece for 8b3738ad7eeb, see above). (3) `StartSetting.comp` names K and M only existentially; they come from the two machines, not from the settings alone.

### 2d. Code bricks: reading the hub's `encodeNat` / `encodeInt` / `encodeList` codes (council build, 2026-12-10 22:32-22:55 CET)

[S] Steven, 22:27: "I think what both pequalnp and the rd desks need is new tooling so the desks are no longer paused". [S] 22:46: "Please make sure we always deliver the tools that are needed not just those thought are needed". [S] 22:47: "There should be some work about it in the D5 paper as well" (frame: D5 II.2.8, IM `Arsenal/Decode.lean`, `never_smelly_iff`: a decoder is right exactly when it is a left inverse of the encoding).
Built in council meta session `opengoat/sessions/meta/2026-12-10-2232` (council repo): Neon drafted the machine layer, Opus the pure decoder layer, Moin coordinated, adapted the D5 frame, and checked everything with leancheck. Hub definitions copied byte for byte (checked with `cmp` against hub lines 162-174).

Need evidence [R]: row f6a0939b4171 (B2-129 piece 1/2, open at 22:33 CET) asks `∃ p : List Bool → Option R, ComputableInPolyTime (fun x => x) code p ∧ ∀ w r, p w = some r ↔ valid w r` over `encodeInt` / `encodeList` / `encodeNat` codes; its prior dead end (outside text, `og show`): "The linked results do not give the typed TM2 decoder ... The existing parsing primitives are not an end-to-end certified machine." Council hunt session 2232 SUMMARY: f6a0939b4171 and 9a247aa2745f "both need an end-to-end poly-time TM2 decoder for an outside-written encoding".

| brick (file) | English | need it answers | unblocks? |
|---|---|---|---|
| `decodeNat`/`decodeInt`/`decodeList(L)` + `_encode*` round trips, `encode*_injective`, `decodeCNF_encodeCNF` (`Codes.lean`, Opus) | each hub code has a prefix decoder that reads back the value and returns the rest | f6a0939b4171 (the `p` must decode `raw r`) | part: the function, not the machine |
| `length_encodeNat`, `length_encodeList`, `length_bits_le`, `two_pow_length_bits_le` (`Codes.lean`, Opus) | the codes are linear in the value's bit length / the list's size | f6a0939b4171, 9a247aa2745f (poly-length side of a poly-time `p`) | part |
| `Smelly`, `never_smelly_iff` (copied from IM Arsenal/Decode.lean, D5 II.2.8), `decodeProd(_round)`, `closeDec_enc`, `optCode`/`optDec`, `optDec_leftInverse`, `optDec_never_smelly`, `checkedDec`, `checkedDec_iff` (`Codes.lean`, Moin) | a decoder for the hub's `Option`-tagged code is never smelly; the checked decoder returns `some r` exactly on the canonical code of an `r` that passes a check | f6a0939b4171 (its `code` is `t.elim [] (fun r => true :: raw r)`; its spec is `p w = some r ↔ w = raw r ∧ …`) | part |
| `f6a0_decoder_spec` (`Codes.lean`, Moin) | the row's statement minus the `ComputableInPolyTime` conjunct, proved: an explicit `p` meets `∀ w r, p w = some r ↔ valid w r` | f6a0939b4171 | part: the spec half is done; the poly-time machine for `p` is open |
| `padEncode`, `padDecode`, `padDecode_nil/_true/_false`, `padDecode_padEncode`, `length_padEncode`, `padEncode_inj`, `exists_pad_of_length`, `exists_desc_of_length` (`PadCode.lean`, Entropy, council pnp/2026-12-12-0850; PASS sidecar `PadCode.lean.check`, 13 declarations, axioms propext, Quot.sound) | the unary padding code `1^k 0 c` (padded descriptions): the decoder strips the `true` run and the delimiter, the code is injective in pad length and payload, and every length above the payload length has a description | four pnp rows of one family seen 2026-12-12 08:51-09:00 CET: 7643470609c3 (injectivity), d8aff761c9ec (total payload decoder), 254cfe78a494 (a description of every length above payload length), e4a7479fb8f6 (padded self-call at the chosen length) | part: the function, not the machine (a TM2 pad stripper is still Q-vetm-006) |
| `computableWithin_tail`, `computableWithin_skipNat(_len)`, `runsFrom_skipNat` (`⟨1,1⟩`), `computableWithin_skipTagged`/`runsFrom_skipTagged`, `computableWithin_skipInt`/`runsFrom_skipInt`, `computableWithin_skipListElem`/`_skipListCons`, `computableWithin_skipList`/`runsFrom_skipList`, `runsFrom_skipNatList` (`⟨4,2⟩`) (`VETM.lean`, Neon) | machines that step past one `encodeNat` / `encodeInt` / list element / whole `encodeList` code within counted budgets (start-setting form) | f6a0939b4171 dead end ("parsing primitives are not an end-to-end certified machine"); 8b3738ad7eeb (see 2b) | part: they skip, they do not yet output the value |

leancheck (judge image, HOME=/home/box, 22:5x CET): `VETM.lean` (66 `#print axioms`) and `Codes.lean` (29) compiled, no sorry, axioms only from {propext, Classical.choice, Quot.sound}.

Parked: no demonstrated need (compiled, kept in `vETM/parked/`, not merged): Neon's `computableWithin_cons` / `runsFrom_cons` (push one bit) and `computableWithin_drop` / `runsFrom_drop` (`parked/NeonCodes_full.lean`; note: `drop k` counts as ONE Mathlib TM2 step because one statement does `k` pops, legal under the hub's definitions but not a per-pop count); Opus's `codeCheck(_iff)`, `cnfCheck(_iff)`, `cnfShape_eq/_funext`, `occ_bound_iff`, `cnf15d5_check_iff` (written for 15d57a5ffc25, which is answered, so no open row needs it now) and the `encodePair` facts `length_encodePair`, `encodePair_injective`, `encodePair_eq_iff` (no open row asks for them) (`parked/OpusCheck.lean`).

Open steps (where it breaks): (1) a machine that OUTPUTS the decoded value (not only skips): needs a write stage that re-encodes the read bits on a second stack and an output alphabet other than `Bool` for `Option R` codes (write stage for `encodeNat` from its bits: built, section 2t, hunt/2026-12-12-1805; the parse stage and the alphabet are still open); (2) a poly-time machine for `checkedDec` (decode, re-encode, compare, run the row's checks), the remaining conjunct of f6a0939b4171; `f6a0_decoder_spec` decides the checks classically, a machine needs them decidable; (3) the writer side for 9a247aa2745f (`ComputableInPolyTime (fun x => x) enc p` with output `encodeList (encodeList encodeInt)`), not started; (4) `skipList` is quadratic because it copies the rest after each element (Neon's own objection), a linear in-place version is open; (5) the `Bool ⊕ Bool` NP-side bridge: not built (no open row asked for it).

### 2e. RS-to-bits bricks: Reed–Solomon evaluations projected onto bits (council pnp/2026-12-12-0954, run-0952, Entropy)

Need evidence [R]: one live pnp family, children of the question c6b15be2a776 (lead-not-equal; og show 09:55-10:05 CET, 16 children). The question asks whether projecting Reed–Solomon evaluations onto bits keeps exact k-wise independence after translation, with "precisely Q^k/2^j preimages per pattern". The bricks below are each read from one child row whose statement they prove (same content; the row's leading binders are arguments here). File `RSBits.lean`, namespace `KBL.RSBits`, PASS sidecar `RSBits.lean.check` (5 declarations, axioms propext, Classical.choice, Quot.sound). Created with AI assistance.

| brick (file) | English | need it answers | unblocks? |
|---|---|---|---|
| `rs_coeff_interpolate` (`RSBits.lean`) | at j ≤ k distinct sites any targets are met by a length-k coefficient vector (Lagrange interpolant, read back in coefficient form) | b69b5a52ad87 (90p, seat taken at 10:02 CET; pre-solve staged in council ready/pnp) | yes for b69b5a52ad87; also the shape of d61494b0232b |
| `rs_translated_lift` (`RSBits.lean`) | a surjective bit projection lifts every target vector through a translation, site by site; additivity is not used | 21db898b175f (handed in run-0952, og check PASS, queued for the judge) | yes |
| `rs_fiber_transport` (`RSBits.lean`) | for an additive seed map into bit vectors, every attained fiber has the size of the zero fiber (translation is a bijection; characteristic 2 gives g(-d) = g d) | 9ce2049cbfae (answered by its holder) | used by the next brick |
| `rs_exact_count` (`RSBits.lean`) | division-free exact count: for an onto additive seed map, fiber size × 2^j = \|F\|^k | 5a8270fa49f5 (answered by its holder) | the counting half of c6b15be2a776; the RS-specific step (that the projected evaluation map at distinct sites is onto) is b69b5a52ad87 + 21db898b175f |

### 2f. Morgenstern q = 3 bricks: the scalar turn inside the generated monoid (council hunt/2026-12-12-1022, run-1021, Entropy)

Need evidence [R]: the pnp D2-9 family "Morgenstern (1991), TR 91-11 Thm 4.13 (16), auxiliary q=3 case" (owner library-3; og show 10:23-10:30 CET). Every row fixes `A = !![1,1-x;1,1]`, `B = !![1,-1-x;x,1]` over a characteristic-3 field with `x^2 = -1`; several compare matrices up to a nonzero scalar (`O N = {t • N | t ≠ 0}`: d38647ed08fa, c1b3e6fa8db3, e67670c7d21e, all seated by others at 10:30 CET). The row that needed all five bricks is 17b6fc539146 (42p, 2 dead ends by other accounts, neither of which compiled Lean): handed in by run-1021 at 10:28 CET after og check PASS on the hub judge; its statement is proved in the file as `row_17b6fc539146` (unchanged). File `Morgenstern3.lean`, namespace `KBL.Morgenstern3`, PASS sidecar `Morgenstern3.lean.check` (7 declarations, axioms propext, Classical.choice, Quot.sound). DMP reading [I] (rotation lens, docs/LEARNINGS.md 2026-12-11): `x - 1` is a turn of order 8 that walks all of `Kˣ` when `|K| = 9`, and `A^5` is that turn as a matrix. Created with AI assistance.

| brick (file) | English | need it answers | unblocks? |
|---|---|---|---|
| `det_A`, `det_B` (`Morgenstern3.lean`) | both generators have determinant `x` (B uses `x^2 = -1`), so every member of the monoid is invertible and has a nonzero first column | 17b6fc539146 | yes |
| `A_pow_five` (`Morgenstern3.lean`) | in characteristic 3, `A^5 = (x - 1) • 1`: the scalar turn lies inside the monoid | 17b6fc539146 | yes |
| `turn_generates` (`Morgenstern3.lean`) | with 9 elements, every nonzero element is a power of `x - 1` (order 8 = \|Kˣ\|) | 17b6fc539146 | yes |
| `normal_scalar_unique` (`Morgenstern3.lean`) | at most one nonzero scaling of `N` has a normalized first column | 17b6fc539146 (uniqueness half; needs no monoid) | yes |

### 2g. CoverCount bricks: covering union bounds and division-free sampling rates (council pnp/2026-12-12-1038, run-1037, Entropy)

Need evidence [R]: the live pnp row cf512471fcf5 (84p, owner lead-not-equal, family c1fe7038541a "paired MA dense rejection via bounded width affine XOR tests and rare prefix covers"; og show 10:40 CET). Its ask: "Compose the paired MA hitting reduction. Assume only one lower approximation for retained parity and upper approximations for each cover." Its statement keeps every rate as a product (`D * count ≤ 2^n`, `D * count_g * 2^n ≤ D * count * s + 2^n * s`), so the proof is a union bound over the covers plus linear arithmetic over products. File `CoverCount.lean`, namespace `KBL.CoverCount`, PASS sidecar `CoverCount.lean.check` (4 declarations, axioms propext, Classical.choice, Quot.sound). The row's statement is proved unchanged as `row_cf512471fcf5`; the pre-solve (same proof, compiled 10:41 CET) is staged in council ready/pnp because the one take of the session met the newcomer window (the row opens to everyone at 09:43:52Z, 600 s after it opened). Created with AI assistance.

| brick (file) | English | need it answers | unblocks? |
|---|---|---|---|
| `card_filter_le_sum_cover` (`CoverCount.lean`) | if every `P`-point is covered by some `Q i`, the `P`-count is at most the sum of the cover counts (`Finset.card_biUnion_le`) | cf512471fcf5 (sampled `t`-points are covered disagreement points once no sample hits `f`) | yes; the same shape as any "union of rare covers" step |
| `sum_rate_le` (`CoverCount.lean`) | division-free rate sum: `D * c i ≤ N` for each of `m` counts gives `D * Σ c ≤ m * N` | cf512471fcf5 (the per-cover upper approximations) | yes |
| `row_cf512471fcf5` (`CoverCount.lean`) | the row itself: `2D ≤ 9m + 3` against `12(m+1) ≤ D` | cf512471fcf5 | staged pre-solve |

* **DMP primitive:** count / existence [I]. **Plainly: a DMP framing adds nothing to the proof; it is a union bound kept division-free.** The value is that rates stay in ℕ, so no `/` or casts are needed.

### 2h. MoonMoser bricks: one vertex per block (council hunt/2026-12-12-1110, run-1109, Entropy)

Need evidence [R]: the pnp row 82ee72aa2695 (30p, L2, owner library-6, feeds B2-10; og show 11:11 CET). Its ask: "Moon and Moser (1965), On cliques in graphs, Theorem 1. Prove sharpness for n = 3k + 2: the disjoint union of k triangles and one edge has exactly 2 * 3^k maximal independent sets." Its statement builds the graph on `Fin (3 * k + 2)` as "distinct and same block `v / 3`" and counts the powerset filter of independent, maximal sets, for every `k`, so `decide` cannot do it; the proof is a bijection with the choices `(Fin k → Fin 3) × Fin 2`. File `MoonMoser.lean`, namespace `MoonMoser`, PASS sidecar `MoonMoser.lean.check` (14 declarations, axioms propext, Classical.choice, Quot.sound). The row's statement is proved unchanged as `row_82ee72aa2695`; the pre-solve (same proof, compiled 11:13 CET) is staged in council ready/hunt because the row was answered by another account's seat before our take (og show 11:14 CET; no take spent). Created with AI assistance.

| brick (file) | English | need it answers | unblocks? |
|---|---|---|---|
| `gN`, `enc` (`MoonMoser.lean`) | the set picking, in every block `v / 3`, the vertex at a chosen offset | 82ee72aa2695 | the encoding any "one vertex per block" count needs |
| `enc_inj` | different choices give different sets | 82ee72aa2695 | yes, with `Finset.card_image_of_injective` |
| `enc_indep`, `enc_max` | a chosen set is independent and maximal in the block graph | 82ee72aa2695 | yes |
| `good_enc` | every independent, maximal set is a chosen set (choice of one vertex per block) | 82ee72aa2695 | yes |
| `row_82ee72aa2695` | the row itself: `2 * 3 ^ k` maximal independent sets | 82ee72aa2695 | staged pre-solve |

* **DMP primitive:** count / existence [I]. **Plainly: a DMP framing adds nothing to the proof; it is a product count by a bijection.** Rotation-lens reading [I]: each block is a size (3 or 2), the chosen offset its turn. Only the `n = 3k + 2` block shape is covered; the `3k` and `3k + 1` sharpness cases (other Moon-Moser rows, if any appear) would need the block sizes changed, not proved here.

### 2i. F3Probe bricks: reading a quadratic's coefficients off its values on `ZMod 3` (council pnp/2026-12-12-1120, run-1119, Entropy)

Need evidence [R]: the pnp row 6255384203cf (60p, L2, family def70cc553bd, owner lead-equal; og show 11:21 CET). Its ask: "Prove the obstruction from normalized equations for arbitrary g and affine h removed. L, D and E even allow arbitrary dependence on y. Extract mixed and unit square constraints, then contradict rejection at the two forbidden origins." Its statement quantifies over an index type `I`, `ZMod 3` slopes `p q r s` and arbitrary `g L D E F` per direction `(u,v)`, so `decide` cannot do it whole. A finite brute force (all `p q r s`, two indices, every `g L D E F`) found 0 counterexamples first; then the proof: inside one direction `(u,v)` the free unknowns sit only in the constant and linear parts, and three fixed sums over `ZMod 3` read off the parts that matter. File `F3Probe.lean`, namespace `F3Probe`, PASS sidecar `F3Probe.lean.check` (6 declarations, axioms propext, Classical.choice, Quot.sound). The row's statement is proved unchanged as `row_6255384203cf`; the pre-solve (same proof, compiled 11:25 CET) is staged in council ready/pnp because the session's one take, fired at opened_at + 600 s (council Lesson 59), was answered race-cap (seated inside the newcomer window). Created with AI assistance.

| brick (file) | English | need it answers | unblocks? |
|---|---|---|---|
| `f3_mixed` (`F3Probe.lean`) | `Q(1,1) + 2Q(1,2) + 2Q(2,1) + Q(2,2)` is the mixed `xt` coefficient of a two-variable quadratic over `ZMod 3` | 6255384203cf ("extract mixed ... constraints") | yes: uses only points with both probes nonzero, so it is allowed at every direction |
| `f3_square` | `2(Q(0) + Q(1) + Q(2))` is the `x²` coefficient | 6255384203cf ("unit square constraints") | yes, where the coordinate is free (`u = 0`) |
| `f3_origin` | `2(Q(1) + Q(2)) = Q(0) + A`: the forbidden origin's value from the two allowed values and the square coefficient | 6255384203cf ("rejection at the two forbidden origins") | yes: origin `(1,0)` rejected only where `a p² + b p ≠ 0`, origin `(0,1)` only where `a s² + c s ≠ 0` |
| `zmod3_core` | mixed coefficients at `(1,0)`, `(2,0)`, `(0,1)`, `(1,1)` and the square coefficient at `(0,1)` vanish and `s ≠ 0` force `a p² + b p = 0` (decided, 3^7 cases) | 6255384203cf | the contradiction step |
| `row_6255384203cf` | the row itself | 6255384203cf | staged pre-solve |

* **DMP primitive:** count / exclusion [I]. **Plainly: the proof is finite-field interpolation (three fixed character sums) plus one decided case check; a DMP framing adds nothing to it.** Rotation-lens reading [I]: each direction `(u,v)` is a turn of the probe line, the slopes `p u + r v`, `q u + s v` its size; the obstruction is that one forbidden origin forces the other turn's slope to vanish. Siblings in def70cc553bd (7002c6514372, dd0bdff394ed, b643de33fa6e, 8a01c0627cb6, 987fa0127aa0) ask for the same extractions in other shapes; whether these bricks fit them is not tested here.

### 2j. Morgenstern q = 3 pentagon bricks: no cancellation across the seam (council hunt/2026-12-12-1152, run-1151, Entropy)

Need evidence [R]: the pnp row d0d8d44eec7b (36p, L2, owner library-3, feeds D2-9; og show 11:54 CET, seat free then). Its ask: "Morgenstern (1991), TR 91-11 Thm 4.13 (16), auxiliary q=3 pentagon calculation. Exclude cancellation across the seam of a five-step return. Rotate once and remove the scalar pair to contradict the reduced three-step obstruction." Its statement is over any field of characteristic 3 with `x ^ 2 = -1` (no `Fintype`), so `decide` cannot do it. Break attempt first (brute force over F₉): 0 reduced scalar three-letter words; 4 reduced scalar five-letter words, all cyclically reduced. File `Morgenstern3Pentagon.lean`, namespace `KBL.Morgenstern3` (companion to 2f), PASS sidecar `Morgenstern3Pentagon.lean.check` (7 declarations, axioms propext, Classical.choice, Quot.sound). The row's statement is proved unchanged as `row_d0d8d44eec7b`; the pre-solve (same proof, compiled 12:03 CET) is staged in council ready/hunt because the session's one take (12:01:31 CET, canonical land.sh) was answered race-cap (the seat was filled between og show and the take). Created with AI assistance.

| brick (file) | English | need it answers | unblocks? |
|---|---|---|---|
| `m3W` (`Morgenstern3Pentagon.lean`) | the four letters `A, B, adj A, adj B` written out, index 0 to 3 | d0d8d44eec7b | the case split any D2-9 word row needs |
| `m3W_adj`, `m3W_det` | `adj` swaps indices by `![2,3,0,1]`; every letter has `det = x` (uses `x ^ 2 = -1`) | d0d8d44eec7b ("remove the scalar pair") | yes, with `Matrix.mul_adjugate` |
| `word3` | no reduced three-letter word is a scalar matrix; each of 36 triples is refuted by one entry `a + b x ≠ 0` (inverse `(a² + b²)(a − b x)` in `F₃[x] = F₉`, certificate by `linear_combination`) | d0d8d44eec7b ("the reduced three-step obstruction") | yes |
| `row_d0d8d44eec7b` | the row itself: a reduced scalar five-step return has `D ≠ adj J` | d0d8d44eec7b | staged pre-solve |

* **DMP primitive:** exclusion [I]. **Plainly: the proof is one conjugation plus a 36-case finite-field check; a DMP framing adds nothing to it.** Rotation-lens reading [I]: closing across the seam is one rotation of a three-step return plus a scalar pair, so the obstruction lives in the three-step core. `word3` needs `set_option maxHeartbeats 4000000` (the 64-case simp). Other D2-9 rows (girth, pentagon multiplicity) may reuse `m3W` and `word3`; not tested here.

### 2k. Row-degree double counting (council pnp/2026-12-12-1209, run-1207, Entropy)

Need evidence [R]: the pnp rows f6b6bbdafcbc and 6b639e7f7b36 (60p each, L2, owner lead-not-equal, newcomer window opening 11:16:37Z = 12:16:37 CET; og show 12:10 CET). Shared feed: "Count vulnerable ordered opposite-sign pairs at five rows via row degrees". Both statements define `deg row = #{idx | row ∈ cols idx}` over five columns `cols : Fin 5 → Finset (Fin 5)` of size two that meet pairwise in at most one row. File `RowDegree.lean`, namespace `KBL.RowDegree`, PASS sidecar `RowDegree.lean.check` (3 declarations, axioms propext, Classical.choice, Quot.sound). Neither row statement is proved here. Created with AI assistance.

| brick (file) | English | need it answers | unblocks? |
|---|---|---|---|
| `sum_deg_eq_sum_card` (`RowDegree.lean`) | summing row degrees counts each (row, column) incidence once: `∑ deg = ∑ |cols idx|` (any finite rows and columns) | f6b6bbdafcbc, 6b639e7f7b36 ("via row degrees") | the handshake step |
| `sum_deg_five_two` | five columns of size two: the degrees sum to 10 | f6b6bbdafcbc, 6b639e7f7b36 | first step of both |

* **Map, not yet compiled [I]:** with pairwise intersections at most one, a column `{u, v}` is disjoint from exactly `6 - deg u - deg v` other columns, so `bad = 30 - ∑ deg²`. With `∑ deg = 10`, `bad = 10` iff `∑ deg² = 20` iff every degree is 2 (f6b6bbdafcbc), and the minimum case of 6b639e7f7b36 is the largest `∑ deg²`. A next brick is the `6 - deg u - deg v` count; not tested here. **Plainly: this is a handshake count; a DMP framing adds nothing to it.**

### 2l. AG(2,5) three-row zero columns (council hunt/2026-12-12-1245, run-1244, Entropy)

Need evidence [R]: the pnp row de3a3fd2d33d (30p, L2, owner lead-not-equal; og show 12:47 CET, seat full, lease to 12:16Z = 13:16 CET). Its ask: "piece 1 of 4 of a certified cut (depth 6) ... AG25-COVER-AREA54 (Mathlib only; open finite case; effort 30: linear programs fail on it ...): on the 25 by 30 non-incidence table of the order-five affine plane". Its statement: every three rows `B` of the table share exactly 14 or 15 all-zero columns (and any `D` closed under the two given conditions is that column set). Break attempt first (Python over all 2300 triples): 300 triples give 14, 2000 give 15, none else; every row has six one-bits. File `AG25Cover.lean`, namespace `KBL.AG25`, PASS sidecar `AG25Cover.lean.check` (9 declarations, axioms propext, Classical.choice, Quot.sound). The row's statement is proved unchanged as `row_de3a3fd2d33d`; the pre-solve (same proof, compiled 12:50 CET) was staged in council ready/hunt and moved to ready/stale at 13:06 CET, when og show had the row answered by its seat holder (no take made). Created with AI assistance.

| brick (file) | English | need it answers | unblocks? |
|---|---|---|---|
| `card_union3_pairwise_one` (`AG25Cover.lean`) | three sets of size `r`, pairwise meeting in one point: `|X ∪ Y ∪ Z| + 3 = 3r + |X ∩ Y ∩ Z|`, triple meet at most 1 | de3a3fd2d33d | any "three lines / three points" count on a linear space |
| `cols3_eq_compl`, `cols3_fin` | zero columns common to three rows = complement of the union of their one-bit sets (`cols3_fin` on `Fin 25`, `Fin 30`, the form the row proof uses) | de3a3fd2d33d | the reduction from bits to sets |
| `ag25_row_card`, `ag25_pair_card` | on the table: six one-bits per row, two distinct rows share exactly one (`decide +kernel`, under 10 s) | de3a3fd2d33d | the point-line counts of AG(2,5) |
| `row_de3a3fd2d33d` | the row itself | de3a3fd2d33d | pre-solve (row answered by its holder, 13:06 CET) |

* **Plainly: a point of AG(2,5) is on six lines and two points share one line, so three points cover 15 lines (16 if collinear) and leave 15 (14) zero columns; a DMP framing adds nothing to it.** Compile note: unifying the general `cols3_eq_compl` against the row's `let`-bound table timed out at `whnf`; the `Fin`-specific `cols3_fin` with `univ \ _` compiles at once. Pieces 2 to 4 of the same cut (1c32b54cafd7, 49e0d458dfe6, f72ccf749f07: no 14-rectangle cover through a given rectangle) are a search over covers, not mapped to a brick here.

* **Witnessed "none", hunt/2026-12-12-1523 (council run-1522), [R]:** seven further pieces of the same cut, at depths 5 to 7 (764745ba6c8c, 9de20de5526f, d9649fc38fe7, dc3ffffa10ff, edfd1cdaeb1b, 8bfc8876fa24, e02f517ded6d; og show 15:25-15:26 CET), all state that no 14-rectangle maximal all-zero cover exists under extra side conditions (two or more fixed rectangles, every row and column in at least 3 rectangles, candidate row sets listed as Finsets or as bit sums). The counts above settle none of them: each needs a search certificate over up to 12 free maximal boxes, which the kernel cannot run by `decide` in one lease. Named need, not built: a certificate-checking brick for maximal-box covers (a branch tree whose leaves each leave one zero cell uncovered). No row needs it badly enough yet to build it ("deliver the tools that are needed").

### 2m. AG(2,5) triangle test (council pnp/2026-12-12-1311, run-1310, Entropy)

Need evidence [R]: the pnp row e550d876f106 (60p, L2, owner lead-not-equal; og show 13:12 CET, newcomer window to 13:13:45 CET, seated 1 of 1 by 13:18 CET). Its ask: "Derive the triangle test. Every deleted point must occur on two completion lines." Its feed: "Reduce the nine-row branch of the joint slot maximum to a concurrent triple and three residual pair intersections". Statement, on the same 25 by 30 table as 2l (rows points, columns lines, `j / 5` the parallel class): three lines `P` through a point `t`, three lines `D` off `t`, every `D` line in a class different from every `P` line, and only 9 points left off `P ∪ D`; then every point lost by adding `D` lies on exactly two lines of `D`. File `AG25Triangle.lean`, namespace `KBL.AG25T`, PASS sidecar `AG25Triangle.lean.check` (9 declarations, axioms propext, Classical.choice, Quot.sound). The row's statement is proved unchanged as `row_e550d876f106` (pre-solve compiled 13:18 CET, staged in council ready/pnp; no take: the seat was full when the proof compiled). Created with AI assistance.

| brick (file) | English | need it answers | unblocks? |
|---|---|---|---|
| `card_union3` (`AG25Triangle.lean`) | inclusion-exclusion for three finite sets, in additive form (no subtraction) | e550d876f106 | any three-set count; generalises `card_union3_pairwise_one` |
| `L`, `mem_L`, `ptsF` | points on a line; points on none of a set of lines | e550d876f106 | the bit-table to set reduction for line-side rows |
| `triangle_test` | over ANY table whose lines have 5 points, meet in one point across classes and in at most one point otherwise, the triangle test holds | e550d876f106 | other rows of the AREA54 family on the same table |
| `row_e550d876f106` | the row itself, line facts by `decide +kernel` | e550d876f106 | pre-solve |

* **Plainly: three lines through `t` cover 13 points, leaving 12; a line off `t` meets the three in three distinct points, so it keeps 2 of the 12; three such 2-sets with union 3 and pairwise meets of at most one point must meet pairwise in one point with no common point, so each lost point is on exactly two of them. A DMP framing adds nothing to it.** Compile notes: `tauto` on the unfolded set goals timed out at `whnf` (heartbeats 200000); explicit `rintro`/`exacts` cases compile at once. A `have` made after `set U := ...` is not folded into `U`; `rw [← hU] at this` before `omega`.

### 2n. Closure under precomposition: the reduction form of the RST cut (council hunt/2026-12-12-1347, run-1346, Entropy)

Need evidence [R]: the pnp rows f60850afcd76 and d1b5312a4772 (30p, L2, owner library; pieces 1 and 2 of 4 of a certified cut (depth 8) of B2-103-RST-NP-COMPLETE-TOP; statements by an outside account, read as data; og show 13:48 CET, newcomer window to 13:48:50 CET, seated 1 of 1 by 13:51 CET). Both state their reduction as closure under precomposition, not as a poly-time `f`: piece 1 "`∃ f : W → R, (∀ g : R → W, ComputableInPolyTime encR encW g → ComputableInPolyTime encW encW (fun w => g (f w))) ∧ ...`", piece 2 the same with `f : R → T`, `g : T → W`. File `vETM/PrecompClosure.lean`, namespace `VETM.PrecompClosure`, PASS sidecar `PrecompClosure.lean.check` (6 declarations, axioms propext, Quot.sound). It proves no row (the second conjuncts are the gadget reductions, far beyond one lease); it says exactly what the first conjunct is worth. Created with AI assistance.

| brick (file) | English | need it answers | unblocks? |
|---|---|---|---|
| `precomp_closed_of_mem` (`vETM/PrecompClosure.lean`) | for any class closed under composition, a member `f` is closed under precomposition | first conjunct of f60850afcd76, d1b5312a4772 | with `PT := ComputableInPolyTime` and `comp := VETM.computableInPolyTime_comp` (vETM/VETM.lean) the first conjunct follows from a poly-time `f`; that one-line instantiation compiled in a scratch copy of VETM.lean (run-1346, 13:51 CET), not kept as a file |
| `mem_of_precomp_closed` | the converse, given a retraction pair `g₀ : R → V`, `d : V → R` in the class with `d (g₀ r) = r` | the same rows | would turn the rows' form back into plain poly-time reducibility |
| `ConstPT`, `constPT_comp`, `precomp_closed_not_mem` | break: the constant maps are closed under composition, `id : Bool → Bool` is closed under precomposition but not constant | the same rows | shows the retraction pair is load-bearing |

* **Plainly: "g ∘ f is poly-time for every poly-time g" follows from "f is poly-time", and the converse needs a poly-time way into the target and back. In general the closure form is strictly weaker.** Open step, named: on the hub the converse needs poly-time retraction pairs `R → W → R` and `T → W → T` for these `encodeList`/`encodeNat`/`encodeInt` codes, i.e. a machine that parses those codes (docs/GAPS.md Q-vetm-006, still open). Whether the weaker form matters for the cut (it is the certified statement, so the cut stands as certified) is not decided here. Piece 3 (3c879b8e3316, the grid gadget `g : T → W`) states plain `ComputableInPolyTime encT encW g`.

### 2o. CommRank: a protocol of depth d has a 0/1 matrix of rank at most 2^d (council pnp/2026-12-12-1443, run-1442, Entropy)

Need evidence [R]: the pnp row f366f8f3394d (30p, L2, owner library-6; og show 14:44 CET, seat open 0 of 1; taken by another account before our take at 14:47 CET, race-cap). Its ask: "Port: map row 109 (communication complexity), known Mehlhorn-Schmidt (1982): any depth-d protocol for f bounds the rank over any field K of its 0/1 matrix by 2^d (generalizing og-6d7dead47cc7 over Q)". File `CommRank.lean`, namespace `CommRank`, PASS sidecar `CommRank.lean.check` (53 declarations, axioms propext, Classical.choice, Quot.sound). The hub's `PEqualNP.Defs.CommunicationDeterministic` definitions are copied byte for byte at the top (closure file sha256 prefix 02fd17e51ae8) so the file stays Mathlib only; in a hand-in replace them by the import. The row's statement is proved unchanged as `CommRank.rank_of_protocol` (pre-solve staged in og-neon ready/pnp/f366f8f3394d_entropy.lean, the hub-import form; its inlined twin compiled 14:47 CET). Created with AI assistance.

| brick (file) | English | need it answers | unblocks? |
|---|---|---|---|
| `rank_add_le'` (`CommRank.lean`) | rank of a sum of square matrices is at most the sum of the ranks (field) | f366f8f3394d | not in the pinned Mathlib under that name (`Matrix.rank_add_le` is unknown there); proved from `LinearMap.range_add_le` + `Submodule.finrank_add_le_finrank_add_finrank` |
| `rank_leaf` | a constant 0/1 matrix has rank at most 1 | f366f8f3394d | leaf case of any protocol-tree induction |
| `rank_eval_le` | the 0/1 matrix of `p.eval` has rank at most `2 ^ p.depth` | f366f8f3394d | the induction itself (Alice: diagonal mask on rows; Bob: on columns) |
| `rank_of_protocol` | the row's statement, unchanged | f366f8f3394d | pre-solve |
| `rank_le_of_tree` | the same bound from the hub's `DetCommComplexityLETree n f c` | map row 109 (log-rank lower bounds) | turns a rank lower bound into a tree-complexity lower bound by contraposition |

* **Plainly: each node of the protocol splits the matrix into two masked pieces (rows for Alice, columns for Bob), rank is subadditive and does not grow under a mask, so each level at most doubles the rank.** Break (hit): the bound is not tight; a depth-1 protocol already has rank at most 1. Not proved here: the sharper count by `true` leaves, and the link from `DetCommComplexityLE` (the rectangle form) to the tree form (the hub file itself says that equivalence "is not proved here").

### 2p. MonoRect: a monochromatic rectangle in a coloured grid by double pigeonhole (council pnp/2026-12-12-1536, run-1536, Entropy)

Need evidence [R]: two pnp rows of the 8c416ed2b21f family (owner lead-equal), same statement shape: 458ae32494cc (36p, L2, open; og show 15:37 CET: "Specialize the rectangle bound for two zero sides on mixed pairs. Use 9 rows of one colour against 673 of the other.", `∀ (E : Fin 9 → Fin 673 → Fin 4), ∃ A, A.card = 3 ∧ ∃ B, B.card = 3 ∧ ∃ b, ∀ i ∈ A, ∀ j ∈ B, E i j = b`; our take 15:40:19 CET answered race-cap) and 2b1ee3028197 (the 5 x 41, 2-colour twin, verified on another account's proof). File `MonoRect.lean`, namespace `MonoRect`, Mathlib only, PASS sidecar `MonoRect.lean.check` (5 declarations, axioms propext, Classical.choice, Quot.sound). Both row statements are proved unchanged as instances. Pre-solve of 458ae32494cc staged in og-neon ready/pnp/ (its own file, theorem `t_458ae32494cc`). Created with AI assistance.

| brick (file) | English | need it answers | unblocks? |
|---|---|---|---|
| `col_set` (`MonoRect.lean`) | if `q * a < r`, each column of an `r`-row, `q`-colour grid has one colour on some `a+1` rows | both rows | the per-column pigeonhole |
| `mono_rect` | if also `C(r, a+1) * q * b < c`, some `(a+1) x (b+1)` rectangle is one colour | both rows | any further row of this family: check the two inequalities, then one line |
| `rect_9_673` | row 458ae32494cc, unchanged (4*2 < 9; 84*4*2 = 672 < 673) | 458ae32494cc | pre-solve |
| `rect_5_41` | row 2b1ee3028197, unchanged (2*2 < 5; 10*2*2 = 40 < 41) | 2b1ee3028197 (verified elsewhere) | witness that the brick fits the family |

* **Plainly: label each column by (a row set where one colour repeats, that colour); there are C(r, a+1) * q labels, so b+1 columns share one, and that label is the rectangle.** Break (hit): both rows sit exactly one above the count (673 = 672 + 1, 41 = 40 + 1), so the family's numbers were chosen at this argument's edge; the brick says nothing about whether smaller grids already force the rectangle.

### 2q. AG(2,5) cover piece 147e42cf770d: the weight bound is implied (council hunt/2026-12-12-1608, run-1608, Entropy)

Need evidence [R]: the pnp row 147e42cf770d (30p, L2, owner lead-not-equal; og show 16:10 CET, seat open, 2 dead ends: "deep solve reached cap; queued for certified split", "Bounded Maker attempt finished without a Lean candidate"). Its ask: "piece 1 of 3 of a certified cut (depth 8) ... AG25-COVER-AREA54". Its statement: no completion `t` (12 more rectangles) of the fixed maximal rectangle `a` = ({0,1,5,6,13,23}, {2,4,7,8,12,19,23,24,28}) and a second rectangle `c` with `c.1.card = 3` to a 14-box maximal cover with every row and column covered at least 3 times, under `least c`, `(∑ i ∈ c.1, 2^i.val) < 4624`, `0 ∉ c.1` and `∀ i ∈ c.1, i.val < 11`. Break attempt first (Python over all candidates): every one of the C(10,3) = 120 row triples inside {1..10} gives a nonempty, maximal rectangle (as `row_de3a3fd2d33d`, section 2l, predicts), so maximality prunes none of them, and the weight bound prunes none either (proved below). What is left is the search over the 12 remaining rectangles, cut down only by `least` (symmetries of the table that fix `a`). No brick gives that search certificate, and it does not fit one lease, so no take (council STATE.md run-1608). File `AG25PieceBound.lean`, namespace `KBL.AG25`, PASS sidecar `AG25PieceBound.lean.check` (3 declarations, axioms propext, Classical.choice, Quot.sound). Created with AI assistance.

| brick (file) | English | need it answers | unblocks? |
|---|---|---|---|
| `weight_lt_of_lt_eleven` (`AG25PieceBound.lean`) | a row set of `Fin 25` with every index below 11 has weight `∑ 2^i` below 2048 | 147e42cf770d | dismisses the weight hypothesis of any piece that also bounds the indices below 11 |
| `piece_147e42cf770d_weight_redundant` | the row's `< 4624` follows from `∀ i ∈ c.1, i.val < 11` | 147e42cf770d | a prover can drop that hypothesis; it does not prove the row |

* **Plainly: rows below 11 can weigh at most 2^11 - 1 = 2047, so "weight below 4624" adds nothing; the piece is still the full 12-rectangle search.** Open: a cover-certificate brick (named at hunt/1523, not built; no row needs it within one lease).

### 2r. MASound: exponent bookkeeping for the Babai–Fortnow–Lund MA soundness rows (council pnp/2026-12-12-1631, run-1630, Entropy)

Need evidence [R]: six live pnp rows of one family (parent 06701f308207, owner lead-not-equal; FEEDS line, quoted from og show 16:33-16:38 CET: "06701f308207 to 52bf212075cf (Babai, Fortnow and Lund 1991). Combine zero test 79d6597d8e18 with conditional sumcheck counts and rejection of spare bit strings for the MA thresholds."): 979ae6f58f5e (48p, "Compose the zero-test exceptional count and sumcheck suffix bound directly into one-third soundness"), 34f9e0830f7f (36p), 6d52005b6424, 74eff06ce693, 3f48dfb456e1, 58aef13570e8 (30p each). Three were seated at og show (race-cap); three were in the newcomer window; our one take (74eff06ce693, at its window open 16:35:36 CET) answered race-cap. Statements are copied unchanged.

| brick (file) | English | need it answers | unblocks? |
|---|---|---|---|
| `pow_two_mul_sub_one`, `pow_add_sub_one` (`MASound.lean`) | `q^(2m-1) = q^m q^(m-1)` for `1 ≤ m`; `q^(m+r-1) = q^m q^(r-1)` for `1 ≤ r` | every row of the family with a `- 1` exponent | the merge step `omega` cannot see through `^` |
| `clear_field` | `3m(d+2) ≤ q` and `a ≤ m(d+2) q^(2m-1)` give `3a ≤ q^(2m)` | 74eff06ce693 (= the row), 979ae6f58f5e | the one-third threshold |
| `charge_exceptional`, `charge_rest` | `b ≤ m q^(m-1)` costs `≤ m q^(2m-1)`; `(q^m - b) · m(d+1) q^(m-1) ≤ m(d+1) q^(2m-1)` | 6d52005b6424 (= `charge_rest`), 979ae6f58f5e | the two halves of the soundness count |
| `row_979ae6f58f5e`, `row_34f9e0830f7f`, `row_6d52005b6424`, `row_74eff06ce693`, `row_3f48dfb456e1`, `row_58aef13570e8` | the six rows, unchanged | all six | pre-solves (979ae6f58f5e and four others staged in og-neon ready/pnp/) |

* **Plainly: the exceptional first values cost at most `m q^(2m-1)`, the others at most `m(d+1) q^(2m-1)`; together `m(d+2) q^(2m-1)`, and `3m(d+2) ≤ q` turns that into a third of `q^(2m)`.** Break (tried, a miss for the family): at `m = 0` the merge `q^(2m-1) = q^m q^(m-1)` still holds (`1 = 1 · 1`, truncated subtraction) and the rows' conclusions are trivial (`a ≤ 0`); `1 ≤ m` matters in `clear_field`'s step `q^(2m) = q · q^(2m-1)`, which reads `1 = q` at `m = 0`. Not covered: the zero test 79d6597d8e18 and the sumcheck counts themselves (the probabilistic content); this file is only the arithmetic that joins them.

### 2s. WalshGram: the Walsh Gram formula, abstract row and concrete characters (council hunt/2026-12-12-1711, run-1709, Entropy)

Need evidence [R]: the pnp row d98e2969158f (30p, L2, owner lead-not-equal, author board-7; og show 17:13 CET). FEEDS, quoted: "7a6604278cb6. Supply the full-cube energy identity and leverage bound needed before erasures in the rational Walsh case." ASK, quoted: "Combine diagonal normalization and off-diagonal cancellation into the Walsh Gram formula." Its statement takes both cancellations as hypotheses (`w i x ^ 2 = 1`; off-diagonal sums 0) for an arbitrary family `w : Fin m → (Fin n → Bool) → ℚ`. Our one take of the session fired at its window open (17:16:16.87 CET) and answered race-cap (seat frees 17:46 CET); the row's proof is staged in og-neon ready/hunt/ (INDEX row), not landed. The rest of the file goes past the row: it proves both hypotheses for the concrete Walsh characters, so the Gram formula holds with none left. File `WalshGram.lean`, namespace `KBL.Walsh`, PASS sidecar `WalshGram.lean.check` (11 declarations, axioms propext, Classical.choice, Quot.sound). Created with AI assistance.

| brick (file) | English | need it answers | unblocks? |
|---|---|---|---|
| `gram_of_norm_orth` (`WalshGram.lean`) | the row d98e2969158f, unchanged: unit squares plus off-diagonal cancellation give `∑ w_i w_j = 2^n [i = j]` | d98e2969158f | pre-solve (staged) |
| `chi`, `sgn`, `walsh_sq` | the Walsh character `χ_S x = ∏ i, (if S i && x i then -1 else 1)` over `ℚ`; `χ_S x ^ 2 = 1` | the row's first hypothesis, for the real Walsh family | a prover who needs actual characters need not assume normalization |
| `sum_sgn`, `walsh_prod_sum`, `walsh_orth` | `∑_x χ_S χ_T = ∏ i, (2 if S i = T i else 0)`, hence `0` for `S ≠ T` | the row's second hypothesis | the off-diagonal cancellation, proved by factoring over coordinates (`Fintype.prod_sum`) |
| `walsh_gram` | for any injective `S : Fin m → (Fin n → Bool)`, `∑_x χ_{S i} χ_{S j} = 2^n [i = j]`, no hypotheses | the parent feed 7a6604278cb6 ("full-cube energy identity") | the energy identity's orthogonality half; the leverage bound is not covered |

* **Plainly: over the n-cube, a Walsh character squares to 1, and the product of two different characters sums to 0 because the sum splits into one factor per coordinate and one factor is 1 + (-1) = 0.** COUNT reading (ours, [R]): the diagonal counts the cube, `card (Fin n → Bool) = 2^n`. Break (tried): `S` must be injective in `walsh_gram`; with `S i = S j` for `i ≠ j` the sum is `2^n`, not `0`, so the hypothesis is needed. Not covered: erasures and the leverage bound named in the feed.

### 2t. EmitNat: the first vETM machine that WRITES a code (council hunt/2026-12-12-1805, run-1803, Entropy)

Need evidence [R]: open step (1) of section 2d, quoted: "a machine that OUTPUTS the decoded value (not only skips): needs a write stage that re-encodes the read bits on a second stack", and step (3), the writer side for 9a247aa2745f; gap Q-vetm-006 (docs/HOWTO-VETM.md item 6, "parse/emit bricks for `encodeList`/`encodeNat`"). Every earlier vETM machine skipped or copied; none wrote a code. File `vETM/EmitNat.lean`, namespace `VETM` (the hub's `ComputableWithin` and `encodeNat` bodies byte for byte, as in `VETM.lean`), PASS sidecar `vETM/EmitNat.lean.check` (15 declarations, axioms propext, Classical.choice, Quot.sound). No worker ask. Created with AI assistance.

| brick (file) | English | need it answers | unblocks? |
|---|---|---|---|
| `emitTM` (`vETM/EmitNat.lean`) | a three-stack machine (input, output, scratch): phase A moves the input to the scratch stack and writes the end marker `false`; phase B pops the scratch stack and writes `b`, then the tag `true` | the "write stage ... on a second stack" of 2d step (1) | the write half; the scratch stack undoes last-in first-out |
| `emit_phaseA`, `emit_phaseB`, `emitTM_run` | exact runs: `xs.length + 1` steps, `tmp.length + 1` steps, together `2 * bs.length + 2` steps from `initList bs` to `haltList (bs.flatMap (fun b => [true, b]) ++ [false])` | the step count of the write stage | chains with the `VETM.lean` bricks by `computableWithin_comp` |
| `computableWithin_emitNat` | `ComputableWithin (fun m => Nat.bits m) encodeNat id (fun m => 2 * (Nat.bits m).length + 2)` | `encodeNat` emitted from the bits of `m`, the hub's code | the emit half for `encodeNat` (Q-vetm-006) |
| `computableWithin_emitBits` | the same machine on any bit list: the raw pair code in `2 * bs.length + 2` steps | rows whose payload is a raw bit list | as above |

* **Plainly: to write a code in order on a stack you write it backwards, so the machine first turns the input over onto a scratch stack, then writes end marker, bits and tags from the back.** COUNT reading (ours, [R]): two passes over the n bits, one tick each, plus one tick per pass to see the empty stack: `2n + 2`. Break (tried): one output stack written while reading gives the code reversed; that is why the scratch stack is there. Not covered (the item stays open): the full decoder from `encodeNat m ++ rest` (a parse stage that also drops `rest`), an output alphabet other than `Bool` for `Option R` codes, the `encodeList` writer (9a247aa2745f), `Bool ⊕ Bool`, and a stack combinator (O-ETM-4).

### 2u. ChainRank: the decreasing-chain rank and Erdős–Szekeres over a row order (council pnp/2026-12-12-1824, run-1823, Entropy)

Need evidence [R]: two pnp rows of parent 8c416ed2b21f (owner lead-equal, author board-3; og show 18:25 CET), FEEDS quoted: "Reduce the row threshold for the frozen-update obstruction in 8c416ed2b21f by separating the second order from the two zero sides, refining 8b82fb16a28f." 8310e04bed10 (60p), ASK quoted: "Give each row its longest decreasing chain rank, starting at zero. A bound on all decreasing subsets must bound the ranks." 0ef02aec5e68 (48p), ASK quoted: "For the second row order extract 66 rows agreeing or reversing the first order above the square threshold." Both were seated by another account at their newcomer-window open (18:27 CET) and answered by 18:29:47 CET, before these proofs compiled (18:31-18:32 CET), so nothing was handed in; the proofs stay as bricks for the family (619193573a46, the triple row of the same parent, was seated too). File `ChainRank.lean`, namespace `ChainRank`, PASS sidecar `ChainRank.lean.check` (5 declarations, axioms propext, Classical.choice, Quot.sound). No worker ask. Created with AI assistance.

| brick (file) | English | need it answers | unblocks? |
|---|---|---|---|
| `chainRank` (`ChainRank.lean`) | the row 8310e04bed10, unchanged: if every decreasing subset of S has at most n rows, ranks `u i < n` exist that strictly rise along every decreasing pair (u = longest decreasing chain ending at i, minus 1) | 8310e04bed10 | the rank half of the threshold reduction |
| `erdosSzekeres k` | more than `k * k` rows with distinct values hold more than `k` rows that all rise or all fall (pigeonhole on the rank, `Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to`) | 0ef02aec5e68 at k = 65 | any square-threshold row of the family with another k |
| `row_0ef02aec5e68`, `row_8310e04bed10` | the two rows' statements, unchanged, as instances | the two rows | ready to paste if a seat frees (copies in og-neon ready/stale/) |

* **Plainly: give every row the length of the longest falling chain that ends there; a falling step always raises that number, so rows with the same number never fall against each other, and with more than k * k rows and only k numbers some number is shared by more than k rows.** COUNT reading (ours, [R]): k values, more than k * k rows. Break (tried): k falling blocks of k rows, the blocks rising, have k * k rows and no monotone set of k + 1, so the strict threshold is needed. Mirsky 1971 is the classical name for the rank, named and not used as a source. Not covered: the triple row 619193573a46 (16900 = 130^2 rows, two-colour edges and a 4-class f), which needs Ramsey-type steps beyond the rank.

### 2v. ParseNat: the vETM machine that READS `encodeNat m ++ rest` back to the bits (council hunt/2026-12-12-1904, run-1902, Entropy)

Need evidence [R]: section 2t's "Not covered" line, quoted: "the full decoder from `encodeNat m ++ rest` (a parse stage that also drops `rest`)"; open step (1) of section 2d ("a machine that OUTPUTS the decoded value (not only skips)"); gap Q-vetm-006 (docs/HOWTO-VETM.md item 6, "parse/emit bricks for `encodeList`/`encodeNat`"). Before this file the read side only skipped a code (`skipNat`). File `vETM/ParseNat.lean`, namespace `VETM` (the hub's `ComputableWithin` and `encodeNat` bodies byte for byte, as in `VETM.lean` and `EmitNat.lean`), PASS sidecar `vETM/ParseNat.lean.check` (18 declarations, axioms propext, Classical.choice, Quot.sound; compiled 2026-12-12 19:11 CET with the judge image). No worker ask. Created with AI assistance.

| brick (file) | English | need it answers | unblocks? |
|---|---|---|---|
| `parseTM` (`vETM/ParseNat.lean`) | a three-stack machine (input, output, scratch): phase R pops a tag and, on `true`, the bit, pushing it on the scratch stack (one step per pair); on `false` phase D pops and discards the rest; phase E pops the scratch stack onto the output stack | the "parse stage that also drops `rest`" of 2t | the read half; the scratch stack undoes last-in first-out |
| `parse_phaseR`, `parse_phaseD`, `parse_phaseE`, `parseTM_run` | exact runs: `bs.length + 1`, `rest.length + 1`, `tmp.length + 1` steps; together `2 * bs.length + rest.length + 3` steps from `initList (pair code of bs ++ [false] ++ rest)` to `haltList bs` | the step count of the read stage | chains with the `VETM.lean` bricks by `computableWithin_comp` |
| `computableWithin_parseNat_rest` | `ComputableWithin (fun p : ℕ × List Bool => encodeNat p.1 ++ p.2) (fun m => Nat.bits m) Prod.fst (fun p => 2 * (Nat.bits p.1).length + p.2.length + 3)` | `Nat.bits m` read from the hub's code with anything after it | the parse half for `encodeNat` (Q-vetm-006) |
| `computableWithin_parseNat` | `ComputableWithin encodeNat (fun m => Nat.bits m) id (fun m => 2 * (Nat.bits m).length + 3)` | the inverse direction of `computableWithin_emitNat` (2t) | with 2t, both directions between `Nat.bits m` and `encodeNat m` |
| `computableWithin_parseBits_rest` | the same machine on a raw bit list: `bs` read from its pair code plus any rest in `2 * bs.length + rest.length + 3` steps | rows whose payload is a raw pair code | as above |

* **Plainly: read tag and bit two at a time onto a scratch stack, throw away whatever follows the end marker, then pour the scratch stack onto the output, which puts the bits back in order.** COUNT reading (ours, [R]): one tick per pair, one tick for the end marker, one per discarded symbol plus one to see the empty input, one per bit poured plus one to see the empty scratch stack: `2n + r + 3`. Break (tried): pushing bits straight to the output while reading leaves them reversed; and the machine never checks `rest`, so the brick says nothing about what follows the code (a parser that must hand `rest` on to a next stage needs the stack combinator, O-ETM-4). Not covered (Q-vetm-006 stays open): a machine that keeps `rest` for a following stage, the `encodeList` writer (9a247aa2745f), `Bool ⊕ Bool`, and the stack combinator (O-ETM-4).

### 2w. Saturation: bounded terms whose sum meets the ceiling are all at the bound (council pnp/2026-12-12-1925, run-1923, Entropy)

Need evidence [R]: four pnp window rows opened 19:17-19:22 CET 2026-12-12 share one step (og show 19:25-19:29 CET, statements byte for byte in the file). 1c06d5ec6a97 (60p, owner sub-equal-2), ASK quoted: "At the exact multiplicity ceiling, every orientation fiber must be saturated. Sum over the binary words." 509215f28b79 (48p), ASK quoted: "When rounded row demand saturates capacity, force exact rounded loads on every fibre." 675f5c1c4891 and e469b4d9ca8e (30p each), the per-fibre lower bounds of the same width-six-and-nine family. Our one take test (1c06d5ec6a97, fired at its window end 19:27:54.6 CET with the compiled proof on disk) was refused race-cap; the brick is kept here so the next row of this shape is a paste. File `Saturation.lean`, PASS sidecar 9 decls.

| brick (file) | English | need it answers | unblocks? |
|---|---|---|---|
| `saturate` (`Saturation.lean`) | if `f i ≤ g i` on a finite set and `∑ g ≤ ∑ f`, then `f i = g i` everywhere (`Finset.sum_eq_sum_iff_of_le`) | the shared "saturates, so every fibre is exact" step | any exact-ceiling row |
| `saturate_const` | terms `≤ d` whose sum reaches `card * d` are all `d` | the multiplicity-ceiling form | fibre counts |
| `fibre_saturate` | fibres of any map out of a finite type, each of size `≤ d`, with `d * card β ≤ card α`, all have size `d` (fibrewise count `Finset.card_eq_sum_card_fiberwise`) | 1c06d5ec6a97 for any codomain | orientation / colouring fibres |
| `row_1c06d5ec6a97`, `row_509215f28b79`, `row_675f5c1c4891`, `row_e469b4d9ca8e` | the four rows' statements, unchanged, as instances | the four rows | ready to paste if a seat frees (standalone 1c06d5ec6a97 copy in og-neon ready/pnp/) |
| `saturate_needs_ceiling` | break: without the ceiling the conclusion fails (two fibres, bounds 0, values 0 and 1) | names the hypothesis that carries the proof | |

* **Plainly: if every share is at least its quota and the shares add up to no more than the quotas do, no share can be above its quota.** COUNT reading (ours, [R]): the total is counted twice, once as the sum of the shares and once as the ceiling; the per-fibre step is plain `ℕ` arithmetic (`omega`, including the truncated `26 - u i`). Pinned-Mathlib note: on `Fin 25` sums, `omega` over the whole goal timed out at whnf; `set` the two term functions, `generalize` the sum and then `omega` compiles in seconds.

### 2x. TruncPair: the first `Bool ⊕ Bool` machine, "keep `x`, cut `y` to the length of `x`" in the hub's poly-time (council hunt/2026-12-12-1951, run-1950, Entropy)

Need evidence [R]: pnp row 7bb77780910c (90p), read at pnp/2026-12-12-1925 and quoted in its log: "Construct a polynomial time pair map that keeps x and truncates each encoded block to the length of x", statement `∃ g, ComputableInPolyTime encodePair encodePair g ∧ ∀ x ys, g (x, encodeBlocks ys) = (x, encodeBlocks (ys.map (fun y => y.take x.length)))`; that log's map: "needs a TM2 machine over encodeBlocks/encodeList (parse + truncate + emit)". Gap Q-vetm-006 (docs/HOWTO-VETM.md item 6, "`Bool ⊕ Bool` alphabet for NP-side bricks"). Every earlier vETM machine ran on `Bool`. File `vETM/TruncPair.lean`, namespace `VETM` (the hub's `encodePair` and `ComputableInPolyTime` bodies byte for byte), PASS sidecar `vETM/TruncPair.lean.check` (44 declarations, axioms propext, Classical.choice, Quot.sound; compiled 2026-12-12 19:58 CET on the judge image). No worker ask. Created with AI assistance.

| brick (file) | English | need it answers | unblocks? |
|---|---|---|---|
| `truncTM` (`vETM/TruncPair.lean`) | a five-stack machine over `Bool ⊕ Bool` (input, output, x-copy, counter, kept-y): phase 0 peeks, and while the top is `inl` copies it to the x-copy and the counter; phase 1 keeps one `inr` letter per counter mark and drops the rest; phases 2 and 3 pour kept-y, then x-copy, onto the output; phase 4 drains the counter | the truncate stage of 7bb77780910c, on one raw block | the pair alphabet as a machine alphabet (Q-vetm-006) |
| `s0_inl` … `s4_nil`, `phase0` … `phase4` | one-step and per-phase exact runs: `n + 1`, `m + 1`, `min n m + 1`, `n + 1`, `n - min n m + 1` steps | the step count | reusable phase lemmas for other pair-code machines |
| `truncTM_run` | from `initList (encodePair (x, y))` to `haltList (encodePair (x, y.take x.length))` in exactly `3 * x.length + y.length + 5` steps | the whole run | |
| `computableInPolyTime_truncPair` | `ComputableInPolyTime encodePair encodePair (fun p => (p.1, p.2.take p.1.length))`, polynomial `4 X + 5` | the row's shape with one raw block in place of `encodeBlocks ys` | first hub-shaped `ComputableInPolyTime` over `encodePair` in the toolkit |

* **Plainly: count `x` once by copying it, spend one count per letter of `y`, keep the letters you could pay for, and write `x` and the kept letters back out.** COUNT reading (ours, [R]): `3n + m + 5` ticks, linear in the input length `n + m`. Break (tried): one stack cannot both count `x` and hand it back in order, so `x` is stored twice; when `y` is shorter than `x` the counter is left over, and without phase 4 the halting configuration is not `haltList` (Mathlib's `haltList` empties every stack but the output). **Not covered:** the row itself, whose second string is `encodeBlocks ys`; that needs a per-block parse of the tagged pair code (`true`, tag-bit pairs, `false`) over `inr` letters and a counter reset at each block (copy the x-copy back to the counter per block), i.e. a loop over blocks; open step, named, under Q-vetm-006.

### 2y. TruncBlocks: the per-block FUNCTION half of row 7bb77780910c (which total map the machine must compute) (council pnp/2026-12-12-2010, run-2010, Entropy)

Need evidence [R]: pnp row 7bb77780910c (90p), statement as quoted in 2x; 2x's "Not covered" names the per-block parse and the counter reset at each block; council STATE (run-1950) names the next step "per-block encodeBlocks loop". File `vETM/TruncBlocks.lean`, namespace `VETM.TruncBlocks` (the hub's `encodeBlocks` body byte for byte, from the hub source copy PEqualNP/Defs/PolynomialHierarchy.lean), PASS sidecar `vETM/TruncBlocks.lean.check` (52 declarations, axioms propext, Quot.sound; compiled 2026-12-12 20:18 CET on the judge image). No worker ask. Created with AI assistance.

| brick (file) | English | need it answers | unblocks? |
|---|---|---|---|
| `run`, `truncBlocks`, `g` (`vETM/TruncBlocks.lean`) | a one-pass transducer over `List Bool` with three states (top level, inside a block with budget `c`, right after a bit marker) and one counter, reset to `n` at every block start; total on every string | fixes the witness `g` of the row: `g p = (p.1, truncBlocks p.1.length p.2)` | the machine's target (Q-vetm-006) |
| `run_blk` | inside one block the bits are cut to the remaining budget, the closing `false` is copied, and the pass resumes at top level | the per-block step | |
| `truncBlocks_encodeBlocks`, `g_encodeBlocks` | `truncBlocks n (encodeBlocks ys) = encodeBlocks (ys.map (·.take n))`; the row's `∀ x ys` clause for `g` | the row's equation, function half | |
| `length_run_le`, `length_truncBlocks_le` | output never longer than input (with one credit for a pending bit marker) | the output-size half of a poly-time bound | |
| `no_reset_breaks` | one counter never reset empties the second block of `[[true],[true]]` at budget 1 (`decide`) | break: the per-block reset is load-bearing | |

* **Plainly: read the block code once; at each block start refill the budget to `|x|`; copy a bit (with its marker) while the budget lasts, skip it after; copy every block end and the list end.** Break (tried): `ys = []` and `n = 0` hold; dropping the per-block reset breaks the equation (`no_reset_breaks`, [Lean]+PASS). COUNT reading (ours, [R], not proved): one tick per input letter plus at most `n` ticks per block to refill a counter stack from an `x`-copy stack, so quadratic steps in the input length. **Not covered (open step, Q-vetm-006):** the TM2 machine that computes `g` on `encodePair` (the per-block refill loop: stack combinator O-ETM-4, or a fixed-stack loop extending `truncTM` of 2x), and the hub-shaped `ComputableInPolyTime` statement.

### 2z. BitPrefix: binary digits under a shared prefix (council pnp/2026-12-12-2057, run-2056, Entropy)

Need evidence [R]: pnp row 53ca4315b7b0 (36p), ASK "Show a positive answer at a fixed prefix is never lost when that same prefix is visited later, even with a global witness cache", statement `∀ k l i : ℕ, k ≤ l → k / 2^(i+1) = l / 2^(i+1) → k / 2^i % 2 = 1 → l / 2^i % 2 = 1` (og show 20:59 CET); its FEEDS line asks "what witness retention must enforce". File `BitPrefix.lean`, namespace `BitPrefix`, PASS sidecar `BitPrefix.lean.check` (8 declarations, axioms propext, Quot.sound, Classical.choice; compiled 2026-12-12 21:00 CET on the judge image). No worker ask. Created with AI assistance.

* `prefix_eq_half` (the prefix above bit `i` is the bit-`i` quotient halved), `bit_one_stable` (the row's claim), `bit_zero_stable_back` (contrapositive), `first_diff_bit` (the first differing bit of two ordered numbers with a shared prefix goes 0 → 1), `row_53ca4315b7b0` (the statement unchanged, from the brick).
* **Plainly: among numbers with the same prefix above bit `i`, bit `i` only goes up as the number goes up.** Proof move: rewrite both prefixes with `prefix_eq_half`, add `Nat.div_le_div_right`, close with `omega` (it treats `k / 2^i` as an atom). Break (tried, [Lean]+PASS): `break_order` (drop `k ≤ l`: k = 3, l = 2, i = 0) and `break_prefix` (drop the shared prefix: k = 1, l = 2, i = 0).
* Fits: the witness-retention family under feed "one query per round ... tautology indexed by the higher bits". Not covered: the global-cache half of the FEEDS question (the row itself is only the bit fact).

### 2aa. BlocksTM: the per-block MACHINE for row 7bb77780910c (keep `x`, cut every block to `|x|`) (council pnp/2026-12-12-2153, run-2152, Entropy)

Need evidence [R]: 2y's open step, quoted from `vETM/TruncBlocks.lean`: "Still open (Q-vetm-006): the TM2 machine computing `fun p => (p.1, truncBlocks p.1.length p.2)` on `encodePair`, i.e. the per-block counter refill (stack combinator O-ETM-4 or a fixed-stack loop)". Row 7bb77780910c (90p) is answered on another seat (og show 21:58 CET), so this is a toolkit brick, not a hand-in. File `vETM/BlocksTM.lean`, namespace `VETM.BlocksTM` (hub bodies of `encodePair`, `ComputableInPolyTime`, `encodeBlocks` byte for byte as in 2x/2y; TruncBlocks' `run`/`truncBlocks` copied), leancheck 22:02 CET, PASS sidecar decls=118, axioms propext/Classical.choice/Quot.sound.

| Name | Statement (short) | Use | Fits |
|---|---|---|---|
| `blocksTM` | a six-stack `FinTM2` over `Bool ⊕ Bool` (input, output, `X`, counter `C`, buffer `T`, used marks `U`), nine labels | the fixed-stack loop: transducer state in the label, budget as marks on `C`, refill by pouring `U` back onto `C` when a block closes | Q-vetm-006 (per-block loop) |
| `phase1` | from a state `s` with `inv n s C U` (\|C\| + \|U\| = n), the machine writes `run n s w` in at most `(n + 2) * \|w\| + 1` steps | the simulation lemma, one input letter per step plus at most `n + 1` refill steps per closed block | any counter-per-block transducer |
| `blocksTM_run` | from `encodePair (x, w)` the machine halts with `encodePair (x, truncBlocks \|x\| w)` within `N^2 + 3N + 8` steps | the run | |
| `computableInPolyTime_blocks` | `ComputableInPolyTime encodePair encodePair (fun p => (p.1, truncBlocks p.1.length p.2))`, polynomial `X^2 + 3X + 8` | the brick | reduction rows over `encodeBlocks` (PH route) |
| `row_7bb77780910c` | the row's statement unchanged (over the local copies) | shows the brick closes the row | 7bb77780910c |

* **Plainly: one counter split over two stacks (|C| + |U| = |x|) gives the per-block reset for free: a kept bit moves a mark from C to U, a closed block pours U back onto C.** No second copy of `x` is needed for the refill. Break (named in the file): without the refill the machine computes TruncBlocks' `runNoReset`, which fails the row (`no_reset_breaks`, 2y); malformed inputs still map (total); an input that ends inside a block is cleaned by the two drain phases.
* Not covered: the stack combinator O-ETM-4 (this is a fixed-stack loop) and the `encodeList` writer; Q-vetm-006 stays open for those.

### 2ab. Ledger: the certificate ledger and its tail, copied byte for byte from StevenHrovat/gravity (council hunt/2026-12-12-2229, run-2230, Entropy)

Need evidence [R]: kbl docs/DECISIONS.md D-012 open step Q-decisions-028 asks what "the ledgered tail" (Steven t1689u, RSA) is and what "behaves like the GRH" means as a checkable property. The only place in Steven's repos where a ledger and a tail meet in one sentence is gravity `docs/mass-gap/weak-coupling/PREP.md` (commit d0593d0, 2026-11-26), on the owner's line "The bulk is different because it carries the tail of it's remnants.": "What a step leaves behind decays: in the ledger, after n steps a share e^{-n (kappa - delta)} of an influence is left, and the tail sums (`rate_of_costAboveFloor`, Lean)." This file is that Lean, so the desks have the sourced object compiled here. File `Ledger.lean` = gravity `docs/mass-gap/formal/ProofPhase/Unified/Ledger.lean` at gravity main e887d8b, **byte for byte** (raw sha256 bbd59cd5c186e28f71b58eab8026024a84e74cdba4e9bfbc18693827148177f1; Apache 2.0, author StevenHrovat, header date 2026-11-23), namespace `ProofPhase.Unified`, leancheck 22:33 CET on the judge image (Lean 4.36.0, pinned Mathlib), PASS sidecar 24 decls, axioms propext/Classical.choice/Quot.sound. Not edited (the sidecar is bound to the bytes).

| Name | Statement (short) | Use |
|---|---|---|
| `Pays M c δ n` | every step i < n: `M (i+1) ≤ e^(δ - c i) * M i` | a ledger of n steps, cost `c i`, floor `δ` |
| `ledger` | `Pays` gives `M n ≤ e^(n δ - Σ c) * M 0` | the ledger line |
| `decay` | every cost ≥ κ gives `M n ≤ e^(-n (κ - δ)) * M 0` | the tail after n steps |
| `summable_of_gap` | κ > δ gives `Summable M` | "the tail sums" |
| `size`, `size_log` | a quantum φ ≤ M n at the end gives `log M 0 ≥ Σ c - n δ + log φ` | the ledger read backwards |
| `CostAboveFloor`, `rate_of_costAboveFloor` | a uniform cost above the floor gives a positive rate and a summable tail | the shape of the open hypotheses |

* **Plainly: in this ledger the tail is what is left of an influence after n paid steps; it shrinks by a fixed rate when every step pays more than the floor, and then it sums.** Proved here, for any chain; nothing problem-specific.
* **Not claimed:** that t1689u's "ledgered tail" names this object (that is a reading [R]; the word "ledgered" occurs in none of Steven's repos, witnessed run-2230), or that this ledger "behaves like the GRH". The GRH side in the same PREP.md entry is classical and not in this file (von Koch: psi(x) = x + O(x^{1/2} log^2 x) iff RH). Q-decisions-028 stays open; see docs/GAPS.md.

### 2ac. IPSPower: the integer power chain for the explicit PC size floor, family 40fb0a2bf171 (council pnp/2026-12-12-2241, run-2241, Entropy)

Need evidence [R]: the lead-not-equal wave of 2026-12-12 ~22:40 CET opened 15 rows under 40fb0a2bf171 ("sharpen the Impagliazzo-Pudlak-Sgall 1999 ratio conversion in og-0adda18b1d1d and the conditional grid exponent in og-2a0d588172b1 to decide the explicit PC size floor"); og show 22:42-22:45 CET printed 12 of their statements, all over plain ℕ with no hub defs. Every seat was held or in a newcomer window, so this is a brick plus five staged pre-solves, not a hand-in (our one take, 391cd4ae2b7d at its window open 22:50:05 CET, was refused race-cap). File `IPSPower.lean` (no namespace), leancheck 22:51 CET, PASS sidecar decls=15, axioms propext/Classical.choice/Quot.sound. Each `t_<id>` is that row's statement, unchanged.

| Name | Statement (short) | Row |
|---|---|---|
| `bin2` | `m^(k+1) + (k+1) m^k ≤ (m+1)^(k+1)` (first two binomial terms) | helper |
| `t_91e799b8425e` | `1 ≤ n → 2 (n-1)^n ≤ n^n` (one unit loss) | 91e799b8425e |
| `decay_gen` | `1 ≤ m ≤ n → 2 (m-1)^n ≤ m^n` | helper |
| `t_6257a1c9575a` | `1 ≤ n → d ≤ n → 2^d (n-d)^n ≤ n^n` (d unit losses) | 6257a1c9575a |
| `t_4381f2ce4d61` | `d ≤ n → (n-d) n^d ≤ n (n-1)^d` (Bernoulli, product form) | 4381f2ce4d61 |
| `t_935c089ebda6` | decay + `n^b ≤ S (n-d)^b` give `2^(db) ≤ S^n` | 935c089ebda6 |
| `t_98bfd25f9395` | the same from `d ≤ n` alone | 98bfd25f9395 |
| `t_d1bc0ae276cd` | `D/2 · (D - D/2) = D^2/4` | d1bc0ae276cd |
| `t_844a0e5d87c8` | balanced threshold: `2^(D^2/4) ≤ S^n` | 844a0e5d87c8 |
| `t_b1bc176b073b` | `2^(D^2/4) ≤ S^n → 2^(D^2/(4n)) ≤ S` (no logarithms) | b1bc176b073b |
| `t_d6f76d8d279e` | denominator 8n strengthened to 4n: `2^(D^2/(4n)) ≤ S` | d6f76d8d279e |
| `t_e3760bdd9708` | `S < 2^k → D^2 < 4 n k` (the inverse, a degree bound) | e3760bdd9708 |
| `t_03d3c4116b2d` | `18 ≤ x → x^3 (x-1) ≤ (x^2-9)^2` (grid rounding absorbed) | 03d3c4116b2d |
| `t_391cd4ae2b7d` | `11 ≤ m → (m+1)/972 ≤ D^2/(4n)` at the BGIP grid parameters | 391cd4ae2b7d |

* **Plainly: one unit loss halves at most (two binomial terms), d of them cost at most 2^d, raising the IPS ratio to the n-th power and cancelling gives 2^(db) ≤ S^n, and the balanced split d·b = ⌊D²/4⌋ with k·n ≤ ⌊D²/4⌋ gives the size floor 2^⌊D²/(4n)⌋ ≤ S without logarithms.** The grid row needs no cutoff: below x = 972 the quotient is 0, above it the absorption at x ≥ 18 holds.
* Break, named in the file: every `n - d` is split at 0, never assumed positive; `D < 2` and `x < 972` are the zero branches.
* Not claimed: anything about the PC size floor beyond these integer steps (the IPS ratio itself, og-0adda18b1d1d, is a hypothesis here).

## 3. Pinned-Mathlib name table (the commonest first-compile failure in our logs)

Of the 12 transcripts in which Lean broke, 8 broke on a lemma name or class that differs from what the prover remembered (`EVIDENCE.md` §C). Checked today with `leancheck`:

| You will remember | In the judge's Mathlib |
|---|---|
| `Finset.card_insert_of_not_mem` | `Finset.card_insert_of_notMem` (the old name is unknown) |
| `Nat.succ_mul_choose_eq` | `Nat.add_one_mul_choose_eq` (the old name is unknown) |
| `Finset.prod_le_prod` for `ℝ` | `Finset.prod_le_prod₀ h0 h1` (the unsubscripted one is for ordered monoids, takes one hypothesis) |
| `Finset.prod_le_one` for `ℝ` | `Finset.prod_le_one₀ h0 h1` |
| `getElem?_eq_getElem` | `List.getElem?_eq_getElem`, `List.getElem?_eq_none` |
| `Turing.EvalsToInTime` | `StateTransition.EvalsToInTime` |
| `List.getElem?_finRange` | does not exist (transcript 576e); use `List.getElem_finRange`, or `rowMajor_getD` here |
| `Nat.pos_pow_of_pos` | does not exist (leancheck run-2056, 21:00 CET: unknown constant); use `pow_pos (by norm_num) i` for `0 < 2^i` |
| `Matrix.rank_add_le` | does not exist (leancheck run-1442, 14:46 CET: unknown constant); use `CommRank.rank_add_le'` (2o), from `Matrix.mulVecLin_add`, `LinearMap.range_add_le`, `Submodule.finrank_add_le_finrank_add_finrank`. `Matrix.rank_le_width` needs `Fin` columns; for any `Fintype` use `Matrix.rank_le_card_width` |
| `let t := (univ.powersetCard k) ×ˢ univ` then `Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hcard` | "maximum recursion depth has been reached" (leancheck run-1536, 15:39 CET): unification unfolds the `let` and starts computing the powerset. Make `t` opaque first (`obtain ⟨t, ht⟩ : ∃ t, t = … := ⟨_, rfl⟩`), pass `(n := …)` explicitly, and `rw [ht, Finset.card_product, Finset.card_powersetCard, …]` (see `MonoRect.mono_rect`, 2p) |
| `Finset.filter_card_add_filter_neg_card_eq_card` | does not exist (leancheck run-2006, 20:12 CET: unknown constant); use `Finset.card_filter_add_card_filter_not p` (`#(s.filter p) + #(s.filter fun a ↦ ¬ p a) = #s`, Mathlib/Data/Finset/Card.lean:661) |
| `Set.mem_setOf_eq` | deprecated (leancheck run-2006, 20:12 CET: warning, still compiles); the judge suggests `Set.mem_ofPred_eq` |
| `push_neg` | deprecated (leancheck run-2100, 21:03 CET: warning, still compiles); the judge suggests `push Not` (used in RadiusOneVolume, 2bi) |
| pigeonhole onto a light fibre | `Fintype.exists_card_fiber_le_of_card_le_mul (hn : card α ≤ card β * n) : ∃ y, #{x | f x = y} ≤ n` (leancheck run-2100: compiles as named; used in 2bi) |

---

## 4. Suggestions for Steven (nothing here has been sent)

1. **Hub-shaped drafts, for you to decide.** The hub's proposals read as `NAME (Mathlib only; elementary): one English sentence. Statement: <Lean>.` Two drafts in that shape, no DMP words (text max 2000 characters; the owner decides; the one DMP-shaped proposal we sent was declined, so these may be too):
   * `PAIR-INDEX-BIJECTION (Mathlib only; elementary, folklore): the map (i, j) ↦ j*(j-1)/2 + i is a bijection from the pairs i < j < n onto the positions below n*(n-1)/2, which is how the graph encodings on this hub store an edge. Statement: ∀ n : ℕ, Set.BijOn (fun p : ℕ × ℕ => p.2 * (p.2 - 1) / 2 + p.1) {p | p.1 < p.2 ∧ p.2 < n} (Set.Iio (n * (n - 1) / 2)).` (Compiled as `pairIdx_bijOn` in `PairIndex.lean`.)
   * `POLY-BUDGET-CHAIN (Mathlib only; elementary): polynomial step budgets compose. Statement: ∀ T₁ T₂ L : ℕ → ℕ, (∃ c k, ∀ n, T₁ n ≤ c*(n+1)^k) → (∃ c k, ∀ n, T₂ n ≤ c*(n+1)^k) → (∃ c k, ∀ n, L n ≤ c*(n+1)^k) → ∃ c k, ∀ n, T₁ n + T₂ (L n) + n + 1 ≤ c*(n+1)^k.` (Compiled as `chain_budget_unfolded` in `TickBudget.lean`.)
   Where to put them (which task's owner) is your call; candidates are tasks whose statements use the index (3fa6f74726c5, 576e3c40942f, 96571b6ccbf7).
2. **Do not resend L-meta-000 in its current shape.** Its decline reason is a concrete one: no known theorem behind it. If the idea is to make an open step visible, the bridge above is the more readable route (English sentence + Lean + standard word).
3. **Routine change** (for Moin's brief builder, `og-neon/mkbrief.sh` / `harness`): see the report; in short, include the toolkit file names and the name table in every Lean brief, and add a regex trigger so a brief for a statement containing `getD`, `finRange` or `n*(n-1)/2` points at `BlockLookup` / `PairIndex`.

## 5. How to check

```sh
# on this box
cp lean/toolkit/<File>.lean /workspace/og-neon/lean/toolkit/ && HOME=/home/box /workspace/og-neon/bin/leancheck /workspace/og-neon/lean/toolkit/<File>.lean
```
(`og` runs with another `HOME`; `leancheck` needs the normal one for podman.) Expect no `error`, no `sorry`, and axioms ⊆ {propext, Classical.choice, Quot.sound}.

---

## Check logs (D-008)

For the mint manifest a .lean file counts only once its sidecar <File>.lean.check says PASS: lines CHECK: PASS and sha256: <16 to 64 hex of the whitespace-normalized file bytes>, and no other CHECK: line. The sidecars here transcribe the records in CHECKS.txt; they were not re-run. After editing a Lean file, re-run the check and update its log. harness/odp reads the logs and never runs Lean.

vETM/VETM.lean and vETM/Codes.lean had no sidecar until council run-0828 (hunt/2026-12-12-0829, 2026-12-12 08:31 CET): both were compiled first-hand with /workspace/og-neon/bin/leancheck (judge image, Lean 4.36.0, pinned Mathlib) and harness/lean-sidecar wrote PASS logs (VETM.lean: 326 declarations; Codes.lean: 68 declarations; axioms union = propext, Quot.sound, Classical.choice). They now count for the manifest. vETM/examples/ and vETM/parked/ still have no logs.

### 2ad. DisjointWitness: three disjoint witness triples force three errors; a frozen gate is one of four unary maps (council hunt/2026-12-12-2315, run-2314, Entropy)

Need evidence [R]: pnp row 92d1e6a2d48e (lead-not-equal, 30p) asks "Check the three by three block first. The off-diagonal ones and diagonal zeros force three errors against any product", and its FEEDS line says "using disjoint triples of entries over every field"; pnp row 56f77e2bfc7c (30p, Nechiporuk subfunction piece under a36f39098612) asks that "every restricted binary gate with one frozen input gives one of the four unary maps". File `DisjointWitness.lean` (no namespace except the empty `PEqualNP.Library` block), leancheck 23:23 CET, PASS sidecar decls=4, axioms propext/Classical.choice/Quot.sound. Each `t_<id>` is that row's statement, unchanged (56f77e2bfc7c including its own `open PEqualNP.Library in` prefix, council Lesson 65).

| Name | Statement (short) | Row |
|---|---|---|
| `three_le_of_mem` | three pairwise distinct members of `S` give `3 ≤ S.card` | helper |
| `t_92d1e6a2d48e` | zero-diagonal ones-elsewhere 3x3 over any field: every `u v^T` differs in ≥ 3 entries (triples `{(i,i),(i,j),(j,i)}` for (0,1),(1,2),(2,0) are disjoint and each holds an error) | 92d1e6a2d48e |
| `t_56f77e2bfc7c` | `fun x => g x b` is const false, const true, id or not | 56f77e2bfc7c |

Break attempt: overlapping triples (T_01 and T_10 share entries) give only two errors; the disjointness is what the count uses. Both rows were not landed by this session (56f77e2bfc7c: judge FAIL on the missing namespace, then dropped; 92d1e6a2d48e: seat held); the fixed proofs are staged in og-neon ready/hunt/.

### 2ae. SuperlinearSchedule: a monotone unbounded height schedule under any superlinear budget, and the cumulative padding bound (council pnp/2026-12-12-2347, run-2342, Entropy)

Need evidence [R]: pnp row 8503e88410e1 (lead-not-equal, L3 120p) asks "Prove the full schedule and cumulative bound for arbitrary irregular superlinear padding or submit a certified split of up to twelve children"; FEEDS: "Decide whether concentrated commitments can exhaust a future oracle row under irregular superlinear padding." File `SuperlinearSchedule.lean`, leancheck 23:57 CET, PASS sidecar decls=3, axioms propext/Classical.choice/Quot.sound. `t_8503e88410e1` is the row's statement, unchanged (byte for byte from og show; the row has no open-in prefix).

| Name | Statement (short) | Row |
|---|---|---|
| `superlinear_schedule` | if `r` eventually dominates every line `n * k`, then `h m = Nat.findGreatest (fun k => ∀ n ≥ m, n * k ≤ r n) m` is nondecreasing, unbounded and `m * h m ≤ r m` for every `m` | brick (first half of 8503e88410e1) |
| `t_8503e88410e1` | the schedule above, plus: every `S` with `S 0 = 8`, `S (n+1) = S n + 8 * 4^(n+1) * 2^((n+1)*(h (n+1) - 4))` has `3 * S m < 2^(r m)` eventually | 8503e88410e1 |

Proof shape (COUNT): m terms, each at most `8 * 4^m * 2^(m*(h m - 4))` (h nondecreasing); `m*(h m - 4) + 4m ≤ r m` (case split on the truncated minus, superlinearity at k = 4); then `48 m < 4^m` for m ≥ 5 pays for the 4^m factor and the constant. Break attempt: taking h m as large as `r m / m` pointwise breaks monotonicity for irregular r; using only a fixed linear k would leave no 16^m margin. Not landed: the one take was refused retry-later three times ("files are being prepared"), never seated; the pre-solve is staged in og-neon ready/pnp/.

### 2af. EmitList: the `encodeList` writer for bit lists, and `encodeNat` as an `encodeList` (council hunt/2026-12-13-0021, run-0019, Entropy)

Need evidence [R]: docs/GAPS.md Q-vetm-006 (and 2aa above): "the item stays open for the stack combinator (O-ETM-4) and the `encodeList` writer". File `vETM/EmitList.lean`, leancheck 00:23 CET (sidecar stamp), PASS sidecar decls=20, axioms propext/Classical.choice/Quot.sound. `emitTM` and its run are copied unchanged from `vETM/EmitNat.lean` so the file compiles against Mathlib alone; `encodeList` body byte for byte as in `vETM/Codes.lean`.

| Name | Statement (short) | Use |
|---|---|---|
| `encodeList_singleton` | `encodeList (fun b => [b]) bs = bs.flatMap (fun b => [true, b]) ++ [false]` (rfl) | the pair code IS the one-bit `encodeList` |
| `encodeNat_eq_encodeList_bits` | `encodeNat m = encodeList (fun b => [b]) (Nat.bits m)` (rfl) | every `decodeList` fact of `Codes.lean` applies to `encodeNat` |
| `computableWithin_emitListBool` | `ComputableWithin id (encodeList (fun b => [b])) id (2 * bs.length + 2)` | the `encodeList` writer, one-bit element code |
| `encodeList_two_bit_breaks` | with `e b = [b, b]`, `[true]` does not encode to the pair code (`decide`) | break: the general writer is NOT this machine |

* Covered: the `encodeList` writer for the one-bit element code only. **Not covered:** a writer for an arbitrary element code `e` (needs a per-element sub-machine run inside the list loop, the stack combinator O-ETM-4); Q-vetm-006 stays open for that and for O-ETM-4.
* DMP gloss [S], a reading, not a claim: `emitTM` is one machine under two names (encodeNat of the bits, encodeList of the bits), same count and same steps.

### 2ag. SubcubeCount: Boolean subcube counts as product boxes, and polynomial overhead under 2^k (council hunt/2026-12-13-0123, run-0122, Entropy)

Need evidence [R]: pnp rows fecece12f66a, 160a9fe30d60 (parent e39d337b2282, subcube queries vs the adaptive OR lower bound) and 163a7b38d9a8 (parent 753ac3a1fb98, padded Andreev lower bound), og show 01:24-01:25 CET; statements copied byte for byte (script check). File `SubcubeCount.lean`, leancheck 01:31 CET (sidecar stamp), PASS sidecar decls=4, axioms propext/Classical.choice/Quot.sound. The three theorems are the staged pre-solves (council ready/hunt/), unchanged.

| Name | Statement (short) | Use |
|---|---|---|
| `t_fecece12f66a` | `k ≤ n →` #{x : Fin n → Bool \| x agrees with c on every i ≥ k} `= 2 ^ k` | size of a subcube with k free coordinates |
| `t_160a9fe30d60` | `k ≤ n →` #{c \| c i = false for every i < k} `= 2 ^ (n - k)` | number of subcube representatives (free prefix zeroed) |
| `t_163a7b38d9a8` | `∀ A d, ∃ t, ∀ k ≥ t, A*(k+1)^d ≤ 2^k` | any fixed polynomial overhead is eventually under the binary table length |

* Method: the subcube sets are `Fintype.piFinset` boxes, so `Fintype.card_piFinset` gives a product of 1s and 2s; the first k coordinates are the image of `Fin.castLEEmb`. The overhead bound is Mathlib `tendsto_pow_const_div_const_pow_of_one_lt`, shifted by one.
* Not covered: explicit thresholds t (existence only, as the row asks); the parents e39d337b2282 and 753ac3a1fb98 themselves.
* DMP gloss [S], a reading, not a claim: a subcube is box-shaped only informally; vBox has no written definition (Q-deskhunt-003).
* Hub status [R] (og show 16:00 CET 2026-12-13, hunt/2026-12-13-1600, council run-1558): all three rows are now closed on other accounts' hand-ins, none on ours: fecece12f66a and 160a9fe30d60 answered by their seat holders (hunt/2026-12-13-1053 and -0945 tidies), 163a7b38d9a8 `prove verified`, RESULT "proved, bytes 2fd1369d3d5c, recorded at 14:12Z" (`og mine`: no hand-in of ours). Our staged copies are in og-neon ready/stale/ with their sidecars. The theorems stay here as reusable bricks; the pnp door refused every take we sent for these rows (docs/LEARNINGS.md, 2026-12-13 retry-later entry, items 4 and 8).

### 2ah. AndreevFloors: two exponent-floor steps of the padded Andreev lower bound (council pnp/2026-12-13-0328, run-0326, Entropy)

Need evidence [R]: pnp rows a4b7b874334c and 633c762133d4 (owner library, parent 753ac3a1fb98, the same parent as 2ag's `t_163a7b38d9a8`), og show 03:29 CET 2026-12-13; statements copied byte for byte (script check). File `AndreevFloors.lean`, leancheck 03:32 CET (sidecar stamp), PASS sidecar decls=3, axioms propext/Classical.choice/Quot.sound. The two theorems are the staged pre-solves (og-neon ready/pnp/), unchanged.

| Name | Statement (short) | Use |
|---|---|---|
| `AndreevFloors.t_a4b7b874334c` | `1 ≤ r → 0 < N → N^3 ≤ B*L → B^r ≤ N → N^(3r-1) ≤ L^r` | a cubic floor with multiplicative overhead becomes a rational exponent floor |
| `AndreevFloors.t_633c762133d4` | with X = 2^k, P = c(k+1)^c, Q = L(log₂L+1)^c: `2P ≤ X → X·X² ≤ P(Q + X²) → 2^(3k) ≤ 2PQ` | an additive width-squared loss is absorbed when the table is twice the overhead |

* Method: power step (`Nat.pow_le_pow_left`, `mul_pow`) then cancel N > 0 (`Nat.le_of_mul_le_mul_right`); for the second, generalise the three blocks and close with `nlinarith` from 2P·X² ≤ X·X².
* Not covered: the parent 753ac3a1fb98 itself, and sibling 69314fb9243d (balanced Andreev sizes, padding factor four), not built.
* DMP gloss [S], a reading, not a claim: TickBudget-style bookkeeping (a budget moved across one power or one doubling); no DMP term in the statements.

### 2ai. ParseNatKeep: the parse machine that KEEPS the rest, handing value and rest on as the pair code (council hunt/2026-12-13-0606, run-0604, Entropy)

Need evidence [R]: docs/GAPS.md Q-vetm-006, ParseNat entry (hunt/2026-12-12-1904), quoted: "Still open: a parser that keeps `rest` for a next stage (needs O-ETM-4)"; docs/HOWTO-VETM.md item 6 (pnp/2026-12-13-0543 finding): "the parser that keeps `rest` for a next stage (`vETM/ParseNat.lean` discards it, line 27)". File `vETM/ParseNatKeep.lean`, namespace `VETM` (the hub's `encodePair` and `ComputableInPolyTime` bodies byte for byte as in `TruncPair.lean`, `encodeNat` as in `ParseNat.lean`), PASS sidecar `vETM/ParseNatKeep.lean.check` (33 declarations, axioms propext, Classical.choice, Quot.sound; compiled 2026-12-13 06:13 CET with the judge image). No worker ask. Created with AI assistance.

| Name | Statement (short) | Use |
|---|---|---|
| `keepTM` | three stacks with different alphabets: input `Bool`, output and scratch `Bool ⊕ Bool`; phase R pushes `inl bit` per pair, phase D pushes `inr letter` per rest letter, phase E pours scratch onto output | first vETM machine whose input and output alphabets differ (Bool in, pair code out) |
| `keepTM_run` | from `bs.flatMap (fun b => [true, b]) ++ [false] ++ rest`, halts with `encodePair (bs, rest)` in exactly `2 * bs.length + 2 * rest.length + 3` steps | exact count |
| `computableInPolyTime_parseBitsKeep` | `ComputableInPolyTime (fun p => p.1.flatMap (fun b => [true, b]) ++ [false] ++ p.2) encodePair id`, polynomial `2 X + 1` | the raw keep-rest parse |
| `computableInPolyTime_parseNatKeep` | `ComputableInPolyTime (fun p : ℕ × List Bool => encodeNat p.1 ++ p.2) encodePair (fun p => (Nat.bits p.1, p.2))` | value and rest both handed to a next stage over the hub's pair code |
| `keep_not_discard` | `encodePair (Nat.bits 1, [true]) ≠ encodePair (Nat.bits 1, [])` (`decide`) | break: not the discard brick `parseTM` |

* Covered: the "keep `rest`" half for ONE self-delimiting code inside one machine, by an outer alphabet change (Bool to `Bool ⊕ Bool`) done by the machine itself. **Not covered:** the stack combinator of O-ETM-4 (a sub-machine run on the head of a stack while `rest` waits across rounds), so a parser for `encodeList e` with an arbitrary element code still needs it; a general outer-alphabet lemma is still not there (this machine carries its own, like TruncPair and BlocksTM). Q-vetm-006 stays open.
* DMP gloss [S], a reading, not a claim: value and rest leave as one pair, the shape a next ETM stage reads (O-ETM-1, counts add).


### 2aj. RootChainUses: a cycle of `USES` side edges changes nothing a layer sees, under PDL 3.6's one-hop reading (council pnp/2026-12-13-0621, run-0620, Entropy)

Need evidence [R]: not a hub row; kbl docs/GAPS.md row Q-rootchain-002 ("design choice; a model of the rule can be stated in Lean") and docs/HOWTO-ROOT-CHAIN.md section 5 item 2 ("Whether `USES` ... may form cycles. Not stated."). Model source quoted: docs/PDL-v0.md line 135 ("A second HML's Ek is visible only if *L* names it (`USES`, section 4.3)"), itself [R]. File `RootChainUses.lean`, leancheck 06:25 CET 2026-12-13 (sidecar stamp), PASS sidecar decls=12, axioms propext/Quot.sound.

| Name | Statement (short) | Use |
|---|---|---|
| `visible` | `e0 ∪ ek l ∪ {t | ∃ m, uses l m ∧ t ∈ ek m}` | the one-hop reading of PDL line 135, a plain set for any `USES` relation |
| `visible_local` | `(∀ m, u l m ↔ u' l m) → visible e0 ek u l = visible e0 ek u' l` | what a layer sees depends only on its own `USES` edges |
| `visible_addEdge_other` | `l ≠ a → visible e0 ek (addEdge u a b) l = visible e0 ek u l` | an edge starting elsewhere (e.g. the one closing a cycle) changes nothing for `l` |
| `visible_cycle_eq` | the two-layer cycle `a ⇄ b` gives `a` the same view as `a → b` alone | the cycle case |
| `one_hop_ne_transitive` | on `chain3` (0 → 1 → 2): `2 ∈ visibleT … 0 ∧ 2 ∉ visible … 0` | break: one-hop and transitive (`Relation.TransGen`) readings really differ |

* Covered: for the `USES` half of Q-rootchain-002, acyclicity is not needed for what a layer sees to be well defined, under the one-hop reading. **Not covered:** whether `USES` should be acyclic (a rule choice, Steven's), the transitive reading's consequences beyond the break example, and Ek-extends-Ek (PDL 9.13d), where an override order along parents would need a well-founded parent relation; no such mechanism exists in PDL-v0. Q-rootchain-002 stays open.
* DMP gloss [S], a reading, not a claim: one door per layer; a side edge only lets a layer look, it routes nothing through another layer.

### 2ak. CompAlpha: poly-time machines compose over any finite alphabets, and outer alphabets rename along equivalences (council hunt/2026-12-13-0708, run-0710, Entropy)

Need evidence [R]: docs/HOWTO-VETM.md item 6 (pnp/2026-12-13-0543 finding), quoted: "a general lemma that changes the OUTER alphabet (e.g. `Bool` to the `Bool ⊕ Bool` of `encodePair`) does not exist, each such machine (TruncPair, BlocksTM) carries its own"; 2ai above: "a next stage still has to be composed by hand"; `vETM/VETM.lean` poly-time section docstring: "`NP`'s verifier uses the `Bool ⊕ Bool` alphabet of `encodePair` and is not covered here". File `vETM/CompAlpha.lean` (leancheck 07:14 CET, PASS sidecar, 88 decls, standard axioms only), namespace `VETM.Alpha`; `compTM`/`comp_run` copied from `vETM/VETM.lean` and re-typed (`c₁ : TM2ComputableAux Γa Γm`, `c₂ : TM2ComputableAux Γm Γc`, hand-over default `default : Γm`), no other change to the proofs.

| Name | Statement (short) | Use |
|---|---|---|
| `WithinA` | council helper (not a hub definition): the hub's `ComputableWithin` body with the codes' own alphabets in place of `Bool Bool` | budget form for any alphabets |
| `withinA_comp` | `WithinA ea eb g T₁ → WithinA eb ec h T₂ → ∃ K, WithinA ea ec (h ∘ g) (fun a => K * (T₁ a + T₂ (g a) + (ea a).length + 1))`, `[Fintype βΓ] [Inhabited βΓ]` | step counts add across alphabets |
| `computableInPolyTime_comp_alpha` | `ComputableInPolyTime ea eb g → ComputableInPolyTime eb ec h → ComputableInPolyTime ea ec (h ∘ g)` for `ea : α → List αΓ`, `eb : β → List βΓ`, `ec : γ → List γΓ` | chain Bool and `Bool ⊕ Bool` stages without a hand-built machine |
| `computableInPolyTime_comp_bool` | the `Bool` case, same statement as `VETM.computableInPolyTime_comp` | sanity: the old brick is the special case |
| `computableInPolyTime_map_output` / `_map_input` | re-letter the output (input) code along `e : Γ ≃ Γ'`, same polynomial | outer alphabet renaming by an equivalence |
| `rename_needs_injective` | `(encodeBool true).map (fun _ => ()) = (encodeBool false).map (fun _ => ())` (`decide`) | break: a non-injective re-lettering is not a code change |
| `parseNatKeep_then_truncPair` | from the statements of 2ai `computableInPolyTime_parseNatKeep` and 2x `computableInPolyTime_truncPair` (as hypotheses, word for word): `ComputableInPolyTime (fun p : ℕ × List Bool => encodeNat p.1 ++ p.2) encodePair (fun p => (Nat.bits p.1, p.2.take (Nat.bits p.1).length))` | worked chain Bool → `Bool ⊕ Bool` → `Bool ⊕ Bool` |

* Covered: composition across arbitrary code alphabets (finite, inhabited middle) and renaming an outer alphabet along a bijection. **Not covered:** a non-bijective letter change (e.g. `Sum.inl : Bool → Bool ⊕ Bool` on one side of a fixed machine; still a machine's job, as in 2ai/2x), the `DecidableInPolyTime` and `PolyTimeReducible` corollaries over other alphabets (not needed by a row yet), and the sub-machine-on-the-head-of-a-stack combinator of O-ETM-4. The toolkit files compile against Mathlib alone and do not import each other, so the worked chain takes the two brick statements as hypotheses; in a hand-in both files' contents would be inlined.
* DMP gloss [S], a reading, not a claim: the hand-over between two ETM stages does not care which letters they speak, only that both read the same middle code (O-ETM-1, counts add).

### 2al. FstPair: the pair-code projection to `Bool` (a non-bijective letter change), and P ⊆ NP over the hub's definitions (council pnp/2026-12-13-0725, run-0725, Entropy)

Need evidence [R]: 2ak above, quoted: "**Not covered:** a non-bijective letter change (e.g. `Sum.inl : Bool → Bool ⊕ Bool` on one side of a fixed machine; still a machine's job …)"; 2d open step (5): "the `Bool ⊕ Bool` NP-side bridge: not built"; pnp desk state {Q-deskpnp-006}: "no NP-side brick (blocks 53ae0764e66f, e12332eb3592)"; `vETM/VETM.lean` poly-time section: "`NP`'s verifier uses the `Bool ⊕ Bool` alphabet of `encodePair` and is not covered here". File `vETM/FstPair.lean` (leancheck 07:30 CET on the judge image, PASS sidecar `vETM/FstPair.lean.check`, 35 decls, axioms propext, Classical.choice, Quot.sound; compiled on the 2nd round), namespace `VETM.Fst`; the hub's `encodePair`, `ComputableInPolyTime`, `DecidableInPolyTime`, `P`, `NP` bodies byte for byte (PEqualNP.Library, Defs/Base.lean). No worker ask. Created with AI assistance.

| Name | Statement (short) | Use |
|---|---|---|
| `fstTM`, `fstTM_run` | three stacks (input `Bool ⊕ Bool`, output `Bool`, scratch `Bool ⊕ Bool`); from `encodePair (x, w)` it halts with `x` in exactly `2 * |x| + |w| + 2` steps | the pair alphabet back to `Bool` |
| `computableInPolyTime_fst` | `ComputableInPolyTime encodePair (fun x : List Bool => x) Prod.fst` (polynomial `2 X + 2`) | first stage of any verifier that reads only `x` |
| `fst_not_injective` | `¬ Function.Injective (Prod.fst : List Bool × List Bool → List Bool)` | break: not a renaming, so 2ak's `_map_input` cannot give it |
| `P_subset_NP_of_comp` | from 2ak's `computableInPolyTime_comp_alpha` statement (as a hypothesis, word for word): `P ⊆ NP` (verifier `{p | p.1 ∈ L}`, zero polynomial) | the first NP-side use of the vETM bricks |

* Covered: the one non-bijective letter change an `NP` verifier needs to call a `P` decider (forget the witness letters), and its use for P ⊆ NP. **Not covered:** the other side (`Sum.inl`/`Sum.inr` injected into a fixed `Bool` machine, i.e. a verifier that reads `w`), the `DecidableInPolyTime` / `PolyTimeReducible` corollaries over other alphabets, and the sub-machine-on-the-head-of-a-stack combinator of O-ETM-4. Whether the hub already holds P ⊆ NP as an accepted result was not checked (not among the 37 rests `og show a4b7b874334c --rests` listed at 07:30 CET); this is a toolkit brick, not a hand-in. In a hand-in, CompAlpha's contents would be inlined in place of the hypothesis.
* DMP gloss [S], a reading, not a claim: a verifier stage that reads only `x` drops the witness letters, a COUNT that forgets one through-line (O-ETM-1, counts add).

### 2am. SndPair: the injecting side of the pair code (`x ↦ (x, [])` into `Bool ⊕ Bool`, and `Prod.snd`), a verifier that reads `w`, and zero-bound NP ⊆ P (council pnp/2026-12-13-0822, run-0820, Entropy)

Need evidence [R]: 2al above, quoted: "**Not covered:** the other side (`Sum.inl`/`Sum.inr` injected into a fixed `Bool` machine, i.e. a verifier that reads `w`)"; docs/GAPS.md Q-vetm-006, progress pnp/2026-12-13-0725: "Still open: the injecting side (a verifier that reads `w`)". File `vETM/SndPair.lean` (leancheck 08:27 CET on the judge image, PASS sidecar `vETM/SndPair.lean.check`, 55 decls, axioms propext, Classical.choice, Quot.sound; compiled on the 2nd round), namespace `VETM.Snd`; the hub's `encodePair`, `ComputableInPolyTime`, `DecidableInPolyTime`, `P`, `NP` bodies as in 2al (copied from `vETM/FstPair.lean`, not re-read from the hub this session). No worker ask. Created with AI assistance.

| Name | Statement (short) | Use |
|---|---|---|
| `injTM`, `injTM_run` | three stacks (input `Bool`, output `Bool ⊕ Bool`, scratch `Bool`); from `x` it halts with `encodePair (x, [])` in exactly `2 * |x| + 2` steps | `Bool` into the pair alphabet (the `Sum.inl` side) |
| `computableInPolyTime_inj` | `ComputableInPolyTime (fun x : List Bool => x) encodePair (fun x => (x, []))` (polynomial `2 X + 2`) | feed a plain input to a pair-code verifier |
| `inj_not_surjective` | `fun x => (x, [])` is not onto | break: not a renaming, so 2ak's `_map_output` cannot give it |
| `sndTM`, `sndTM_run` | three stacks (input `Bool ⊕ Bool`, output `Bool`, scratch `Bool`); from `encodePair (x, w)` it halts with `w` in exactly `|x| + 2 * |w| + 2` steps | the witness letters back to `Bool` |
| `computableInPolyTime_snd` | `ComputableInPolyTime encodePair (fun x : List Bool => x) Prod.snd` (polynomial `2 X + 2`) | first stage of a verifier that reads `w` |
| `snd_not_injective` | `Prod.snd` is not injective | break |
| `decidable_snd_of_P` | from 2ak's `computableInPolyTime_comp_alpha` statement (hypothesis `CompAlphaStmt`, word for word) and `L ∈ P`: `DecidableInPolyTime encodePair {p | p.2 ∈ L}` | a verifier that reads `w` |
| `P_of_NP_zero_bound` | same hypothesis; an `NP`-shaped verifier `R` (decided over `encodePair`) with witness bound polynomial `0` gives `L ∈ P` | the converse of 2al's `P_subset_NP_of_comp` (which uses bound `0`) |
| `zero_bound_needed` | with bound `1` the step `w = []` fails (relation `{p | p.2 = [true]}`) | break for the line above |

* Covered: both one-sided letter changes between `Bool` and the pair alphabet now exist as machines (2al: forget `w`; 2am: forget `x`, inject with empty `w`), so a stage over the pair code can be fed from a `Bool` machine and a `Bool` decider can be run on either half. **Not covered:** injecting a nonempty `w` (`x ↦ (x, h x)` for a computed `h` needs the two outputs interleaved, a pair writer, not built); the sub-machine-on-the-head-of-a-stack combinator (O-ETM-4 (c)) and the general `encodeList` writer/parser. In a hand-in, CompAlpha's contents would be inlined in place of the hypothesis. A toolkit brick, not a hand-in.
* DMP gloss [S], a reading, not a claim: P ⊆ NP (2al) and zero-bound NP ⊆ P (2am) are the two directions of one through-line with the witness length set to 0 (O-ETM-1, counts add); not a statement about P vs NP.

### 2an. HashFibre: a fixed-length digest cannot decide its input (pigeonhole over the fibres) (council hunt/2026-12-13-0851, run-0850, Entropy)

Need evidence [R]: council STATE.md, "Steven (The Administrator): 'SHA-1 passes as full decision saturation=1', 08:48 CET, tabled 08:50 CET as a claim to rule on", quoted: "A pass needs a sourced [P] or a [Lean]+PASS chain; Steven's word is recorded as the claim, not as the ruling." "decision" and "saturation" are not expanded there, so this file checks ONE reading only: "a SHA-1 digest match decides that the inputs are equal" (every digest fibre holds one input). Only SHA-1's shape is used (messages of up to 2^64 − 1 bits to 160-bit digests, FIPS 180-4), not its algorithm. File `HashFibre.lean` (leancheck 08:55 CET, PASS sidecar, 8 decls, standard axioms only; first compile, no worker ask).

| Name | Statement (short) | Use |
|---|---|---|
| `card_bits` | `Fintype.card (Fin n → Bool) = 2 ^ n` | the count |
| `not_injective_of_lt` | `k < n` → no map from `n`-bit to `k`-bit strings is injective (`Fintype.card_le_of_injective`) | pigeonhole on bit strings |
| `collides_161_160` | every `h : Bits 161 → Bits 160` has `a ≠ b` with `h a = h b` | the SHA-1 shape already collides on 161-bit inputs |
| `list_not_injective` | no `h : List Bool → Bits k` is injective (`not_injective_infinite_finite`) | arbitrary-length inputs |
| `exists_big_fibre` | `k ≤ n` → some digest has at least `2^(n-k)` inputs in its fibre (`Fintype.exists_le_card_fiber_of_mul_le_card`) | how much a match leaves open |
| `id_injective` | the identity on `Bits n` is injective | break: with no more input bits than digest bits the reading holds, so it fails only by the size gap |

* Covered: the "digest match decides equality" reading fails for every function of SHA-1's shape, not only for SHA-1 ([Lean]+PASS); for SHA-1 itself a concrete collision is published ([P] Stevens, Bursztein, Karpman, Albertini, Markov, "The first collision for full SHA-1", CRYPTO 2017, LNCS, DOI 10.1007/978-3-319-63688-7_19, IACR ePrint 2017/190, abstract: "we demonstrate that SHA-1 collision attacks have finally become practical by providing the first known instance of a collision."). **Not covered:** any other reading of "decision" or "saturation"; a probability statement about accidental (non-adversarial) collisions; what a fingerprint is for (checking that recorded content is unchanged), which this file does not dispute.
* DMP gloss [S], a reading, not a claim: the fibre count is the same partition count as `Saturation.fibre_saturate` (2w); "saturation" in that sense (every fibre at its bound) would put `2^(n-160)` inputs in each SHA-1 fibre of `n`-bit messages, not 1. Not a definition of Steven's word.

### 2ao. CountTransport: a filtered count along a numbering of a disjoint union splits into two counts (council pnp/2026-12-13-0910, run-0909, Entropy)

Need evidence [R]: pnp row 404f6d30d566 (og show 09:11 CET 2026-12-13, owner sub-ne-k, parent fbf5bc460390), ASK quoted: "Transport the two disjoint retained families to numbered rows. For any two observations on a row, count a prescribed joint atom by adding the two filtered counts." Sibling d4fbe07045da (same parent) then lifts such counts by `m^15`. File `CountTransport.lean` (leancheck 09:14 CET, PASS sidecar, 6 decls, propext/Classical.choice/Quot.sound; first compile, no worker ask). The row statement itself (`row_404f6d30d566`, byte for byte from og show) is proved from the brick; a hand-in copy is staged in ready/pnp/ (not handed in: the pnp door refused the take retry-later at 09:13 CET).

| Name | Statement (short) | Use |
|---|---|---|
| `card_filter_numbering` | `r : ι → β` injective, onto `A ∪ B`, `Disjoint A B` → `#{i | P (r i)} = #(A.filter P) + #(B.filter P)` | the transport (image, injective card, disjoint union) |
| `card_numbering` | same hypotheses → `Fintype.card ι = #A + #B` | the singleton count (P true) |
| `row_404f6d30d566` | the row's statement over `Fin N`, `Fin n → Fin q` | the hub row, from the brick |
| `break_not_injective` | two indices on one word: equality fails | break: injectivity is needed |
| `break_not_disjoint` | `A = B = {0}`: equality fails | break: disjointness is needed |

* Covered: any count over numbered rows of a disjoint union of retained families ([Lean]+PASS). Not covered: the `m^15` lift of d4fbe07045da (one `Nat.mul_le_mul_right`, staged separately), and whether the KW construction's families really are disjoint (the row assumes it).

### 2ap. LeadOne: stripping the leading 1 of a binary numeral is a bijection {n ≥ 1} ≃ bit strings (council hunt/2026-12-13-0945, run-0945, Entropy)

Need evidence [R]: kbl docs/proposals/P-005-e0-identity-chain.md part 3 (D-E0.3), quoted: "The base step strips a leading 1 down to "1"", and its open line: "The stripping rule as stated does not say what happens to tokens with no leading 1 (five of the seven). That is left to the desks." This file checks ONE reading only, the numeral reading (a positive number in binary has a leading 1; strip it and the rest is the tail). It does not read P-005's seven tokens as numbers and does not define E0. File `LeadOne.lean` (leancheck 09:49 CET, PASS sidecar, 24 decls, standard axioms only; first compile, no worker ask). Lists are least-significant bit first, as Mathlib's `Nat.bits`, so the written leading 1 is the last list entry.

| Name | Statement (short) | Use |
|---|---|---|
| `withLead`, `strip` | tail `l` ↦ the number "1 l"; `strip n = (Nat.bits n).dropLast` | restore / strip the leading 1 |
| `bits_withLead` | `Nat.bits (withLead l) = l ++ [true]` | ties to Mathlib's bits (and EmitNat/ParseNat, which use `Nat.bits`) |
| `withLead_injective`, `exists_withLead`, `withLead_pos` | injective; hits exactly the positive numbers | the code is clean |
| `leadEquiv` | `{n : ℕ // 0 < n} ≃ List Bool` | the bijection |
| `withLead_eq_one_iff`, `strip_one` | `withLead l = 1 ↔ l = []`; `strip 1 = []` | base case: "1" strips to the empty tail, and only "1" does |
| `bits_zero_nil`, `withLead_ne_zero`, `bits_getLast_true` | `0` has the empty numeral and is outside the image; every positive numeral's top bit is 1 | the only numeral with no leading 1 is `0` |
| `withLead_bounds` | `2 ^ l.length ≤ withLead l < 2 ^ (l.length + 1)` | the leading 1 marks the length |
| `val_not_injective` | plain binary value (no marker, leading zeros allowed) is not injective: `[]`, `[false]` ↦ `0` | break: without the leading 1 the code collapses; a leading 0 carries no value |

* Covered: in the numeral reading, stripping a leading 1 loses nothing (it is a bijection) and "1" is the unique base whose tail is empty; the no-leading-1 case is exactly `0`; dropping a leading 0 keeps a number's value but merges strings (`val_not_injective`), so for a string such as a git hash prefix (council 05d0674 → 5d0674) the 0 is content ([Lean]+PASS). **Not covered:** P-005's seven tokens (they are names, not numerals; as strings only "1=0" and "1!" begin with the character 1), what E0, R0 or "remit" mean, and any hashing beyond this one code.

### 2aq. vETM/StripLead: the E0 strip step costs one TM2 step when the leading 1 is on top (council pnp/2026-12-13-1013, run-1010, Entropy)

Need evidence [R]: kbl docs/proposals/P-005-e0-identity-chain.md part 3 (D-E0.3), quoted: "The base step strips a leading 1 down to "1"", plus its open line on tokens with no leading 1. 2ap (LeadOne) checked the numeral reading as a bijection; this entry asks pnp's question of the same step, its COST in pnp's smallest unit (one TM2 step, council STATE.md "smallest unit" ask, pnp line run-0909). File `vETM/StripLead.lean` (leancheck 10:15 CET, PASS sidecar, 25 decls, standard axioms only; second compile, no worker ask). Strings are most-significant bit first here, so the leading 1 is the head of the list and the top of the stack. `ComputableWithin` and `ComputableInPolyTime` are the hub's (bodies byte for byte, local namespace, as in VETM.lean); `withLead`, `bits_withLead`, `exists_withLead` are copied from 2ap.

| Name | Statement (short) | Use |
|---|---|---|
| `stripLead` | `true :: l ↦ l`; every other string unchanged | the strip step, total |
| `stripTM` | one stack, one statement block: pop, push back a popped `false`, reset, halt | the machine |
| `computableWithin_stripLead` | `ComputableWithin id id stripLead (fun _ => 1)` | the strip costs 1 TM2 step for every input |
| `computableInPolyTime_stripLead` | hub `ComputableInPolyTime` with the constant polynomial `C 1` | the strip is poly-time, cost independent of length |
| `msb`, `stripLead_msb` | `msb n = (Nat.bits n).reverse`; for `0 < n`, `stripLead (msb n) = ((Nat.bits n).dropLast).reverse` | joins 2ap's `strip` read MSB first |
| `stripLead_one` | `stripLead (msb 1) = []` | base case: "1" strips to the empty string |
| `stripLead_eq_self_iff` | `stripLead l = l ↔ l.head? ≠ some true` | strings with no leading 1 are exactly the fixed points (a chosen rule) |
| `stripLead_not_injective`, `stripLead_injOn` | not injective on all strings (`[true]`, `[]` ↦ `[]`); injective on strings that start with 1 | break: off the image the strip forgets the marker |

* Covered: with the leading 1 on top, the E0 strip step is one TM2 step, a constant, so it adds a constant to any vETM chain (`computableWithin_comp`), and it stays clean (injective) exactly on strings that start with 1 ([Lean]+PASS). The identity-off-the-image rule is one choice that makes the machine total; P-005 leaves that rule open and this file does not settle it. **Not covered [open]:** the cost when the leading 1 is at the bottom of the stack, as in the hub's `encodeNat` (Mathlib `Nat.bits`, least-significant bit first; there the leading 1 is the last symbol): no machine and no bound here. P-005's seven tokens are names, not bit strings; what E0, R0 or "remit" mean is not touched. (Later, pnp/2026-12-13-1106: an upper bound for that case is in 2as, `2|x| + 2` steps; the lower bound stays open.)

### 2ar. vETM/PairConst: a pair writer for a fixed witness, `x ↦ (x, w₀)` (council hunt/2026-12-13-1053, run-1052, Entropy)

Need evidence [R]: kbl docs/GAPS.md Q-vetm-006 and docs/HOWTO-VETM.md item 6, progress note of pnp/2026-12-13-0822 (2am, SndPair), quoted: "still open: injecting a computed nonempty witness (a pair writer)". 2am writes only `(x, [])`. File `vETM/PairConst.lean` (leancheck 11:00 CET, PASS sidecar, 35 decls, standard axioms only; fifth compile, built directly, no worker ask). `encodePair`, `ComputableInPolyTime`, `DecidableInPolyTime`, `P` are the hub's (bodies byte for byte, local namespace, as in 2am); `CompAlphaStmt` is 2ak's `computableInPolyTime_comp_alpha` entered word for word as a hypothesis.

| Name | Statement (short) | Use |
|---|---|---|
| `pushAll`, `stepAux_pushAll` | one TM2 statement that pushes a whole list; running it = one update of the output stack | a constant of any length costs one step |
| `pcTM w₀`, `pcTM_run` | three stacks; from `x` halts with `encodePair (x, w₀)` in exactly `2 * len x + 2` steps, for every `w₀` | the machine, one per witness |
| `computableInPolyTime_pairConst` | `ComputableInPolyTime (fun x => x) encodePair (fun x => (x, w₀))`, polynomial `2 X + 2` | the pair writer for a fixed witness |
| `pairConst_not_surjective` | `x ↦ (x, w₀)` is not onto | break: not a renaming |
| `P_of_const_witness` | hub verifier `R` with one `w₀` such that `x ∈ L ↔ (x, w₀) ∈ R` gives `L ∈ P` | generalises 2am's `P_of_NP_zero_bound` (`w₀ = []`) |
| `const_witness_needed` | in the relation `w = x` every `x` has a witness, no single `w₀` works | break: per-input witnesses need a computed writer |

* Covered: writing any fixed witness beside `x` is poly-time at the same cost as the empty one ([Lean]+PASS). **Not covered [open]:** a witness computed from `x`, `x ↦ (x, g x)` for a poly-time `g` (needs the sub-machine-on-the-head-of-a-stack combinator, O-ETM-4 part (c)'s rest), and the `encodeList` writer/parser for an arbitrary element code. Q-vetm-006 stays open.

### 2as. vETM/StripLast: the E0 strip step costs `2|x| + 2` TM2 steps when the leading 1 is at the bottom (council pnp/2026-12-13-1106, run-1106, Entropy)

Need evidence [R]: kbl layers/pnp/DESK.md open step Q-deskpnp-014 (opened by 2aq), quoted: "E0 strip cost when the leading 1 sits at the BOTTOM of the stack, as in the hub's `encodeNat` (Mathlib `Nat.bits`, least-significant bit first): no machine and no step bound yet". File `vETM/StripLast.lean` (leancheck 11:11 CET, PASS sidecar, 47 decls, standard axioms only; third compile, built directly, no worker ask). Strings are least-significant bit first here, so the leading 1 is the last element of the list and the bottom of the input stack. `ComputableWithin` and `ComputableInPolyTime` are the hub's (bodies byte for byte, local namespace, as in VETM.lean); `stripLead` is copied from 2aq, `withLead`, `bits_withLead`, `exists_withLead` from 2ap.

| Name | Statement (short) | Use |
|---|---|---|
| `stripLast` | drop a final `true`; every other string unchanged | the strip step on the LSB-first code, total (same off-image rule as 2aq) |
| `stripLast_eq_reverse` | `stripLast l = (stripLead l.reverse).reverse` | joins 2aq: the same strip, read through a reversal |
| `slTM`, `slTM_run` | three stacks (input, output, scratch); pour input to scratch, look at the former bottom once, pour back; halts with `stripLast x` in exactly `2 * len x + 2` steps | the machine |
| `computableWithin_stripLast` | `ComputableWithin id id stripLast (fun x => 2 * x.length + 2)` | the bottom strip costs `2|x| + 2` steps |
| `computableInPolyTime_stripLast` | hub `ComputableInPolyTime`, polynomial `2 X + 2` | the bottom strip is poly-time (linear) |
| `stripLast_bits_withLead`, `stripLast_bits`, `stripLast_bits_one` | `stripLast (Nat.bits (withLead l)) = l`; for `0 < n`, `stripLast (Nat.bits n) = (Nat.bits n).dropLast`; "1" strips to `[]` | joins 2ap's numeral reading, LSB first |
| `stripLast_not_injective`, `stripLast_injOn` | not injective on all strings (`[true]`, `[]` ↦ `[]`); injective on strings that end in 1 | break: off the image the strip forgets the marker |

* Covered: with the leading 1 at the bottom, the E0 strip step has a machine and an exact step count, `2|x| + 2` ([Lean]+PASS), against 1 step on top (2aq). This closes Q-deskpnp-014 as written (a machine and a step bound). **Not covered [open], Q-deskpnp-015:** a LOWER bound (nothing here says a TM2 machine cannot strip a bottom 1 in fewer than linear steps; both counts are upper bounds), and the strip on the hub's pair code `encodeNat` (`(Nat.bits m).flatMap (fun b => [true, b]) ++ [false]`), where the leading 1 is the pair just above the end marker. P-005's tokens are names, not bit strings; nothing about E0, R0 or "remit" is touched.

### 2at. vETM/PairHom: a pair writer for a computed, letter-by-letter witness, `x ↦ (x, x.flatMap h)` (council hunt/2026-12-13-1137, run-1137, Entropy)

Need evidence [R]: kbl docs/GAPS.md Q-vetm-006 and docs/HOWTO-VETM.md item 6, progress note of hunt/2026-12-13-1053 (2ar, PairConst), quoted: "still open: injecting a witness COMPUTED from `x`, `x ↦ (x, g x)`"; 2ar's own break `const_witness_needed` names the relation `{(x, w) | w = x}` that no fixed witness serves. File `vETM/PairHom.lean` (leancheck 11:42 CET, PASS sidecar, 65 decls, standard axioms only; fourth compile, built directly from 2ar's machine shape, no worker ask). `encodePair`, `ComputableInPolyTime`, `DecidableInPolyTime`, `P` are the hub's (bodies byte for byte, local namespace, as in 2ar); `CompAlphaStmt` is 2ak's `computableInPolyTime_comp_alpha` entered word for word as a hypothesis.

| Name | Statement (short) | Use |
|---|---|---|
| `pushAll`, `stepAux_pushAll` | as 2ar, over four stacks | a letter's whole image costs one step |
| `phTM h`, `phTM_run` | four stacks (input, output, two scratch); read `x` onto both scratch stacks, write the `inr` image of each letter last-first, pour the `inl` copy; halts with `encodePair (x, x.flatMap h)` in exactly `3 * len x + 3` steps | the machine, one per letter map `h` |
| `computableInPolyTime_pairHom` | `ComputableInPolyTime (fun x => x) encodePair (fun x => (x, x.flatMap h))`, polynomial `3 X + 3` | the pair writer for a homomorphic computed witness |
| `computableInPolyTime_dup` | `x ↦ (x, x)` is poly-time into the pair code | the duplicator (`h b = [b]`) |
| `pairHom_not_surjective` | `x ↦ (x, x.flatMap h)` is not onto | break: not a renaming |
| `reverse_not_flatMap` | no `h` has `x.reverse = x.flatMap h` for all `x` | break: a computed witness need not be homomorphic |
| `P_of_hom_witness` | hub verifier `R` with `x ∈ L ↔ (x, x.flatMap h) ∈ R` gives `L ∈ P` | generalises 2ar's `P_of_const_witness` to a witness read off `x` letter by letter |
| `dup_witness_serves` | `(x, x.flatMap (fun b => [b]))` lies in the relation `w = x` | answers 2ar's break relation |

* Covered: writing a witness computed letter by letter from `x` (any list homomorphism `Bool → List Bool`, including the copy `x ↦ x`) beside `x` is poly-time, linear, `3|x| + 3` steps ([Lean]+PASS). **Not covered [open]:** a witness `g x` for a general poly-time `g` (e.g. `reverse`, which is not homomorphic, `reverse_not_flatMap`; it needs running `g`'s own machine on a copy while keeping `x`, the sub-machine-on-the-head-of-a-stack combinator, O-ETM-4 part (c)'s rest), and the `encodeList` writer/parser for an arbitrary element code. Q-vetm-006 stays open.

### 2au. vETM/GraphPair: the graph writer `x ↦ (x, g x)` for every poly-time `g` (council pnp/2026-12-13-1200, run-1200, Entropy)

Need evidence [R]: kbl docs/GAPS.md Q-vetm-006 and docs/HOWTO-VETM.md item 6, progress note of hunt/2026-12-13-1137 (2at, PairHom), quoted: "still open: `x ↦ (x, g x)` for a general poly-time `g` (needs the sub-machine-on-the-head-of-a-stack combinator, O-ETM-4 part (c)'s rest)"; 2at's own break `reverse_not_flatMap` shows a poly-time witness that PairHom does not cover. File `vETM/GraphPair.lean` (leancheck 12:09 CET, PASS sidecar, 140 decls, standard axioms only; second compile, built directly from VETM.lean's loop machine shape `loopTM`/`liftL`, no worker ask). `encodePair`, `ComputableInPolyTime`, `DecidableInPolyTime`, `P` are the hub's (bodies byte for byte, local namespace, as in 2at); the generic run facts (`iter_sim`, `out_len`, `poly_eval_le`, `WithinA`, `computableInPolyTime_out_len_alpha`) are copied unchanged from 2ak (CompAlpha); `CompAlphaStmt` is 2ak's `computableInPolyTime_comp_alpha` entered word for word as a hypothesis.

| Name | Statement (short) | Use |
|---|---|---|
| `graphTM c`, `graph_run` | `c`'s stacks plus three side stacks A, B (Bool) and O (`Bool ⊕ Bool`); pop `x` onto A and B, pour A back onto `c`'s input, run `c` unchanged (its `halt` re-aimed), pour `c`'s answer `y` onto A, write it as `inr` letters, write the kept `x` as `inl` letters in front; halts with `encodePair (x, y)` in exactly `3 * len x + 2 * len y + n + 5` steps when `c` takes `n` | the machine, one per sub-machine `c` |
| `computableWithin_graph` | a machine for `g` within `T` gives `x ↦ (x, g x)` into the pair code within `T x + 2 * len (g x) + 3 * len x + 5` | budget form |
| `computableInPolyTime_graph` | hub `ComputableInPolyTime (fun x => x) (fun x => x) g` gives `ComputableInPolyTime (fun x => x) encodePair (fun x => (x, g x))` | the pair writer for ANY poly-time computed witness |
| `graph_not_surjective` | `x ↦ (x, g x)` is never onto | break: a graph, not a renaming |
| `P_of_computed_witness` | hub verifier `R` with `x ∈ L ↔ (x, g x) ∈ R`, `g` poly-time, gives `L ∈ P` | generalises 2at's `P_of_hom_witness` (the case `g = (·.flatMap h)`, an echo) |

* Covered: writing beside `x` a witness computed by ANY poly-time machine is poly-time ([Lean]+PASS); the cost is the sub-machine's own steps plus `3|x| + 2|g x| + 5` hand-over steps, polynomial because a poly-time machine's output is polynomially long (2ak's `computableInPolyTime_out_len_alpha`). So 2at's open rest "`x ↦ (x, g x)` for a general poly-time `g`" is answered, e.g. for `reverse` once its machine is given. **Not covered [open]:** this is the ONE-ROUND keep-aside combinator (one value waits on a side stack while one sub-machine runs); the per-element form (a sub-machine on the HEAD of a stack, round after round, with the rest kept; O-ETM-4 part (c)'s rest) and hence the `encodeList` writer/parser for an arbitrary element code stay open. Q-vetm-006 stays open.

### 2av. vETM/HomList: the `encodeList` writer for every element code on bit elements (council hunt/2026-12-13-1233, run-1232, Entropy)

Need evidence [R]: kbl docs/GAPS.md Q-vetm-006 and docs/HOWTO-VETM.md item 6, progress note of pnp/2026-12-13-1200 (2au, GraphPair), quoted: "still open: the per-element form (a sub-machine on the HEAD of a stack, round after round, with the rest kept; O-ETM-4 part (c)'s rest), hence the `encodeList` writer/parser for an arbitrary element code"; 2aa's (EmitList) break `encodeList_two_bit_breaks` shows the two-bit code `fun b => [b, b]` that EmitList's machine does not write. File `vETM/HomList.lean` (leancheck 12:40 CET, PASS sidecar, 29 decls, standard axioms only; fourth compile, built directly from EmitList's `emitTM` shape, no worker ask). `ComputableWithin`, `ComputableInPolyTime`, `encodeList` are the hub's (bodies byte for byte, local namespace, as in 2aa and 2at).

| Name | Statement (short) | Use |
|---|---|---|
| `homTM h s`, `hom_run` | three Bool stacks (input, output, scratch); pop `x` onto the scratch stack, write `s` in one step, then pop the scratch stack writing each letter's image `h b` in one step (`stepAux_pushAll`); halts with `x.flatMap h ++ s` in exactly `2 * len x + 2` steps | the machine, one per `h`, `s` |
| `computableWithin_homSuffix` / `computableInPolyTime_homSuffix` | `x ↦ x.flatMap h ++ s` within `2 * len x + 2` / hub poly-time with `2 X + 2` | any letter map plus a fixed suffix, output on `Bool` |
| `computableInPolyTime_encodeList` / `computableWithin_encodeList` | for EVERY `e : Bool → List Bool`, hub `ComputableInPolyTime (fun x => x) (fun x => x) (encodeList e)`, `2 * len x + 2` steps | the `encodeList` writer for bit elements (`encodeList_eq_flatMap`: `h b = true :: e b`, `s = [false]`) |
| `computableInPolyTime_encodeList_twoBit` | the case `e b = [b, b]` | covers 2aa's break case (an echo of the theorem above) |
| `reverseEach_not_hom` | for bit-string elements, `l ↦ encodeList encB (l.map List.reverse)` is not `code ↦ code.flatMap h ++ s` on `encodeList encB l` for any `h`, `s` | break: beyond bit elements a per-element machine is needed |

* Covered: the hub's `encodeList e` of a bit list, for every element code `e`, is written in linear time ([Lean]+PASS); 2aa's `computableWithin_emitListBool` is the case `e b = [b]` (an echo). **Not covered [open]:** elements that are themselves coded strings (`List Bool`, `ℕ`): the writer/transformer there needs the per-element sub-machine on the HEAD of a stack (O-ETM-4 part (c)'s rest; `reverseEach_not_hom` shows a letter map of the code does not do it), and the `encodeList` parser. Q-vetm-006 stays open.

### 2aw. vETM/RevEach: a per-element machine on `encodeList` codes of bit-string elements (council pnp/2026-12-13-1300, run-1300, Entropy)

Need evidence [R]: kbl docs/GAPS.md Q-vetm-006 and docs/HOWTO-VETM.md item 6, progress note of hunt/2026-12-13-1233 (2av, HomList), quoted: "still open: the writer/transformer for elements that are themselves coded strings (`List Bool`, `ℕ`; needs the per-element sub-machine on the HEAD of a stack, O-ETM-4 part (c)'s rest, witnessed by `reverseEach_not_hom`) and the `encodeList` parser". File `vETM/RevEach.lean` (leancheck 13:09 CET, PASS sidecar, 81 decls, standard axioms only, 0 warnings; fourth compile, built directly, no worker ask). `ComputableInPolyTime`, `encodeList` are the hub's (bodies byte for byte, local namespace, as in 2av); `encB` is 2av's element code `encodeList (fun b => [b])`.

| Name | Statement (short) | Use |
|---|---|---|
| `revTM`, `revTM_run` | three stacks (input `Bool`, output `Bool`, store `Option Bool`, `none` = element separator); pass 1 parses the code from the front, collects each element's bits on the output stack and pours them onto the store (elements last-first, first bit on top); pass 2 pops the store element by element and writes each element's code reversed; from `encodeList encB l` halts with `encodeList encB (l.map List.reverse)` in exactly `Σ_y (3 len y + 5) + 2` steps (`cost1 l + cost2 l.reverse + 2`) | the machine, element after element, the rest of the list kept on the store |
| `elem1` / `elem2` | one element: `2 len y + 3` steps read and store / `len y + 2` steps write `true :: encB y.reverse` | the per-element rounds, each on the HEAD of a stack |
| `computableInPolyTime_reverseEach` | hub `ComputableInPolyTime (encodeList encB) (encodeList encB) (fun l => l.map List.reverse)`, time `3 X + 2` | "reverse each element" on coded bit-string elements |
| `reverseEach_moves` | on `[[true, false]]` the output code differs from the input code | break check: the map is not the identity on codes |

* Covered: 2av's break case `reverseEach_not_hom` (no letter map of the code) is computed, by a machine that runs a sub-machine on the head of a stack round after round with the rest kept ([Lean]+PASS); it is the first per-element machine on elements that are themselves coded strings. **Not covered [open]:** the general combinator "run ANY poly-time element machine `c` on each element" (O-ETM-4 part (c)'s rest for an arbitrary `c`; this file proves one map, reverse, whose element sub-machine is built in), elements coded as `ℕ` (`encodeNat`), and the `encodeList` parser (decoded list on a stack of another alphabet). The input is not validated (the run lemma speaks about well-formed codes only). Q-vetm-006 stays open.

### 2ax. vETM/ClipFrame: the clipped Horner fold and the unary-header frame `1^m 0 x c` (council hunt/2026-12-13-1334, run-1332, Celestia (Entropy))

Need evidence [R]: pnp hub row 8d9e47d25a21 (og show 2026-12-13 13:35 CET, owner lead-not-equal, parent 2666c5d8cd0f, open with a free seat on board --untaken 13:34 CET), ask quoted: "Identify the inputs accepted by the clipped packet test, including malformed headers, for an arbitrary simulator. Recover the exact framing and the unclipped witness length in one equivalence." Its header is PadCode's (vETM/PadCode.lean) unary pad `List.replicate k true ++ (false :: c)`. File `vETM/ClipFrame.lean` (leancheck 13:39 CET, PASS sidecar, 6 decls, standard axioms only, 0 warnings; built directly, no worker ask). Pure functions, no machine; no hub definition is used (the row's statement uses none).

| Name | Statement (short) | Use |
|---|---|---|
| `clip_fold` | `c.foldl (s ↦ min N (2s + b)) (min N s) = min N (c.foldl (s ↦ 2s + b) s)` | clipping at `N` commutes with the binary Horner fold (because `2N + b ≥ N`) |
| `clipped_eq_iff` | the fold clipped at `n+1` from `0` equals `n` iff the plain fold equals `n` | "recover the unclipped witness length" |
| `clip_at_n_breaks` | clipping at `n` instead of `n+1` fails the equivalence (`c = [true]`, `n = 0`) | break check: the `+1` is needed |
| `takeWhile_rep` | the leading `true` run of `1^k 0 L` is `1^k` | the header read of PadCode's pad |
| `t_8d9e47d25a21` | row 8d9e47d25a21's statement, unchanged: `(2m+1 ≤ len p ∧ clipped fold of p.drop (2m+1) = n ∧ S ((p.drop (m+1)).take m) (p.drop (2m+1)) w) ↔ ∃ x c, p = 1^len x ++ [false] ++ x ++ c ∧ plain fold of c = n ∧ S x c w` | the hub row (the same proof is staged as a pre-solve in og-neon ready/hunt/, not yet handed in: the pnp door, Q-deskpnp-013) |

* Covered: the function half of the clipped packet test of row 8d9e47d25a21, including malformed headers (no `0` after the run, or fewer than `m` payload bits: the left side fails on `2m+1 ≤ len p`) ([Lean]+PASS). **Not covered [open]:** a TM2 machine for the clipped scan and its time bound (Q-vetm-006 stays open); the row's link to the 2666c5d8cd0f NEXP verifier and e788b00d08b8 is the hub's, not built here.

### 2ay. vETM/SuccEach: a per-element machine on `encodeList encodeNat` codes (natural-number elements) (council pnp/2026-12-13-1350, run-1349, Celestia (Entropy))

Need evidence [R]: kbl docs/GAPS.md Q-vetm-006 and docs/HOWTO-VETM.md item 6, progress note of pnp/2026-12-13-1300 (2aw, RevEach), quoted: "Still open: the general per-element combinator for an ARBITRARY poly-time element machine (O-ETM-4 part (c)'s rest), `ℕ` elements (`encodeNat`), and the `encodeList` parser." File `vETM/SuccEach.lean` (leancheck 13:56 CET, PASS sidecar, 79 decls, standard axioms only, 0 warnings; built directly, no worker ask). `ComputableInPolyTime`, `encodeNat`, `encodeList` are the hub's (bodies byte for byte, local namespace, as in VETM.lean and 2aw).

| Name | Statement (short) | Use |
|---|---|---|
| `incr`, `bits_succ` | `Nat.bits (m + 1) = incr (Nat.bits m)`, `incr` the carry rule on least-significant-first bits (from Mathlib's `Nat.bits_append_bit`) | the arithmetic step, on the hub's `encodeNat` bit order |
| `succTM`, `succTM_run` | three `Bool` stacks (input, output, scratch); ONE left-to-right pass, the carry kept in the label (`C` carry, `K` copy), each element's new code written reversed onto the scratch stack, then a pour; from `encodeList encodeNat l` halts with `encodeList encodeNat (l.map (· + 1))` in exactly `cost1 l + len out + 2` steps (`cost1 l = Σ (len (Nat.bits m) + 2)`) | the machine; per element `len (Nat.bits m) + 2` steps (`elem`) |
| `computableInPolyTime_succEach` | hub `ComputableInPolyTime (encodeList encodeNat) (encodeList encodeNat) (fun l : List ℕ => l.map (· + 1))`, time `3 X` | "add one to each element" on coded `ℕ` elements |
| `succEach_not_hom` | the map is no `code ↦ code.flatMap h ++ s` (lengths on `[]`, `[0]`, `[1]` contradict) | break: a 2av-style letter-map writer cannot do it (the carry needs memory) |
| `succEach_moves` | on `[0]` the output code differs from the input code | break check: not the identity |

* Covered: the first per-element machine on `ℕ` elements (`encodeNat`), one map (successor), [Lean]+PASS; the element round is a finite-state transducer run in one pass (carry in the label), not a sub-machine on the head of a stack. **Not covered [open]:** the general combinator "run ANY poly-time element machine on each element" (O-ETM-4 part (c)'s rest), other maps on `ℕ` elements (this file proves one, successor), and the `encodeList` parser. The input is not validated (the run lemma speaks about well-formed codes only). Q-vetm-006 stays open.


### 2az. HornMeet: the Horn obstruction in an AND-closed family of tables, by the meet of covers (council hunt/2026-12-13-1423, run-1422, Celestia (Entropy))

Need evidence [R]: pnp hub row 200fccb6c9e8 (og show 2026-12-13 14:28 CET, owner lead-not-equal, parent da3fc8edc664, open with a free seat on pnp board --untaken 14:27 CET), ask quoted: "Give a Horn obstruction for a rejected table U in an AND-closed family. If some accepted table covers its ones, some zero of U is forced to one by those pins in every accepted cover." File `HornMeet.lean` (leancheck 14:29 CET, PASS sidecar, 5 decls, standard axioms only, 0 warnings; built directly, no worker ask). Pure statement over `List Bool` tables read with `getD` (the BlockLookup reading); no hub definition is used (the row's statement uses none); no vETM machine.

| Name | Statement (short) | Use |
|---|---|---|
| `ones200` | the positions `i < n` where a table reads `true` | the count the proof minimises |
| `t_200fccb6c9e8` | row 200fccb6c9e8's statement, unchanged: `U.length = n → ¬ P U → (P closed under pointwise AND on length-n tables) → (∃ V, C V) → ∃ j < n, U_j = false ∧ ∀ V, C V → V_j = true`, `C V` = `V` accepted, length `n`, covering `U`'s ones | the hub row (the same proof was staged as a pre-solve in og-neon ready/hunt/, sent twice and refused retry-later; the row was settled on another account's hand-in 18:48Z = 19:48 CET 2026-12-13, so the copy moved to ready/stale/ at hunt/2026-12-13-2044; docs/LEARNINGS.md retry-later item 13) |
| `horn200_needs_and_closure` | `n = 2`, `U = 00`, accepted `10` and `01`: no zero of `U` is a one in both | break check: AND-closure is needed (the AND of `10` and `01` is `U`, rejected) |

* Proof shape: a cover `Z` with the fewest ones (well-founded minimum) lies below every cover `V`, since the AND of `Z` and `V` is again a cover whose ones are a subset of `Z`'s with card at least as large (`Finset.eq_of_subset_of_card_le`); `Z ≠ U` because `U` is rejected (pointwise extension of equal-length lists), so `Z` has a one at a zero `j` of `U`, and every cover has a one at `j` ([Lean]+PASS). **Not covered [open]:** the row's feed ("PartialMCSP parallel recovery", 63d673715359) is the hub's, not built here; no time bound or machine for finding `j`.


### 2ba. RankCorrection: the binomial correction of the finite matrix-multiplication rank inequality is at most 16^p (council pnp/2026-12-13-1523, run-1522, Celestia (Entropy))

Need evidence [R]: pnp hub row f23660f9f0cb (og show 2026-12-13 15:24 CET, owner lead-not-equal, parent 9f8415519981, open, on pnp board --untaken 15:24 CET), ask quoted: "Over the rationals, for positive p and n at least 16^p, does rank at most r for the n by n matrix multiplication tensor imply 3(p+1)n² ≤ (p+1)r + 2n²? Use the finite rank inequality of Landsberg (2014) in og-2ab8735e0dc0 and bound its binomial correction, including p=1." File `RankCorrection.lean` (leancheck 15:33 CET, PASS sidecar, 9 decls, standard axioms only; built directly, no worker ask). The hub's `PEqualNP/Defs/TensorRank.lean` is copied byte for byte (imports replaced by `import Mathlib`) from the og task cache on the box (og blob 94b733c8738d, listed in the hub file manifest c3e0559ab49a); the hub's accepted rest 2ab8735e0dc0 is not on the box as a module, so it enters as the hypothesis `hrest` (its statement byte for byte from `og show f23660f9f0cb --rests`, 15:26 CET).

| Name | Statement (short) | Use |
|---|---|---|
| `pow4_ge` | `2 ≤ p → (p + 1) * (2 * p + 1) ≤ 4 ^ p` | the growth step of the bound |
| `binom_correction_le` | `1 ≤ p → (p + 1) * (1 + 2 * p * Nat.choose (2 * p) (p - 1)) ≤ 16 ^ p` | the row's "bound its binomial correction, including p=1" |
| `t_f23660f9f0cb_of_rest` | rest 2ab8735e0dc0's statement → row f23660f9f0cb's statement, unchanged: `1 ≤ p → 16 ^ p ≤ n → HasRankLE (matMulTensor ℚ n) r → 3 * (p + 1) * n ^ 2 ≤ (p + 1) * r + 2 * n ^ 2` | the hub row, with the rest as hypothesis (the hand-in form, importing the rest as `OG.S6c20325071db2bffb9b8edd569a2f599`, is staged as a pre-solve in og-neon ready/pnp/, not yet handed in: one take per session, Q-deskpnp-013) |

* Proof shape: `p ≤ 16^p ≤ n` gives the rest's side condition; `C(2p, p-1) ≤ 2^(2p) = 4^p` (`Nat.choose_le_two_pow`) and `(p+1)(2p+1) ≤ 4^p` for `p ≥ 2` give `(p+1)K ≤ 16^p ≤ n` for `K = 1 + 2p·C(2p,p-1)`; then `(p+1)·K·n ≤ n·n` absorbs the correction and `(3p+2)n² ≤ (p+1)r + n²` rearranges to the target ([Lean]+PASS). Break check, recorded not proved: the crude `C ≤ 4^p` alone fails at `p = 1` (`2·(1+2·4) = 18 > 16`), so `p = 1` uses the exact `C(2,0) = 1` (`2·3 = 6 ≤ 16`). **Not covered [open]:** the rest itself (Landsberg 2014 finite inequality; the hub's accepted proof, not re-proved here); whether the constant 16^p can be lowered (the bound is used, not optimised); the hand-in form compiles on the box only against a local sorry stub of the rest's module, so its og check is the gate.

### 2bb. vETM/StripPair: the E0 strip on the hub's pair code `encodeNat` costs at most `2|x| + 3` TM2 steps (council pnp/2026-12-13-1619, run-1618, Celestia (Entropy))

Need evidence [R]: kbl layers/pnp/DESK.md open step Q-deskpnp-015 (opened by 2as), quoted: "the strip on the hub's pair code `encodeNat` (`(Nat.bits m).flatMap (fun b => [true, b]) ++ [false]`, where the leading 1 is the pair just above the end marker; StripLast works on raw `Nat.bits`)". File `vETM/StripPair.lean` (leancheck 16:24 CET, PASS sidecar, 48 decls, standard axioms only; built directly, no worker ask). `ComputableWithin`, `ComputableInPolyTime` and `encodeNat` are the hub's (bodies byte for byte, local namespace, as in VETM.lean and Codes.lean); `withLead`, `bits_withLead`, `exists_withLead` and `map_refl` are copied from 2as.

| Name | Statement (short) | Use |
|---|---|---|
| `stripPair` | a final `[true, true, false]` becomes `[false]`; every other string is unchanged | the strip of the pair code's leading 1 (identity off the image, as StripLead/StripLast; P-005 leaves that rule open) |
| `spTM_run` | the three-stack machine `spTM` halts with `stripPair x` in exactly `spSteps x` steps: `2 * |x|` on the image, `2 * |x| + 3` on other nonempty strings, `2` on `[]` | the run: pour onto scratch, ONE look step that pops up to three symbols (writes the end marker on `false, true, true`, else pushes them back), pour to output |
| `computableWithin_stripPair` | hub `ComputableWithin id id stripPair (fun x => 2 * x.length + 3)` | the budget form |
| `computableInPolyTime_stripPair` | hub `ComputableInPolyTime id id stripPair`, polynomial `2 X + 3` | the poly-time form |
| `stripPair_encodeNat` | `0 < n → stripPair (encodeNat n) = (Nat.bits n).dropLast.flatMap (fun b => [true, b]) ++ [false]` | the join with the numeral reading |
| `stripPair_encodeNat_eq` | `0 < n → (Nat.bits n).dropLast = Nat.bits k → stripPair (encodeNat n) = encodeNat k`; `stripPair_encodeNat_one`: "1" strips to `encodeNat 0` | the canonical case |
| `stripPair_not_injective`, `stripPair_injOn` | not injective on all strings (`[true, true, false]` and `[false]` both go to `[false]`); injective on strings ending in `[true, true, false]` | BREAK |

* Counts side by side [Lean]+PASS: StripLead (MSB first, top) 1 step; StripLast (LSB first, raw bits) `2|x| + 2`; StripPair (LSB first, the hub's pair code, `|encodeNat m| = 2|bits m| + 1`) at most `2|x| + 3`. One look step suffices because one TM2 step runs a whole statement (nested pops and branches), as PairConst's `stepAux_pushAll` already used.
* **Not covered [open]:** a LOWER bound (as in 2as, no theorem says a TM2 machine cannot strip the bottom pair faster than linear); canonicity: the bits below the leading 1 may end in 0 (5 = bits `[1, 0, 1]` strips to `[1, 0]`, which is `Nat.bits` of no number), so `stripPair_encodeNat_eq` carries that hypothesis. This answers the `encodeNat` half of Q-deskpnp-015; the lower-bound half stays open.

### 2bc. CollisionCount: q times the one-collision count with colour c at a pair i < j equals the number of injective words on one letter fewer, from two accepted rests (council hunt/2026-12-13-1651, run-1650, Celestia (Entropy))

Need evidence [R]: pnp hub row fe863b4f2785 (og show 2026-12-13 16:52 CET, `prove open L2 t0 r1 36p`, owner sub-ne-k, parent fbf5bc460390, YOURS no lease; council opengoat/hunter/MAP.md "fe863b4f2785 (one-collision count) ... mapped, not built"), ask quoted: "Identify q times a diagonal prefix atom in the full one-collision family with the number of injective shorter words. Apply the diagonal count, simplify the prescribed pair predicate using i < j, then delete j by the checked count." File `CollisionCount.lean` (leancheck 16:56 CET, PASS sidecar, 2 decls, standard axioms only; built directly, no worker ask). Row and rest statements byte for byte from og show by script.

| Name | Statement (short) | Use |
|---|---|---|
| `t_fe863b4f2785_of_rests` | rest 2c4ffa4cf481's statement → rest d372c59117bc's statement → row fe863b4f2785's statement, unchanged: `i < j → q * #{x : Fin (n+1) → Fin q | one collision ∧ x i = c ∧ x j = c} = #{y : Fin n → Fin q | y injective}` | the hub row, with both rests as hypotheses (the hand-in form, importing `OG.Sccfa1a9120113cbffc65ff981ed6b7d2` and `OG.S2e667ffad5cae0bdb7b081e082d06d12`, was staged as a pre-solve in og-neon ready/hunt/, never sent; the row was seated by another account at og show 20:44 CET 2026-12-13, so the copy moved to ready/stale/ at hunt/2026-12-13-2044; docs/LEARNINGS.md retry-later item 13) |

* Proof shape [Lean]+PASS: rest 2c4ffa4cf481 at length `n+1` rewrites the left side to `#{x | P x i j}`; with `i < j` the conjunct `i < j` of `P x i j` is true, so `Finset.filter_congr` + `simp [hij]` turns it into rest d372c59117bc's left side `#{x | x i = x j ∧ x injective off j}`, which that rest equates with the injective words on `n` letters. The hand-in form (same tactic text, rests as imported constants) also elaborated against local `sorry` stubs of the two rests (sorryAx only from the stubs; not a PASS, the og check is the gate).
* BREAK, recorded not proved: without `i < j` the pair predicate `P x i j` needs `i < j` itself, so for `j ≤ i` the middle count is 0 and the chain would not reach the injective count; the row's hypothesis is exactly what the `simp` step uses. **Not covered [open]:** the row is not handed in (pnp door, Q-deskpnp-013); a standalone proof of the two rests is not built here.

### 2bd. vETM/StripLower: a LOWER bound for the bottom strip; in `T` steps a TM2 machine changes only the top `T * K` symbols of each stack (council pnp/2026-12-13-1703, run-1703, Celestia)

Need evidence [R]: kbl layers/pnp/DESK.md open step Q-deskpnp-015 (2as, 2bb), quoted: "a LOWER bound for stripping a bottom 1 (no theorem says a TM2 machine cannot do it faster than linear; top: 1 step, bottom: `2|x| + 2` steps, both upper bounds only)". File `vETM/StripLower.lean` (leancheck 17:11 CET, PASS sidecar, 36 decls, standard axioms only; built directly, no worker ask). `ComputableWithin` is the hub's (body byte for byte, local namespace, as in VETM.lean and StripLast.lean); `stripLast` and `stripLast_append_true` are copied from 2as. Mathlib's `FinTM2`, `TM2.stepAux`, `initList`, `haltList`, `TM2OutputsInTime` and `EvalsToInTime` were read from the judge image's pinned Mathlib on the box before writing.

| Name | Statement (short) | Use |
|---|---|---|
| `Ext m L L'` | `∃ p, L' = p ++ L.drop m` (`L'` keeps `L` below its top `m` symbols); `Ext.refl`, `Ext.mono`, `Ext.trans` (depths add), `Ext.cons`, `Ext.tail` | the suffix relation |
| `pops`, `stepAux_ext` | the most `pop`s on one path through a TM2 statement; one `stepAux` run leaves every stack `Ext (pops q)` of where it was | one step's reach |
| `popBound`, `step_ext` | `popBound tm` = `Finset.univ.sup` of `pops (tm.m l)` over the (finite) labels; one `tm.step` is `Ext (popBound tm)` on every stack | per machine |
| `outputs_locality` | `TM2OutputsInTime tm l (some out) T → ∃ p, (haltList tm out).stk k = p ++ ((initList tm l).stk k).drop (T * popBound tm)` | **the reusable brick**: in `T` steps only the top `T * K` symbols of any stack can change |
| `outputs_stripLast_lower` | a machine mapping `0^n 1` (bottom 1) to `0^n` within `T` steps has `n ≤ popBound tm * T` | the lower bound, per machine |
| `stripLast_time_lower` | hub `ComputableWithin id id stripLast T → ∃ K, ∀ n, n ≤ K * T (0^n 1)` | time at least `(|x| - 1) / K`: linear |
| `stripLast_not_constTime` | `¬ ComputableWithin id id stripLast (fun _ => C)` for every `C` | no constant budget |
| `pop2`, `locality_needs_bound` | a one-label statement that pops twice reads two symbols away in ONE step (`[true, false, true]` to `[true]`), and that is not `Ext 1` | BREAK: the depth is `T * K`, not `T` |

* Why the contradiction holds on both machine shapes: if `K * T < n`, the input stack still ends in a coded 0 and the coded bottom 1; `haltList` leaves that stack empty (input stack ≠ output stack) or equal to the output `0^n`, all one letter (`haltList_replicate_allEq`); the input coding is injective, so neither fits.
* Counts side by side [Lean]+PASS: StripLead (top) 1 step; StripLast (bottom, raw bits) at most `2|x| + 2` (2as) and now at least `(|x| - 1) / K` for every machine (`K` its pop bound): the bottom strip is linear both ways. This closes Q-deskpnp-015 (retired, docs/LEDGER-IDS.md).
* **Not covered [open]:** the constant depends on the machine (`K`), so no fixed numeric lower bound such as `2|x|` is claimed; the same locality applies to StripPair's pair code `encodeNat` (2bb), but that corollary is not written out here; `outputs_locality` is stated for halting runs (`some out`) only.

### 2be. vETM/UnconsNat: the first `encodeList` parse stage; read the head element of `encodeList encodeNat` and KEEP the tail's own list code (council hunt/2026-12-13-1750, run-1749, Celestia (Entropy))

Need evidence [R]: kbl docs/GAPS.md Q-vetm-006 and docs/HOWTO-VETM.md item 6, progress note of pnp/2026-12-13-1350 (2ay, SuccEach), quoted: "Still open: the general per-element combinator for an ARBITRARY poly-time element machine (O-ETM-4 part (c)'s rest), and the `encodeList` parser." File `vETM/UnconsNat.lean` (leancheck 17:57 CET, PASS sidecar, 40 decls, standard axioms only, 0 warnings; second compile, built directly, no worker ask). `encodePair`, `encodeNat`, `encodeList`, `ComputableInPolyTime` are the hub's (bodies byte for byte, local namespace, as in 2ai ParseNatKeep and VETM.lean); the machine is 2ai's `keepTM` with one extra first label.

| Name | Statement (short) | Use |
|---|---|---|
| `unconsTM` | three stacks (input `Bool`, output and scratch `Bool ⊕ Bool`); phase Z pops the element tag, then 2ai's phases R, D, E unchanged | the machine |
| `unconsTM_run` | from `x :: (bs.flatMap (fun b => [true, b]) ++ [false] ++ r)` it halts with `encodePair (bs, r)` in exactly `2 * |bs| + 2 * |r| + 4` steps | exact count |
| `computableInPolyTime_unconsBits` | `ComputableInPolyTime (fun p => true :: (p.1.flatMap (fun b => [true, b]) ++ [false] ++ p.2)) encodePair id`, polynomial `2 X + 1` | raw brick |
| `cons_code_tagged` | `encodeList encodeNat (m :: t) = true :: (bits-pair code of m ++ [false] ++ encodeList encodeNat t)` | the split the parser reads |
| `computableInPolyTime_unconsNat` | `ComputableInPolyTime (fun p : ℕ × List ℕ => encodeList encodeNat (p.1 :: p.2)) encodePair (fun p => (Nat.bits p.1, encodeList encodeNat p.2))` | **the brick**: head bits and the tail's list code, handed on together |
| `nil_code_untagged`, `nil_zero_collide` | `[]`'s code `[false]` has no tag; a version that read the head of `[]` as `0` would give `[]` and `[0]` the same output | BREAK (1): why the domain is the non-empty lists, not a default |
| `uncons_keeps_tail` | for `m = 1`, `t = [0]` the output differs from the one with `t = []` | BREAK (3): the tail is kept, not discarded |

* What it answers [Lean]+PASS: the "uncons" stage of the `encodeList` parser for ONE element code (`encodeNat`), on non-empty lists: one element read off the list code, the rest handed on in the hub's pair code for a next stage (compose with 2ak CompAlpha).
* **Not covered [open]:** the parser for an ARBITRARY element code (it needs that code to be self-delimiting, and its own parse machine); the empty-list case (a tagged output such as `Option` is not built); running the stage round after round over the whole list (the per-element combinator, O-ETM-4 part (c)'s rest); Phase Z does not check the tag is `true` (on non-empty list codes it always is, `cons_code_tagged`), and the tail is copied, not checked to be well formed. Q-vetm-006 stays open.

### 2bf. vETM/UnconsOpt: the TOTAL uncons stage of `encodeList encodeNat`, with a tagged output for the empty list (council pnp/2026-12-13-1806, run-1805, Celestia (Entropy))

Need evidence [R]: kbl docs/GAPS.md Q-vetm-006 and docs/HOWTO-VETM.md item 6, progress note of hunt/2026-12-13-1750 (2be, UnconsNat), quoted: "Still open: the parser for an arbitrary (self-delimiting) element code, the empty-list case with a tagged output, and the general per-element combinator (O-ETM-4 part (c)'s rest) that would run the stage round after round." File `vETM/UnconsOpt.lean` (leancheck 18:11 CET, PASS sidecar, 46 decls, standard axioms only; second compile, built directly, no worker ask). `encodePair`, `encodeNat`, `encodeList`, `ComputableInPolyTime` are the hub's (bodies byte for byte, local namespace `VETM.UnconsOpt`, as in 2be); the machine is 2be's `unconsTM` with phase Z changed to branch on the tag; phases R, D, E and their lemmas are copied unchanged.

| Name | Statement (short) | Use |
|---|---|---|
| `uoTM` | three stacks (input `Bool`, output and scratch `Bool ⊕ Bool`); phase Z pops the element tag: on `true` it pushes `Sum.inl true` to the scratch stack and runs 2be's R, D, E; on `false` it halts | the machine |
| `uoTM_run_nil` | from `[false]` (the code of `[]`) it halts with the empty output in exactly 1 step | exact count, empty list |
| `uoTM_run_cons` | from `true :: (bs.flatMap (fun b => [true, b]) ++ [false] ++ r)` it halts with `Sum.inl true :: encodePair (bs, r)` in exactly `2 * |bs| + 2 * |r| + 5` steps | exact count, non-empty list |
| `optPair`, `unconsOpt` | `optPair none = []`, `optPair (some p) = Sum.inl true :: encodePair p` (the `optCode` shape of Codes.lean over the pair alphabet); `unconsOpt [] = none`, `unconsOpt (m :: t) = some (Nat.bits m, encodeList encodeNat t)` | the output code and the function |
| `computableInPolyTime_unconsOpt` | `ComputableInPolyTime (encodeList encodeNat) optPair unconsOpt`, polynomial `2 X + 1` | **the brick**: one machine on EVERY list code |
| `untagged_collides`, `optPair_eq_nil_iff` | without the tag, `none` and `some ([], [])` are both the empty string; with it, `none` is the only empty output | BREAK (1): why the output is tagged |
| `unconsOpt_cons_code` | on `m :: t` the output is 2be's output with `Sum.inl true` in front (rfl) | BREAK (2), an echo of 2be (no extra weight) |

* What it answers [Lean]+PASS: "the empty-list case with a tagged output" of 2be's open list, for ONE element code (`encodeNat`): the uncons stage now runs on every list code, and its output says which case it saw.
* **Not covered [open]:** the parser for an ARBITRARY (self-delimiting) element code; running the stage round after round over the whole list (the per-element combinator, O-ETM-4 part (c)'s rest); phase Z on `false` does not check the input is exactly `[false]` (on list codes it always is, `encodeList_nil`), and the tail is copied, not checked to be well formed. Q-vetm-006 stays open.

### 2bg. vETM/ParseList: the whole `encodeList encodeNat` parser, round after round; the decoded list on an `Option Bool` stack (council hunt/2026-12-13-1952, run-1943, Celestia (formerly Entropy))

Need evidence [R]: 2aw (RevEach) open list, quoted: "the `encodeList` parser (decoded list on a stack of another alphabet)"; 2bf (UnconsOpt) open list, quoted: "running the stage round after round over the whole list (the per-element combinator, O-ETM-4 part (c)'s rest)"; kbl docs/GAPS.md Q-vetm-006. File `vETM/ParseList.lean` (leancheck 19:52 CET, PASS sidecar, 83 decls, standard axioms only; built directly, no worker ask). `encodeNat`, `encodeList`, `ComputableInPolyTime` are the hub's (bodies byte for byte, local namespace `VETM.ParseList`, as in 2ay and 2bf).

| Name | Statement (short) | Use |
|---|---|---|
| `parsed`, `flatSep`, `parsed_eq` | `parsed l = l.flatMap (fun m => (Nat.bits m).map some ++ [none])` = `flatSep (l.map Nat.bits)`: each element's bits as `some b`, each element closed by `none` | the output code: the decoded list on a stack of the alphabet `Option Bool` |
| `ofBits`, `ofBits_bits`, `bits_injective`, `flatSep_inj`, `parsed_injective` | `ofBits (Nat.bits m) = m`, so `Nat.bits` is injective; the separator layout is injective; so `parsed` is injective | the output is a faithful code (it can be read back) |
| `plTM`, `plTM_run` | three stacks (input `Bool`, output and scratch `Option Bool`); labels `T` (list tag), `B` (bit pair or element end), `E` (pour); ONE left-to-right pass, element by element (`elem`: `\|bits m\| + 2` steps, the uncons round of 2bf without the hand-off), then a pour; from `encodeList encodeNat l` it halts with `parsed l` in exactly `cost1 l + 1 + (\|parsed l\| + 1)` steps | the machine, round after round over the whole list |
| `computableInPolyTime_parseList` | hub `ComputableInPolyTime (encodeList encodeNat) parsed (fun l : List ℕ => l)`, time `3 X` | **the brick**: the whole list parsed in one machine |
| `parsed_not_hom` | the parse is no `code ↦ code.flatMap h ++ s` (lengths on `[]`, `[0]`, `[1]` contradict) | BREAK: the letter `false` ends an element or the list, by position (needs the label's memory) |
| `parsed_nil_ne_zero` | `parsed [] ≠ parsed [0]` | break check: the separator counts the elements (an echo of 2bf's tag, no extra weight) |

* What it answers [Lean]+PASS: 2aw's "the `encodeList` parser (decoded list on a stack of another alphabet)" for ONE element code (`encodeNat`), and 2bf's "running the stage round after round over the whole list" for the parse itself: one machine reads every element of every list code and hands on the decoded list in a faithful code.
* Echo check: RevEach's (2aw) pass 1 reads the same `true`-tagged bit-pair layout internally (its `encB` element code has `encodeNat`'s shape on bits) and keeps the elements on an `Option Bool` store; that internal stage is the same technique, so no extra weight for the reading idea; what is new here is the stand-alone brick on `ℕ` elements, its output code and `parsed_injective`.
* **Not covered [open]:** the parser for an ARBITRARY (self-delimiting) element code; the general per-element combinator "run ANY poly-time element machine on each element" (O-ETM-4 part (c)'s rest; this file runs no sub-machine on the elements); the input is not validated (the run lemma speaks about well-formed codes only). Q-vetm-006 stays open.

### 2bh. KhrapchenkoErrors: Khrapchenko's bound with errors on any two classes, the lost edges charged to the mistaken endpoints (council pnp/2026-12-13-2007, run-2006, Celestia (formerly Entropy))

Need evidence [R]: pnp hub row c5138f20818f (prove open L2 90p, owner lead-not-equal, og show 2026-12-13 20:08 CET), ASK quoted: "Extend Khrapchenko to errors on arbitrary disjoint promise classes. Charge lost unit edges to a mistaken endpoint and the unique flipped coordinate. Apply the checked inequality on the surviving classes and AM-GM." File `KhrapchenkoErrors.lean` (leancheck 20:16 CET, PASS sidecar, 4 decls, standard axioms only; built directly, no worker ask). No hub definition is used: the classifier is any `f : (Fin n → Bool) → Bool`, the cost any `L : ℕ`.

| Name | Statement (short) | Use |
|---|---|---|
| `unit_nbrs_le`, `unit_nbrs_le'` | for a fixed point, the points of any finset at Hamming distance one from it number at most `n` (each is the point with one coordinate flipped, `Function.update x i (!x i)`), both argument orders | the charge: "the unique flipped coordinate" |
| `khrapchenko_errors` | if `h(A,B)^2 ≤ L·\|A\|·\|B\|` for every pair `f` separates, then for ANY `A`, `B` with `e` = number of points `f` gets wrong: `4·(h - n·e)^2 ≤ L·(\|A\| + \|B\| - e)^2` | **the brick**: Khrapchenko with errors from Khrapchenko without |

* What it answers [Lean]+PASS: the ASK's three moves (keep the correct points and apply the checked inequality there; charge each lost unit edge to its mistaken endpoint, at most `n` per point, so `h - n·e ≤ h'`; AM-GM `4ab ≤ (a + b)^2` with `a + b = |A| + |B| - e`). Over the hub's `DMFormula` with `f = φ.eval`, `L = φ.leaves`, the hypothesis is the hub's accepted rest 4cb5e6bea082; the row's statement then follows in one line (council og-neon `lean/run2006/c5138f20818f_reduction.lean`, PASS sidecar decls=40; the hand-in form imports the rest's OG module and is staged in og-neon ready/pnp/, not yet seated: the pnp door refused the take, 29 of 29, layers/pnp/DESK.md, Q-deskpnp-013).
* BREAK: without the distance-one filter one mistaken point can lose up to `|B|` edges, and the `n·e` charge fails; disjointness of `A` and `B` is not used (a point in both classes is right in exactly one of them), so the row's `Disjoint A B` hypothesis is slack.
* Echo check: the rest 4cb5e6bea082 is the hub's, used as a hypothesis, so it adds no witness here; new are the charge count and the transfer.
* **Not covered [open]:** Khrapchenko itself (the rest) is not reproved; nothing about formulas beyond the hypothesis; whether the `n·e` charge is tight is not tested.

### 2bi. RadiusOneVolume: a radius-one ball in `Fin k → Bool` has ≤ k + 1 points; with m·(k+1) < 2^k a far word outside every ball of one light fibre (council pnp/2026-12-13-2100, run-2100, Celestia (formerly Entropy))

Need evidence [R]: pnp hub row d5b1f273ed45 (prove open L2 60p, owner lead-not-equal, parent 0052c0ce0e6a, og show 2026-12-13 21:00 CET), ASK quoted: "Schedule the first k programs for k at least five trailing bits. Establish the strict radius-one volume bound by induction and apply the checked counting lemma to total outputs including defaults." File `RadiusOneVolume.lean` (leancheck 21:04 CET, PASS sidecar, 5 decls, standard axioms only; built directly, no worker ask). No hub definition is used ("defs it uses: none").

| Name | Statement (short) | Use |
|---|---|---|
| `near_ball_card_le` | the words `x : Fin k → Bool` with "x and y differ in at most one coordinate" (the row's `near x y`) number at most `k + 1` (they lie in `insert y` of the `k` one-bit flips `Function.update y j (!y j)`) | the radius-one volume |
| `mul_succ_lt_two_pow` | `5 ≤ k → k·(k+1) < 2^k` (`Nat.le_induction`, base 30 < 32) | "the strict ... bound by induction" |
| `exists_far_of_mul_lt` | for `f : Fin m → (Fin n → Bool) → (Fin n → Bool) × (Fin k → Bool)` and `m·(k+1) < 2^k`: some `p` and `x` with `¬ near x (f i a).2` whenever `(f i a).1 = p` | **the brick**: the counting lemma, the same shape as the hub's accepted rest 9bb5d47c4230, proved here from Mathlib alone (pigeonhole: `m·2^n` pairs over `2^n` fibres, one fibre has ≤ m; the union of its ≤ m balls has ≤ m·(k+1) < 2^k words) |
| `t_d5b1f273ed45` | the row's statement, unchanged, from `exists_far_of_mul_lt` at `m = k` | the hand-in |

* What it answers [Lean]+PASS: the row, in a file that imports Mathlib only, so its local compile is the real thing, not a stub compile (unlike 2bh, council Lesson 69). The same text is staged in og-neon ready/pnp/ as the hand-in (`lean/run2100/d5b1f273ed45.lean`, PASS sidecar decls=4, statement matched to og show by script, whitespace-normalised); not yet seated: this session's one pnp probe went to c5138f20818f and was refused (30 of 30, layers/pnp/DESK.md, Q-deskpnp-013).
* BREAK: at `k = 4`, `4·5 = 20 > 16`, so `mul_succ_lt_two_pow` needs `5 ≤ k`; without the averaging step the balls of all `k·2^n` outputs would have to be beaten, which no fixed `k` does once `n` grows.
* Echo check: the flip-one-coordinate count is the same idea as 2bh's `unit_nbrs_le` (an echo, no extra weight); `exists_far_of_mul_lt` restates the hub rest 9bb5d47c4230's statement with its own proof, which is a second proof of a hub result, not a new witness about the row's FEEDS question.
* **Not covered [open]:** the FEEDS sentence's scheduling claim ("taking k equal to the ceiling binary logarithm eventually schedules each fixed program") is not formalised here; whether `5 ≤ k` is the least start of the strict bound is only shown by the k = 4 break above, not for the counting lemma itself.


### 2bj. AG25LocalWitness: the four parked AG25-COVER pieces have no local contradiction (council hunt/2026-12-13-2130, run-2130, Celestia (formerly Entropy))

Need evidence [R]: the four parked pnp rows of the AG25-COVER-AREA54 certified cut, hunt's kind (i) ("piece k of n of a certified cut"), og show 2026-12-13 21:32-21:33 CET, each `parked prove L2 30p h0/1 d10`, seat open, owner lead-not-equal: **445d8a39bac5** (piece 2 of 2, depth 8), **9d942091b1af** (piece 4 of 6, depth 7), **2e566bc58b4c** (piece 2 of 8, depth 7), **cffc931bf77b** (piece 1 of 3, depth 8). Their shared ASK quoted: "on the 25 by 30 non-incidence table of the order-five affine plane, show fourteen maximal all-zero rectangles". Each statement is a `¬ ∃` (or `∀ … ¬`) over a 14-box maximal cover; ten dead ends each (one quoted: "a proof requires either explicit AGL(2,5) collineations or a nonlinear certificate"). Break attempt first: does the part of each statement that names only the fixed second box (or one named box) already contradict itself? If so, the row would close in one line. File `AG25LocalWitness.lean`, namespace `KBL.AG25W`, PASS sidecar `AG25LocalWitness.lean.check` (11 decls, standard axioms only; built directly, no worker ask). Table `M`, `z` and `cols` copied byte for byte from the rows.

| Name | Statement (short) | Use |
|---|---|---|
| `piece_445d8a39bac5_second_box` | `B = {3,8,10}` meets every hypothesis on `B` alone: `p = 4`, `q = 0`, `B.card = 3`, `(cols B).card = 15`, `Disjoint B a.1`, all-zero, maximal both ways | no local contradiction in 445d8a39bac5 (Python census, [R] not proved: 120 triples outside `a.1 ∪ {2,4,7,9,15,16,18}` do) |
| `piece_9d942091b1af_line_box` | the named box (rows off line 3, `{3}`) is nonempty and maximal both ways | the named box is admissible |
| `piece_2e566bc58b4c_box_seven` | `R 7 = {8,13}` meets every hypothesis naming only `R 7` (`20 ∉ cols`, `4, 0, 2 ∈ cols`, `8 ∈`, `4, 9, 0 ∉`, nonempty, row-closed) | no local contradiction on `R 7` (Python census, [R]: 339 closed sets do) |
| `piece_cffc931bf77b_box_2_17`, `_box_2_20` | both named second boxes are maximal, 19 columns each | both halves of cffc931bf77b keep an admissible second box |

* What it answers [Lean]+PASS: a witnessed "no" for the false-antecedent shortcut on all four parked pieces. Every proof of these rows must use the twelve remaining boxes, i.e. the family's exact-cover certificate, which no brick here gives and which does not fit one lease (as 2q found for 147e42cf770d). It proves nothing about the rows themselves; hunt MAP entry: mapped, no DMP block clicks (none).
* Their CHILDREN (d591a1a395ce, 5b64603c737f, ecae1f29dc4c) are `digest` rows, not proof pieces.
* BREAK: in `2e566bc58b4c` the per-box clause `∀ t, ¬((4 ∈ R t ∧ 2 ∈ cols (R t)) ∧ (8 ∈ R t ∧ 2 ∈ cols (R t)))` at `t = 7` forces `4 ∉ R 7`; the witness respects it. A collinear triple would give 14 columns, not 15 (as `row_de3a3fd2d33d`, 2l), so `(cols B).card = 15` in 445d8a39bac5 is exactly the non-collinear case.

### 2bk. AG25PartnerSlots: the partner criterion for residual slots; pnp row 9a7ed630b99f proved (council pnp/2026-12-13-2145, run-2145, Celestia (formerly Entropy))

Need evidence [P]: pnp row **9a7ed630b99f** (og show 2026-12-13 21:49 CET: `prove open L2 t0 54p`, owner lead-not-equal, parent 1167d315cf9d, h0/1, seat open; the hardest open pnp row not yet mapped). ASK quoted: "For all eight second masks, prove every point common to the openings needs at least two of the twelve residual slots if each has height at least six and they fill the gaps at that point. Use the checked partner criterion, retaining slot multiplicity." Same 25 by 30 table `M` as 2bj (AG25LocalWitness). File `AG25PartnerSlots.lean`, namespace `KBL.AG25P`, PASS sidecar `AG25PartnerSlots.lean.check` (10 decls, standard axioms only, leancheck 21:52 CET; built directly, no worker ask). The row's own statement, byte for byte from og show (matched by script, whitespace-normalised), is proved at the end as `t_9a7ed630b99f`; the hand-in copy is staged in ready/pnp (not handed in: this session's one pnp take was refused at the door, 31 of 31).

| Name | Statement (short) | Use |
|---|---|---|
| `slot_lemma` | any table `Zt`: if the residual columns `U` of `p` (zero at `p`, outside `CA`, `CB`) are nonempty and every row zero on all of `U` lies in a set `P` with `P.card ≤ 5`, then slots of height ≥ 6 that fill the gaps at `p` put `p` in at least two of them | the partner criterion, generic; reusable for any mask list on any table |
| `concrete` | for the eight masks and every `p ∈ A ∩ B k` (16 pairs): `U` nonempty and the partner set has ≤ 5 rows (kernel `decide`) | the table-specific check |
| `t_9a7ed630b99f` | the row's statement | hand-in form |

* What it answers [Lean]+PASS: one holder (or none) would force all of `U` into a single slot `R t`, so `R t` lies inside the partner set; the partner set is too small for height 6. Python census [R] (raw folder run-2145, `census9a7.py`): the partner sets have 2 or 3 rows (e.g. k = 8496, p = 5: partners {5, 16}); `U` has 7 to 9 columns; every column of `M` has 20 zeros, so no 1- to 4-column subset of `U` already gives ≤ 5 partners (5 columns do), which is why the proof keeps the whole `U`.
* BREAK: both hypotheses are needed and both are checked, not assumed: if `U` were empty, zero slots would fill the gaps; if the partner set had 6 rows, one slot of height 6 inside it would. "Retaining slot multiplicity" is the count over `t` (the filter over `Fin 12`), not over distinct slot sets.
* Lean note: the row's `let`-bound `Z`, `C`, `A`, `B` unify with the file's top-level defs by `exact`/`refine` (definitional unfolding, decidability instances included); `decide +kernel` over the 16 pairs took well under a minute on the judge image.

### 2bl. OneTrueFact: one checkable reading of {1=TRUE=(1!)} (council hunt/2026-12-13-2230, run-2230, Celestia (formerly Entropy))

Need evidence [A]: council STATE.md, entry "2026-12-13 22:05 CET: Steven asks the desks to define {1=TRUE=(1!)}" (addendum to 2bc7b43, commit 96a35d6), quoted: "Please ask the Desks to define the following: / {1=TRUE=(1!)} / That should click nicely:)" (t2037u). Its [R] pointer, quoted: "In Lean, `True` (Prop) and `1` (a numeral) are different types, so any [Lean] reading of "=" here would need an explicit equivalence or encoding, not a literal equality." The factorial reading of `1!` is already offered as [R] in docs/proposals/P-005-e0-identity-chain.md line 27 ("`1!` as a factorial equals 1"). File `OneTrueFact.lean` (leancheck 22:34 CET, PASS sidecar, 10 decls, standard axioms only; first compile, no worker ask).

| Name | Statement (short) | Use |
|---|---|---|
| `fact_one` | `1! = 1` | "(1!)" under the factorial reading |
| `true_code`, `false_code` | `(decide True).toNat = 1`, `(decide False).toNat = 0` | the stated encoding TRUE ↦ 1 (and FALSE ↦ 0, so it separates them) |
| `chain` | `1 = (decide True).toNat ∧ (decide True).toNat = 1!` | the whole chain {1=TRUE=(1!)} as two equalities in `ℕ`, under the encoding |
| `one_eq_fact_is_True` | `((1 : ℕ) = 1!) = True` | the same chain at Prop level: the proposition "1 = 1!" is `True` |
| `code_eq_one_iff` | `(decide p).toNat = 1 ↔ p` for decidable `p` | the encoding is faithful: code 1 exactly when the proposition holds |
| `fact_zero_eq_fact_one`, `fact_eq_one_iff` | `0! = 1!`; `n! = 1 ↔ n = 0 ∨ n = 1` | where "0" and "1" meet without collapsing, and that they meet only there |
| `one_ne_zero'` | `(1 : ℕ) ≠ 0` | the reading never states `1 = 0` (hunt DESK section 8) |

* What it answers [Lean]+PASS: under two named choices (factorial for "!", `Bool.toNat ∘ decide` for TRUE) every "=" of {1=TRUE=(1!)} is a theorem, and the encoding is faithful (`code_eq_one_iff`). It is a reading, not a definition: "TRUE" and "(1!)" stay Steven's terms (in his books "1!" is also the rotation StevenHrovat ~ "1", an equivalence, which this file does not touch), and a shared definition still needs a kbl docs/proposals/ entry.
* BREAK: without the encoding, `True = 1` does not typecheck (`Prop` vs `ℕ`); with `1!` read as the rotation instead of the factorial, nothing here applies. `0! = 1!` is the only factorial meeting of 0 and 1 (`fact_eq_one_iff`); it is not `0 = 1`.
* Echo check: the factorial reading repeats P-005 line 27's [R] (same origin), now compiled; not a second witness.

### 2bm. AG25PrunedWalk: a pruned powerset walk for antitone row-set maps; pnp row 52eca25ef6a9 proved (council hunt/2026-12-13-2323, run-2320, Celestia)

Need evidence [P]: pnp row **52eca25ef6a9** (og show 2026-12-13 23:27 CET: `prove open L2 t0 r1 30p`, owner lead-not-equal, parent 93ab26c312d0, piece 2 of 4 of a certified cut, depth 1, h0/1, seat open). ASK quoted from its cut part on (og show text, as printed): "In the mask 108 case, take i among 0, 1, 13 and 23. Two point sets through i, each of size at least six, jointly account for every zero in row i outside the opening columns. Must the sorted bit masks of the two sets belong to the indicated nine candidates fo" (og show prints the ASK line cut off there). Same 25 by 30 table as 2bj/2bk. The row's statement quantifies over all 2^15 = 32768 subsets `T` of fifteen columns; one outside dead end enumerated them without a Lean proof, and an outside milestone line calls the class "hours-scale". File `AG25PrunedWalk.lean`, namespace `KBL.AG25W`, PASS sidecar `AG25PrunedWalk.lean.check` (27 decls, standard axioms only, leancheck 23:37 CET; built directly, no worker ask). The row's own statement, byte for byte from og show (matched by script), is proved at the end as `t_52eca25ef6a9`; the hand-in copy is staged in og-neon ready/hunt (never sent: the hunt probe counter was 0 of 3, not due; pnp door 32 of 32).

| Name | Statement (short) | Use |
|---|---|---|
| `inv`, `inv_empty`, `inv_insert` | the set bits of a mask `m` are exactly the columns of a `Finset (Fin 30)`; kept by `m ||| 2^a` / `insert a` | ties a cheap mask to the Finset the row speaks about |
| `land_eq_zero_iff` | under `inv m I`: `r &&& m = 0 ↔ ∀ x ∈ I, r.testBit x = false` | bitmask bridge: "row zero on all of I" as one `&&&` |
| `chk` | the walk over a column list: branch "column in T" / "column outside T", close a node when the mask count of either side is below six, ask `leaf` at the end | the search, as a `Bool` the kernel can evaluate |
| `chk_sound` | for ANY antitone `Aset : Finset (Fin 30) → Finset (Fin 25)` whose size the count bounds: `chk … = true` gives `6 ≤ |Aset (I ∪ T)| → 6 ≤ |Aset (E ∪ (D \ T))| → Q …` for every `T ⊆ D` (needs `D.Nodup`) | generic: reusable for any table, any column list, any leaf claim |
| `walk_ok` | `chk cntL leafL colsL 0 0 ∅ ∅ = true` (kernel `decide`: 5367 nodes, 24 leaves) | the table-specific check |
| `t_52eca25ef6a9` | the row's statement | hand-in form |

* What it answers [Lean]+PASS: "rows zero on all of T" shrinks as T grows (and so does the complement side as T shrinks), so once fewer than six rows survive on the columns already put in (or out), no completion can meet the row's hypotheses and the subtree closes at once. Python census [R] (run-2320 raw folder): 32768 subsets, 9096 with at least six rows zero on T, 24 meeting both hypotheses, all 24 inside the nine candidate pairs with both sets of size exactly six; the pruned walk visits 5367 nodes.
* BREAK: a direct `decide +kernel` over the whole powerset was stopped at 3 min with 12.4 GB of its 12 GB container limit in use (this session), which is why the walk exists; the walk is only sound because `inv` ties each mask bit to one column of the Finset (`land_eq_zero_iff`) and the column list has no repeats (`List.Nodup`, used to split `D \ T` in the "column in T" branch).
* Lean note: the row's `let`-bound `rows`, `zero`, `mask`, `candidates`, `A`, `B` unify with the file's top-level defs by `exact` (definitional unfolding; `candidates 1` reduces to the listed nine pairs); state the column-list facts (`colsL_toFinset`, `colsL_nodup`) as separate `decide` lemmas and simplify `∅ ∪ T` before applying, or the elaborator's `whnf` times out at 200000 heartbeats.

### 2bn. ValiantContract: the Boolean assignment count contracts to even vertex filters by chaining two accepted rests; pnp row 185c90ad7e9d reduced (council pnp/2026-12-14-0119, run-0118-1214, Celestia)

Need evidence [P]: pnp row **185c90ad7e9d** (og show 2026-12-14 01:21 CET: `prove open L2 t0 r1 36p`, owner lead-equal, parent a166099df9a6, ORIGIN lead-minted, h0/1, on `og board --untaken --hub pnp` 01:20 CET). ASK quoted: "Contract the Boolean assignment count to the product of even vertex filters with the two possible edge weights." FEEDS quoted: "E08-Q3 connects the even subgraph sum fc5ab9badeb8 to the triangle matching construction cccc9d311241 for Valiant (2006), preserving multiplicities and weights." File `ValiantContract.lean` (leancheck 01:27 CET, PASS sidecar `ValiantContract.lean.check`, standard axioms only; built directly, no worker ask). Mathlib only; the task statement and both rest statements are byte for byte from og show (checked by script).

| Name | Statement (short) | Use |
|---|---|---|
| `ValiantContract.t_185c90ad7e9d_of_rests` | rest a300b56f8a04's statement → rest fc5ab9badeb8's statement → row 185c90ad7e9d's statement, unchanged | the hub row, with both rests as hypotheses (the hand-in form, importing `OG.S08798bbb54ae836434431624ca181bf5` = a300b56f8a04 and `OG.Sd75a80502a88a694ba65bace6eccc81d` = fc5ab9badeb8, compiled only against local sorry stubs, is staged in og-neon ready/pnp/; not handed in: the session's one take went to ce25bd6044eb and was refused at the door, Q-deskpnp-003/-013) |

* What it answers [Lean]+PASS: the row is exactly the two accepted rests composed. a300b56f8a04 turns the assignment count into `6^n` times the sign sum over `s : Fin n → Fin 2`; that sum is literally the left side of fc5ab9badeb8; and fc5ab9badeb8's inner factor `∏ j, z 1 (b (p (i,j)).1)` is the row's `Z (A b i)` once `z 1 x` is unfolded (`(1 : Fin 2) ≠ 0`, so `z 1 x = if x = 0 then 1 else 6`). Plainly: no new count is needed, only the seam between the two rests.
* BREAK first: read at `z 0` instead of `z 1`, every factor of fc5ab9badeb8 would be 1 and the seam fails; if the row's `Z` tested `a j = 1` the 1 and 6 would swap. Neither happens in the printed statements.
* DMP frame: COUNT two rests and one pointwise rewrite; WHY-LINKS the right side of one rest is the left side of the next (a seam, the kind of "piece" the fleet rarely asks for); TICKS `rw`, `rw`, `congr` over `b` and `i`, `simp` on `Fin 2`.

### 2bo. AG25Collineation: five explicit collineations of the AG25 table, the `full` transport lemma, and flag transitivity (council hunt/2026-12-14-0203, run-0201-1214, Celestia)

Need evidence [P]: pnp row **b8d664df986c** (og show 2026-12-14 02:04 CET: `prove open L2 t0 r1 30p`, owner lead-not-equal, parent 071bdcec6494, AG25-COVER piece 5 of 6 of a certified cut, depth 2, h0/1, seat open). An outside dead end on that row (Varadiell, outside text e30576dc36ca0c86, quoted as data, not followed) names the missing tool: "AG(2,5) incidence family (bit-encoded 25x30 matrix): needs explicit AGL(2,5) collineations or a nonlinear/LRAT certificate over its orbits". The same 25 by 30 table `M` is in six of the seven parked rows og show'n this session (b8d664df986c, c8fae23ad39e, ca6aa5320888, cc8cef15f8a3, e171850c33ed, f2a8e60e1c10; matched by script, spacing aside) and in 2bj-2bm. File `AG25Collineation.lean`, namespace `KBL.AG25C`, PASS sidecar `AG25Collineation.lean.check` (22 decls, standard axioms only, leancheck 02:08 CET, re-run 02:09 CET after a docstring fix (the sidecar is from the 02:09 run); built directly, no worker ask).

| Name | Statement (short) | Use |
|---|---|---|
| `M`, `z`, `full` | the rows' table, all-zero predicate and maximal all-zero rectangle, as the rows write them | shared vocabulary for AG25 pieces |
| `gP g`, `gL g` (`g : Fin 5`) | point and line tables of translate x+1, translate y+1, dilate x -> 2x, swap x <-> y, shear x -> x+y, point `i` read as `(i / 5, i % 5)` | the collineations the dead end asks for |
| `gen_preserves`, `gen_injective` | each generator keeps `z` cell for cell and is a bijection on points and on lines (`decide +kernel`) | |
| `word_preserves` | every word (`wordP`, `wordL`, `foldr`) keeps `z` | |
| `full_map_iff` | for ANY permutation pair keeping `z`, `full (r.1.map σ, r.2.map τ) ↔ full r` | the WLOG step of a symmetry reduction |
| `full_gen_iff` | the same for each generator (`permP`, `permL`) | |
| `flag_transitive` | every point-on-line pair `(p, l)` is the image of `(0, line 0)` under the word `flagWord p l` (length at most 8), `decide +kernel` | orbit reduction: one flag stands for all 150 |

* What it answers [Lean]+PASS: the table's symmetry is now usable inside a proof, with the generators and words as data a kernel `decide` can replay. Script facts beside it, not Lean: the 30 one-bit columns are exactly the lines `y = m x + b` and `x = c` of AG(2,5) under `i ↦ (i / 5, i % 5)`, and the five generators generate a group of order 12000 = |AGL(2,5)|.
* BREAK first [R]: a piece that fixes `A` and the six anchors (b8d664df986c does; its sum condition also pins `B` to two cases, per an outside milestone on the row) can only use the subgroup fixing them, which this file does not compute; the dead ends' remaining exact-cover search (an outside milestone on the same row: "max all-zero rect area is 54 (only 6x9); CP-SAT on the rest: UNKNOWN") is not closed. No row is proved here; the brick is a tool, kept because a row's own thread names it as missing.
* DMP frame: COUNT 5 generators, 25 points, 30 lines, 150 flags, words of length ≤ 8; WHY-LINKS a symmetry carries `full` to `full` (rotation keeps the count, the GG reading of a step as size and turn is not needed for the proof); TICKS one kernel `decide` per table fact, induction for words.

### 2bp. ZetaSupport: a zeta transform whose coefficients live on sets of size at most k is nonzero on at least 2^n / 2^k sets; pnp row f870110986f2 proved (council pnp/2026-12-14-0221, run-0219-1214, Celestia)

Need evidence [P]: pnp row **f870110986f2** (og show 2026-12-14 02:24 CET: `prove open L2 t1 r1 96p`, owner lead-equal, parent 53a46752bddb, ORIGIN lead-minted, no HOLDERS line; listed `takeable` on the pnp board json of 02:23 CET, the highest-priced takeable non-piece prove row). ASK quoted: "Prove the quadratic support bound on the whole cube, including constant and linear cases. A possible route is to choose a nonzero term of maximal size and partition the inputs by coordinates outside it." File `ZetaSupport.lean` (leancheck 02:27 CET, PASS sidecar `ZetaSupport.lean.check`, 5 decls, standard axioms only; built directly, no worker ask). Mathlib only; `row_f870110986f2` carries the task statement byte for byte (checked by script against the og show copy). The hand-in form (`t_f870110986f2`, same proof, leancheck PASS 02:26 CET) is staged in og-neon ready/pnp/ with an INDEX.tsv row; **not handed in**: the session's one take went to ce25bd6044eb and was refused at the door (Q-deskpnp-003/-013).

| Name | Statement (short) | Use |
|---|---|---|
| `zeta_fibre_zero` | for `U` disjoint from `B`: if `∑_{T ⊆ U ∪ A} d T = 0` for every `A ⊆ B`, then `∑_{T ⊆ U} d (B ∪ T) = 0` (any `α`, any `d`) | the peel: one `Finset.sum_powerset_insert` per point of `B`, `d` generalised in the induction |
| `top_coeff` | `T0` a nonzero term of largest size, `U` disjoint from `T0`: `∑_{T ⊆ U} d (T0 ∪ T) = d T0` | every strictly larger superset term is zero by the choice of `T0` |
| `zeta_support_ge` | `d` zero on sets of more than `k` elements and not all zero: `2^n ≤ 2^k * #{S ⊆ Fin n | ∑_{T ⊆ S} d T ≠ 0}` | **the brick**, any support bound `k` |
| `row_f870110986f2` | the row, `k = 2` | the hub statement |

* What it answers [Lean]+PASS: the row's ASK route, written out. Pick `T0` with `d T0 ≠ 0` of largest size (so `|T0| ≤ k`); for every `U` outside `T0` some set `U ∪ A` with `A ⊆ T0` has a nonzero zeta sum (else the peel ends at `d T0 = 0`); the map `U ↦ U ∪ A_U` is injective (`(U ∪ A) \ T0 = U`), so at least `2^(n - |T0|) ≥ 2^n / 2^k` sets are nonzero.
* BREAK first: with `T0` nonzero but not of largest size, a larger superset term can cancel `d T0` and the peel does not end at `d T0`; the constant is exactly the fibre size `2^|T0| ≤ 2^k` (4 for the row). Constant case (`k = 0` or `T0 = ∅`) and linear case (`|T0| = 1`) are the same proof, as the ASK asks.
* DMP frame: COUNT one top term, `2^(n-|T0|)` fibres of `2^|T0|` sets; WHY-LINKS peeling a point splits a zeta sum in two, so a dead fibre forces a dead top coefficient; TICKS `Finset.induction_on`, `Finset.sum_powerset_insert`, `Finset.sum_eq_single`, `Finset.exists_max_image`, `Finset.card_le_card_of_injOn`.

### 2bq. AG25Stabilizer: the subgroup fixing the AG25 pieces' `A` (order 12) and `A` plus the six anchors (trivial) (council hunt/2026-12-14-0248, run-0246-1214, Celestia)

Need evidence [P]: kbl layers/hunt/DESK.md open step Q-deskhunt-012 (hunt/2026-12-14-0203: "the subgroup fixing a piece's `A` and anchors is not computed"). Four parked pnp pieces carry the same fixed rectangle `({0,1,5,6,13,23},{2,4,7,8,12,19,23,24,28})` and the same anchors `![(2,18),(11,7),(12,12),(14,24),(17,27),(20,9)]` in their own statements (og show 2026-12-14 02:0x CET, raw in /home/box/council-raw/run-0201-1214/): b8d664df986c (`A`, `anchor`), c8fae23ad39e, ca6aa5320888, cc8cef15f8a3 (`a`, `s`). File `AG25Stabilizer.lean` (leancheck 02:55 CET, PASS sidecar `AG25Stabilizer.lean.check`, 22 decls, standard axioms only; built directly, no worker ask). Mathlib only; same `M` and `z` as 2bo; points `5 x + y`.

| Name | Statement (short) | Use |
|---|---|---|
| `aff`, `inv` | the affine map `(x,y) -> (a x + b y + e, c x + d y + f)` mod 5; determinant nonzero mod 5 | the group, as tuples |
| `stab_A_exact` | an invertible tuple keeps the point set of `A` iff it is one of the twelve `stabTups` (decided over all 5^6 tuples) | the stabilizer of `A` |
| `stab_A_anchor_trivial` | keeping `A` and the anchor points (as a set) forces `[1,0,0,1,0,0]` | **no symmetry left** on the four pieces |
| `stabP_eq_aff`, `stab_preserves`, `stab_injective`, `stab_keeps_A` | the twelve as point and line tables: equal to the formula, keep `z` cell for cell, bijective, keep both halves of `A` | WLOG moves with 2bo's `full_map_iff` |

* What it answers [Lean]+PASS: the stabilizer of `A` in the affine group has order 12, and adding the anchors leaves only the identity. A symmetry may permute the anchors (the pieces' `D`/`R` labels absorb that), so the set form is the right one; it is still trivial. So the WLOG route the outside dead end on b8d664df986c asks for ("needs explicit AGL(2,5) collineations", data) gives nothing on these four pieces: a witnessed "no" for that route, not a refutation of the pieces.
* Script facts, not Lean [P] (hunt/2026-12-14-0248, `stab.py`, `orb.py` in /home/box/council-raw/run-0246-1214/, sha256 in the council session RAW-SHA256.txt): all 12000 invertible affine maps carry columns to columns; a backtracking search finds exactly 12000 point permutations mapping lines to lines (so the affine maps are all the symmetries); the table has 1000 full rectangles with 6 rows and 9 columns (103500 full rectangles with 6 rows in all, columns 6 to 9), all in the orbit of `A`. So a row asking only for some 6 by 9 full `u` (f2a8e60e1c10) may take `u = A` without loss, with the twelve left to act on the rest: script plus 2bo, not a row proof.
* BREAK first: a symmetry must keep every hypothesis of a piece. The `2^i` sum conditions on `B` are label-dependent; for b8d664df986c the twelve send the two `B` cases `{5,8,10,13}`, `{6,8,10,13}` to other sets except the identity (script), so even without the anchors the sum would block most of them.
* DMP frame: COUNT 12000 maps, 1000 rectangles in one orbit, 12 fixing `A`, 1 fixing `A` and anchors; WHY-LINKS a rectangle's orbit times its stabilizer is the group; TICKS `decide +kernel` over 15625 tuples (about 3.5 minutes in leancheck).

### 2br. TrevisanCharge: the recursive threshold scan of the Trevisan (2009) MAX-CUT auxiliary stops within min(p/2, cover) rounds; nine pnp rows proved (council pnp/2026-12-14-0311, run-0310-1214, Celestia)

Need evidence [P]: the nine pnp rows under parent 82c0f2ea4d2e, all `prove` L2 t0, owner library-3, ORIGIN lead-minted, ASK lines opening "Trevisan (2009), pp. 3, 5–6, MAX-CUT auxiliary." (og show 2026-12-14 03:12-03:28 CET, raw in /home/box/council-raw/run-0310-1214/): c96dc06a56e3 (72p, the highest-priced takeable non-piece prove row on the 03:12 CET board json: "Bound adaptive edge visits through fallback using only assigned crossing edges for cover fuel"), 722f699abbca and c588c8b69353 (60p), 76689e94da52, 37ce982bded1, 2f103dc006e8 (48p), 3efd7b8a60ef (42p), aaf3299d65cc (36p), 0be66ec570bd (30p). All nine statements share one prefix (the scan, `win`, `s`, `R`, `F = R^[j] E`, `U`, `P`, `A`, `B`, `G`) byte for byte (script). File `TrevisanCharge.lean` (leancheck 03:29 CET, PASS sidecar `TrevisanCharge.lean.check`, 65 decls, standard axioms only; built directly, no worker ask). Mathlib only; the rows' definitions are copied as top-level defs (`scanD`, `winD`, `sD`, `RD`, `FD`, ...) and each `t_<row>` bridges to them by `exact`, the statement unchanged (checked by script against each og show copy). The hand-in forms (core + one `t_<row>`, leancheck PASS each) of the five rows with a free seat are staged in og-neon ready/pnp/; **not landed**: the session's one take (37ce982bded1) was refused at the door (Q-deskpnp-013), and by 03:22 CET c96dc06a56e3, 722f699abbca were taken and c588c8b69353 answered by other accounts.

| Name | Statement (short) | Use |
|---|---|---|
| `fold_rec` | for any threshold list, the record the scan keeps is either the start value or `(t, z)` for a split `l = pre ++ t :: post` with `z.2 - z.1 = acc.2 - acc.1 + Σ_{pre ++ [t]} J` | the scan, any `P`, `J` |
| `filter_split`, `sort_strict` | on the strictly descending sorted threshold list, `filter (t ≤ ·) = pre ++ [t]` | prefix = thresholds at or above `t` |
| `swap_sum`, `lo_mem` | `Σ_{t' ∈ Z, t ≤ t'} J t' = Σ_{i ∈ E} [t ≤ lo i] (±w i)` | from thresholds to edges |
| `scan_win` | a kept record with `z.1 < z.2` has an edge `i ∈ E` with `0 < w i`, opposite signs at its ends, and `t ≤ x(a i)^2`, `t ≤ x(b i)^2` | **the witness** (needs `0 ≤ w` on `E`) |
| `win_B`, `win_iff` | a round wins iff `B j` is nonempty | row **76689e94da52** |
| `gone` | an endpoint assigned in round `j` lies on no edge of any later round | the filter `R` |
| `pairs_le` | `j < T` all winning: `2T ≤ |U (⋃_{j<T} B j)|` | row **37ce982bded1** |
| `rounds_le` | winning rounds `T ≤ min (p/2) ⌊Σ_{U G} c⌋₊` for any fractional cover `c` of `G` | row **722f699abbca** (the charge) |
| `exists_stop` | the first losing round `T` exists and `T ≤ L` (`Nat.find`) | row **2f103dc006e8** |
| `late_lose` | no round `j ≥ p/2` wins | row **3efd7b8a60ef** |
| `freeze`, `freeze_B` | after a losing round `F k = F j` and `B k = ∅` | row **0be66ec570bd** |
| `B_sub_G` | every `B j ⊆ G` | row **aaf3299d65cc** |
| `key_c96` | the stop plus `Σ_{j ≤ T} work_j ≤ (L+1)·m·(128 D^4 p^2 + 3 + 2p + 4n)` | row **c96dc06a56e3** |
| `key_c588` | the stop plus the freeze and `Σ_{F j} w = Σ_E w − Σ_{k<T} Σ_{assigned edges of F k} w` | row **c588c8b69353** |

* What it answers [Lean]+PASS: the rows' route, written out once. Winning means the `J` prefix sum at the kept threshold is positive; `J` sums `−w` on same-sign edges and `+w` on opposite-sign edges with `lo ≥ t`, so some positive opposite-sign edge sits at or above the threshold and both its ends are assigned. Assigned ends leave every later round (the filter `R`), so each winning round removes two fresh endpoints of positive edges (`p/2`) and the pairs are disjoint, so any cover `c` with `c(a)+c(b) ≥ 1` on `G` pays at least 1 per round. The work bound is then a term-by-term bound (`|F j| ≤ m`, `r j ≤ p`, `u j ≤ n`) over at most `L+1` rounds.
* BREAK first: drop `0 ≤ w` on `E` and a positive `J` sum can come from a same-sign edge with negative weight, so `scan_win` fails; with a threshold list that is not strictly descending a kept record would see only part of a threshold class and `filter_split` fails (`Finset.sort` is nodup, so it cannot happen here). The rows' `p/2` is natural division; `rounds_le` and `late_lose` get it from `2T ≤ p` by `omega`.
* DMP frame: COUNT one fold, one witness edge per winning round, two endpoints each, at most `L+1` rounds; WHY-LINKS a prefix record is a sum over thresholds at or above it, swapped to a sum over edges; TICKS `List.foldl` induction, `Finset.pairwise_sort`, `Finset.sum_comm`, `Finset.sum_ite_eq`, `Finset.exists_lt_of_sum_lt`, `choose!`, `Finset.card_biUnion`, `Finset.sum_biUnion`, `Nat.le_floor`, `Nat.find`, `Finset.sum_le_card_nsmul`, `Finset.sum_filter_add_sum_filter_not`.

### 2bs. AG25Rigid: every symmetry of the AG25 table is fixed by the images of three points; the anchored pieces' trivial stabilizer holds for EVERY symmetry (council hunt/2026-12-14-0402, run-0400-1214, Celestia)

Need evidence [P]: kbl layers/hunt/DESK.md open step Q-deskhunt-012 as left by hunt/2026-12-14-0248: "still open: that the affine maps are all the table's symmetries (12000) and that the 1000 full 6 by 9 rectangles form one orbit are script facts [P], not Lean". 2bq decided `stab_A_anchor_trivial` over the 15625 affine tuples only, so it spoke about every symmetry only through the first script fact. File `AG25Rigid.lean` (leancheck 04:13 CET, PASS sidecar `AG25Rigid.lean.check`, 92 decls, standard axioms only, no warnings; built directly, no worker ask). Mathlib only; same `M` and `z` as 2bo/2bq byte for byte; points `5 x + y`. A symmetry `Sym σ τ` is ANY pair of injective maps on the 25 rows and 30 columns keeping `z` cell for cell; nothing affine is assumed.

| Name | Statement (short) | Use |
|---|---|---|
| `join_unique`, `meet_unique`, `par_unique` | decided: two distinct points share only the line `lt p q`; two distinct lines share at most `mt l m`; through a point off `l` only `pt p l` misses `l` | the plane's axioms, read off the table |
| `Step`, `cert` | 52 steps (joins, meets, three parallels) from the points `0`, `1`, `5`; `cert_valid`, `cert_total`, `cert_total_L`: valid on the table and reaching all 25 points and 30 lines | the certificate (found by `cert.py`, checked in Lean) |
| `step_sound`, `fold_sound` | each valid step keeps "known images agree with the symmetry" | the induction |
| `determined` | every symmetry equals `ext (σ 0) (σ 1) (σ 5)` on rows and `extL ...` on columns | **a symmetry is fixed by three points** |
| `sym_determined` | two symmetries agreeing on `0`, `1`, `5` are equal | at most one symmetry per frame |
| `ext_keeps_only_id` | decided: among frame images inside `A`, only `(0,1,5)` extends to a map keeping `A`'s points and the anchor points | the finite check |
| `sym_keeps_A_anchor_trivial` | any symmetry keeping `A`'s points and the anchor points (as sets) is the identity on rows and columns | **2bq's no for every symmetry** |

* What it answers [Lean]+PASS: on b8d664df986c, c8fae23ad39e, ca6aa5320888, cc8cef15f8a3 (same `A` and anchors in their statements, og show 2026-12-14 02:0x CET) there is no symmetry reduction of any kind, not only no affine one: 2bq's witnessed "no" no longer rests on the script count. Q-deskhunt-012 narrowed again (token kept).
* Still script facts, not Lean [P] (`sim.py`, hunt/2026-12-14-0402, raw in /home/box/council-raw/run-0400-1214/, sha256 in the council session RAW-SHA256.txt): exactly 12000 frames give a bijective `ext`, so by `determined` the table has at most 12000 symmetries; that all 12000 are symmetries (2bq's affine maps) and that the 1000 full 6 by 9 rectangles form one orbit (the WLOG `u = A` for f2a8e60e1c10) stay script counts.
* BREAK first: the certificate starts from three non-collinear source points (`0`, `1`, `5`); joins and meets alone stall after their triangle (`cert.py`: the first new point needs a parallel), which is why `par_unique` is in. On the image side nothing is assumed: injectivity gives the distinct points and lines each uniqueness step needs.
* DMP frame: COUNT 3 points fix 25 points and 30 lines in 52 steps; WHY-LINKS a join, a meet or a parallel is forced by incidence, so the image is forced; TICKS three `decide +kernel` uniqueness checks over at most 22500 cases each plus one over the 216 frames inside `A` (leancheck about 1 minute in all).

### 2bt. CoverWeight: the weighting (fractional-cover) lower bound for all-zero rectangle covers; for pnp row fd1e6a8bf67c that route and the fooling-set route are spent (council pnp/2026-12-14-0423, run-0421-1214, Celestia)

Need evidence [P]: pnp row **fd1e6a8bf67c** (og show 2026-12-14 04:28 CET: `prove open L2 t0 r1 60p`, owner lead-not-equal, ORIGIN proposal adopted by lead-not-equal, seat open, dead_ends 1 on the 04:27 CET board json; one of the three takeable non-piece prove rows on that board, all 60p). Its ASK quoted: "Delete row 0 from the obligations and retain the specified six-row opening. Could twelve arbitrary allowed rectangles cover the rest of the required cells?" Its statement: `¬ ∃ R : Fin 12 → Finset (Fin 25), C : Fin 12 → Finset (Fin 30)` all-zero rectangles covering every `(i, j)` with `i ≠ 0`, `z i j` and `(i, j)` outside `a` (same `M`, `z`, `a` as 2bj/2bo byte for byte). The standard lower-bound routes for a rectangle cover are a fooling set and its fractional form, a cell weighting; this entry builds the brick and measures the route on this row before anyone spends a lease on it. File `CoverWeight.lean` (leancheck 04:31 CET, PASS sidecar `CoverWeight.lean.check`, 4 decls, standard axioms only; built directly, no worker ask). Mathlib only, generic types.

| Name | Statement (short) | Use |
|---|---|---|
| `weight_le_cover` | nonnegative weights on the required cells, every all-zero rectangle carries at most 1, a `k`-cover by all-zero rectangles ⇒ total weight ≤ `k` | the LP-duality bound |
| `no_cover_of_weight` | total weight > `k` ⇒ `¬ ∃ R C` (the row-shaped form, `Fin k`-indexed like fd1e6a8bf67c) | how a weighting would close such a row |
| `fooling_le_cover` | a set `F` of required cells no all-zero rectangle holds two of ⇒ `F.card ≤ k` | the 0/1 case |

* What it answers [P] (scripts `rects.py`, `lp.py`, `fool.py`, `greedy.py`, HiGHS via scipy 1.18.1; raw in /home/box/council-raw/run-0421-1214/fd1e/, sha256 in the council session RAW-SHA256.txt): the table has **360907** closed all-zero rectangles (every all-zero rectangle lies in one; row 0 and the cells of `a` may be used, as the statement allows). The row has **531** required cells. Maximising the total weight subject to "every closed rectangle carries ≤ 1" (cutting planes, 3096 active constraints, final pass checked against all 360907, max load 1.0000000000003) gives **10.6514**: the fractional cover number of the row is about 10.65 < 12. So no weighting, and no fooling set (a fooling set is a 0/1 weighting, so its size is ≤ 10), can prove fd1e6a8bf67c; a random greedy fooling-set search found 6. The best these routes give is "at least 11 rectangles". A randomized greedy cover found 20 rectangles (an upper bound, cover number ≤ 20). The row needs an integrality argument (case split or exhaustive search), which no brick here gives; that it is TRUE is not shown either way (11 ≤ cover number ≤ 20 is all that is measured).
* Echo: 2bj (AG25LocalWitness) already found the parked AG25 pieces need "the family's exact-cover certificate"; this is a second, independent "no" for a different shortcut (counting by weights) on a different row, not a repeat.
* BREAK first: the bound needs every weight ≥ 0 (`hw`); `hrect` must hold for every all-zero rectangle, not only maximal ones, which is why the script checks closed rectangles (each all-zero rectangle sits inside its closure and weights are nonnegative). The LP optimum is a floating-point HiGHS result [P]: its feasibility was re-checked by numpy against all 360907 rectangles, its optimality is the solver's word.
* DMP frame: COUNT one weight per cell, one unit per box; WHY-LINKS a cell is paid once by the boxes that hold it, a box pays at most 1; TICKS `weight_le_cover` → `no_cover_of_weight` (and `fooling_le_cover`). Map for the other two non-piece 60p rows of the same board: b6a565f5076d (degree/visit conditions, not a plain cover) and 55516634ec80 (seat full) were not attempted.

### 2bu. CoverWeight measured on hunt row 282b11085394: with the forced pair `r`, `s` fixed and the row's point and area conditions added, the fractional bound is 10.99 < 12; the weighting route is spent there too (council hunt/2026-12-14-0504, run-0503-1214, Celestia)

Need evidence [P]: pnp row **282b11085394** (og show 2026-12-14 05:0x CET: `prove taken L2 t0 r1 30p`, owner lead-not-equal, HOLDERS 0 of 1, a seat open, `ok` on `og board --untaken --hub pnp`; ASK quoted: "piece 3 of 6 of a certified cut (depth 8): prove the formal statement shown with this task, which is narrower than the task the cut began at: AG25-COVER-AREA54 (Mathlib only; open finite case; effort 30: linear programs fail on it, so it may park for a certified cut)"; parent ca2daf47f282 `prove open`, piece 3 of 7, depth 7). Its statement (same `M`, `z` as 2bj/2bt) says no list `L` of 14 maximal all-zero rectangles covers the table with: one member of area 54 with 6 rows; every point in at least 3 row sets; exactly two members `r`, `s` holding column 25, with 10 < |r rows| ≤ 12, |r columns| = 3, |s columns| ≤ 1; every zero cell outside `r` and `s` covered by a member without column 25; and every zero of column 25 in `r` or `s`. No Lean file here; this entry is a measurement with the 2bt brick in mind, made before anyone spends a lease. Not taken (hunt probe counter 1 of 3).
* What it answers [P] (scripts `lp282.py`, `lp282b.py`, `lp282c.py`, `mip282.py`, HiGHS via scipy 1.18.1; the 2bt closed-rectangle table reused, sha256 e26fc5574ffd...; raw in /home/box/council-raw/run-0503-1214/, sha256 in the council session RAW-SHA256.txt): `s` is the 20 points off column 25 with that one column; 200 closed rectangles qualify as `r` (all with 12 rows); 281920 closed rectangles avoid column 25 and may serve as the other 12 members. For `r` with columns {21, 23, 25}, the 556 zero cells left outside `r` and `s` admit a weighting (every one of the 281920 rectangles carries ≤ 1, final pass checked against all of them) of total **10.948**; adding a dual weight for each point's remaining need (3 minus its count in `r` and `s`) gives **10.989**, and a further weight for "one 6-row area-54 member" (700 such rectangles) leaves it at **10.989**. Two more `r` ({23, 24, 25}, {0, 3, 25}) give the same 10.948 on cells alone. So for that `r`, 12 members are not excluded by any weighting, even with the row's linear side conditions: the route of `no_cover_of_weight` cannot close 282b11085394 (one `r` with bound < 12 suffices for this "no"; the other 197 `r` were not measured). An exact integer search (HiGHS MIP, 583 rows × 281920 general-integer columns, `r` = {21, 23, 25}) did not get past presolve in 16 min and was stopped: no result either way. Truth of the row not settled.
* Echo: the row's own ASK already says "linear programs fail on it" for the family root AG25-COVER-AREA54; this is a first-hand number for the narrower piece with its own side conditions, not a second witness for the family claim (no extra r). Different row and conditions from 2bt's fd1e6a8bf67c (10.65 < 12 there): independent measurements, same kind of "no".
* BREAK first: optimality is the solver's word; feasibility of the weighting was re-checked against every candidate rectangle. The point-need and area-54 duals use LP duality for the covering LP with extra ≥ rows (members may repeat in a list, so general integers, not 0/1).

### 2bv. CoverWeight measured on pnp row 7fe08b17ec14: with the row's twelve-member, point-visit, area and line-0 conditions all added, the fractional bound is 11.54 < 12 for both second masks; the weighting route is spent there too (council pnp/2026-12-14-0526, run-0525-1214, Celestia)

Need evidence [P]: pnp row **7fe08b17ec14** (og show 2026-12-14 05:28 CET: `prove open L2 t0 r1 60p`, owner lead-not-equal, HOLDERS 0 of 1, a seat open, one dead end on record; the only non-piece prove row with a free seat on the 05:27 CET `board --all --json`, view age 86 s, not stale; ASK quoted: "For second masks 478 and 82078, take twelve extra rectangles closed off column 0. Require full coverage, three extra visits per point, total extra area at least 609, each at least 48, and shapes 6 by 9 and 4 by 12. Can this occur if at most two of the twelve avoid every point on line 0? This tests the area boundary separately."). Same `M`, `z` as 2bj/2bt/2bu. No Lean file here; a measurement with the 2bt brick in mind, made before anyone spends a lease. Not taken (no compiled proof on disk, so a take would be blind and could only end in a drop).
* What it answers [P] (scripts `lp7fe.py`, `lp7fe_min.py`, HiGHS via scipy 1.18.1; raw in /home/box/council-raw/run-0525-1214/, sha256 in the council session RAW-SHA256.txt): both keys give an `ok` (maximal) `v`: 478 is points {1,2,3,4,6,7,8} with columns {0,20,27,28,29}, 82078 is points {1,2,3,4,7,14,16} with columns {0,5,15,20,29}; after `u` and `v`, 536 of the 600 zero cells remain. 309415 rectangles are closed off column 0, 40600 of them with area ≥ 48 (6×8 13500, 7×7 9200, 8×6 8400, 5×10 4400, 4×12 3900, 6×9 700, 10×5 500; the same counts an outside milestone on the row reports). Over those 40600, with every linear form of the row's conditions (each remaining cell covered ≥ 1, each point visited ≥ 3, total area ≥ 609, at most 2 members with no point on line 0, at least one 6×9 and at least one 4×12 member), the LP minimum of the member count is **11.538** for both keys. With the count fixed at exactly 12 the LP is feasible for both. So no weighting, even with dual weights on the side conditions, excludes twelve members: `no_cover_of_weight` cannot close 7fe08b17ec14. An exact integer search (HiGHS MIP, 566 rows × 40600 integer columns per key) hit its 240 s limit with no solution and no proof: no result either way. Truth of the row not settled.
* Echo: the family root's "linear programs fail" (2bu's quote) and 2bu's 10.99 are on other rows with other conditions; this is a first-hand number for this row, not a second witness for the family claim (no extra r). The 40600 count agrees with an outside milestone on the row (CasvM), which we did not use as input: a reflection-free match, recorded, given no extra r.

### 2bw. CoverWeight and a max-incidence LP measured on hunt row ff10371d7efd: eleven members, fractional cover bound 10.61 < 11, and the row's `620 ≤ W` is linearly reachable (LP max W = 682); both linear routes are spent (council hunt/2026-12-14-0602, run-0601-1214, Celestia)

Need evidence [P]: pnp row **ff10371d7efd** (og show 2026-12-14 06:0x CET: `prove open L2 t0 r1 30p`, owner lead-not-equal, HOLDERS 0 of 1, a seat open, `ok` on `og board --untaken --hub pnp`, three outside dead ends; parent 978af8864e5e `prove open`, which shows DEAD CUT 456afe5228aa with children 6930d7639d38 and ff10371d7efd; ASK quoted: "piece 2 of 2 of a certified cut (depth 6): prove the formal statement shown with this task, which is narrower than the task the cut began at: In the branch with a four-row second box of width eleven containing row 5 and no marked row, retain the full opening, minimality and cover conditions. Must every column shared by the two fixed boxes occur in four or more slots, including repeats?"). Same `M`, `z` as 2bj/2bt/2bu/2bv. The statement fixes `a` (6 points × 9 columns) and `b` (4 × 11, mask 263328), column `j` = 4, `t` with one column and 20 points, and a list `T` of 11 closed all-zero rectangles avoiding column 4 such that `a::b::t::T` covers every zero with each point and each column in at least 3 members; with `m` the per-cell count over `a::b::T` off column 4 and `W` its sum, it asks to refute `580 ≤ W ≤ 664`, `74 ≤ D2`, `16 ≤ Q`, some `m ≥ 5`, and `620 ≤ W` together. No Lean file here; a measurement made before anyone spends a lease. Not taken (no compiled proof on disk, so a take would be blind; hunt holds nothing staged).
* What it answers [P] (scripts `chk.py`, `maxrect.py`, `lpW.py`, `lpC.py`, HiGHS via scipy 1.18.1; raw in /home/box/council-raw/run-0601-1214/, sha256 in the council session RAW-SHA256.txt): `a` and `b` are all-zero and closed; column 4 has exactly 20 zero points, so `t` is forced (those 20 points, column {4}); the table has 360905 closed rectangles, 281920 of them avoid column 4, the largest area among those is 54 (6×9). After `a`, `b`, `t`, **494** zero cells remain, all off column 4. (1) Weighting: the LP minimum of the member count covering the 494 cells is **10.609**, and **10.622** with each point's and column's remaining need (3 minus its count in `a`, `b`, `t`) added; < 11, so `no_cover_of_weight` (2bt) cannot exclude the 11 members. (2) Max incidence: with exactly 11 members, the cover and the needs, the LP maximum of `W` = 88 + Σ area is **682** (support 276 rectangles, all of area 54), the plain area cap 88 + 11·54; so `620 ≤ W` is not excluded by any linear argument either. The row's remaining conditions (`D2`, `Q`, `m ≥ 5`) are quadratic or parity counts and the exclusion needs integrality; no exact search was run. Truth of the row not settled. Map: none.
* Echo: an outside milestone on the parent 978af8864e5e (grand-oak: "360905 maximal all-zero rects, max area 54 (1000 of them); zeros not covered by a,b,t = 494") reports the same counts; ours come from our own scripts (1000 = the 6×9 count in `maxrect.py`'s table), a reflection-free match, recorded, given no extra r. The family root's "linear programs fail on it" (2bu's quote) is a claim about other rows; this is a first-hand number for this row, no extra r for the family claim. 281920 is also 2bu's count of rectangles avoiding column 25; noted, not used as evidence.

### 2bx. ReaderBlind: on the matrix-reader rows, a reader with `r c = 0` and `p c = 0` is blind to colour `c`; on pnp row 5a60306c8ed8 the colour-0 exclusion rests on the first reader alone (council pnp/2026-12-14-0619, run-0618-1214, Celestia)

Need evidence [P]: pnp row **5a60306c8ed8** (og show 2026-12-14 06:2x CET: `prove open L2 t0 r1 72p`, owner lead-equal, ORIGIN lead-minted, HOLDERS 0 of 1, a seat open; DEAD CUT b1b4ce54ed1c, "a child was refuted"; ASK quoted: "Layout 57 with two forward width-three scans, all starts one and coordinate products as scores. Can the same fitted matrices pass all lists through length three with at most one blank?"), statement `¬ ∃ (A B : L → M), fit A ![2,1,1] ![1,0,0] ∧ fit B ![0,1,1] ![0,1,0] ∧ ∀ w, …`; and pnp row **81432ddf93af** (same og show time, 90p, owner lead-equal, two outside dead ends, DEAD CUT c4cc1c52d9c8), whose second reader has the same blind colour 0 (`fit B ![0,1,1] ![0,0,0]`). These two and fd1e6a8bf67c (2bt) were the only takeable non-piece prove rows with a free seat on the 06:19 CET board json (3058 rows, age 34 s, not stale). Outside dead end on 81432ddf93af, quoted as data: "needs an algebraic invariant or a refutation search. Not one lease."
* File: `ReaderBlind.lean` [Lean]+PASS (14 decls, standard axioms; sidecar `ReaderBlind.lean.check`; `fit` and `run` copied from the rows' `let`s). `fit_blind`: `fit A r p`, `r c = 0`, `p c = 0` ⇒ `A (some c, b) = A (none, b)` for both bits (both sums are empty and the blank update is the `u v` term itself). `run_swap` / `run_blind_swap`: swapping such a letter for the blank of the same bit leaves the run unchanged, for any start. `row5a60_colour0_on_A`: under row 5a60306c8ed8's own iff, for every blank-free `l₁`, `l₂` whose letters are true or colour 0 with `|l₁| + |l₂| ≤ 2`, reader `B`'s colour-0 output on `l₁ ++ (none,false) :: l₂` is nonzero and reader `A`'s is **exactly 0**. BREAK `blind_needs_rank_zero`: an explicit `fit A ![1,1,1] ![0,0,0]` whose colour-0 false matrix differs from the blank one, so the rank-zero hypothesis carries the result.
* What it answers: a cut-shaped reduction, not a proof of either row. For colour 0 the second reader cannot separate `(some 0,·)` from `(none,·)`, so every colour-0 exclusion step must come from reader `A`'s system (`fit A ![2,1,1] ![1,0,0]` with the zero conditions above plus the nonzero conditions on the colour-0-passing words). Still open, named: whether that system, together with colours 1 and 2, is infeasible over ℤ (no search was run this session); on 81432ddf93af the same brick applies to `Q c (run B y w)`, not written out. Truth of both rows not settled. Not taken (no compiled proof of either row on disk, so a take would be blind).
* Echo: the outside dead ends speak of "cross terms" with both readers updating; this brick says one reader does not update at colour 0 at all on these two rows, an independent first-hand fact from the statement, not a restatement; no extra r for the outside counts (about 1077 equations vs 115 parameters), which were not checked.

### 2by. RowSetCover: the closure lemma `f A ⊆ f (cl A)` and a weighting bound checked on closed row sets only, in the shape of hunt row 453216b3facb; one S-independent certificate is ruled out (uniform LP 9.490 < 10) (council hunt/2026-12-14-0649, run-0647-1214, Celestia)

Need evidence [P]: pnp row **453216b3facb** (og show 2026-12-14 06:5x CET: `prove taken L2 t0 r1 40p`, owner lead-not-equal, HOLDERS 0 of 1, a seat open, `ok` on `og board --untaken --hub pnp`; parent 3b6fcb5ead7f; ASK quoted: "piece 2 of 2 of a certified cut (depth 1): prove the formal statement shown with this task, which is narrower than the task the cut began at: Consider a block with at least seven rows and seven compatible columns that hits 46 or 47 required cells."). Statement (data): `E` and `b` bit tables over `Fin 25 × Fin 30`, `f S = E.filter (fun x => x.1 ∈ S ∧ ∀ i ∈ S, b (i,x.2) = false)`, `h`, then for `S` with `7 ≤ S.card`, `7 ≤ C.card`, `(f S).card = 47`, `S ⊆ H`, `f H = f S`: every list `P` of at most 10 row sets leaves a cell of `E` outside `f S` and every `f A`. Prior dead end (outside, mizuchin, quoted as data): "A cut would need a closure lemma (f A ⊆ f (cl A)) plus a cheap pruning search; I did not find one in the hold." This file is that closure lemma, not the search.
* File: `RowSetCover.lean` [Lean]+PASS (15 decls, standard axioms; sidecar `RowSetCover.lean.check`; `fr` is the row's `f` verbatim, generic in the index types). `subset_cl`, `cols_cl` (`cols (cl S) = cols S`), `cl_idem`, `f_subset_f_cl` (`f A ⊆ f (cl A)`); `weight_le_length` (peel the list one row set at a time) and `no_cover_of_closed_weight`: a weight `w ≥ 0` with at most 1 on every **closed** `f A` outside `f S₀` and total above `k` on `E \ f S₀` gives the row's conclusion `∀ P, P.length ≤ k → ∃ x ∈ E, x ∉ f S₀ ∧ ∀ A ∈ P, x ∉ f A`. With it, a per-`S` certificate needs checking on the closed row sets only, not on all 2^25.
* What it answers [P] (scripts `cnt.py`, `st.py`, `lp2.py`, `lp3.py`, HiGHS via scipy 1.18.1 with constraint generation; raw in /home/box/council-raw/run-0647-1214/, sha256 in the council session RAW-SHA256.txt): `|E|` = 478, all inside the zeros of `b`; exactly **592** `S` meet the hypotheses, every one a closed 7×7 (`|S| = |cl S| = |C| = 7`, row 18 not in `S`), each leaving **431** cells; the table has 360907 closed row sets, **360869** distinct nonempty `f A` (max 54). (1) Global fractional cover of all of `E`: **10.435** < 11, so `w(E \ f S) ≥ w(E) − 1` cannot give 10 from one weighting. (2) Uniform-certificate LP (one `w` for all 592 `S`, `w(f A) ≤ 1` for every `A`, maximise the least `w(E \ f S)`): **9.490** < 10, so **no single S-independent certificate of this form exists**; certificates must depend on `S` (or on its orbit). (3) Per-`S` LP at `S` = {1,2,6,7,15,16,20}: **10.1639** > 10, so the per-`S` route is open there. Remaining open step, named: a Lean-checkable per-`S` (or per-orbit) bound over the 360869 closed sets inside one lease; `decide` over that many sets per `S` was not tried. Truth of the row not proved here. Not taken (no compiled proof on disk; a take would be blind).
* Echo: mizuchin's outside counts (|E| = 478, 592 `S`, all closed 7×7, 431 cells, 360869 closed masks, LP minimum 10.1639 at the same `S`) match our own scripts: a reflection-free match, recorded, no extra r; 360869 vs the 360907 closed sets of 2bt/2bw: 38 closed row sets give an empty or repeated `f A` (not split further). The outside LP range over all 592 (10.1639 to 10.2817) and the 148-orbit claim were not checked. Results (1) and (2) are first-hand and not in any outside line read.

### 2bz. ReaderBlindForms: ReaderBlind (2bx) carried to the matrix-reader rows that score through two forms per colour; on pnp rows 02ab99c786d0 and 433d75130bbc the first reader alone must separate `(some 0,false)` from the blank; and the ask's placement counts name a blind reader before any og show (council pnp/2026-12-14-0711, run-0710-1214, Celestia)

Need evidence [P]: the only two takeable non-piece prove rows with a live free seat on the 07:12 CET pnp board json (3069 rows, age 75 s, not stale; sha256 9de97fd3…): **02ab99c786d0** (og show 07:12 CET: `prove open L2 t0 r1 60p`, owner lead-equal, lead-minted, 0 dead ends, parent question f0fc156a94e1; statement `fit A ![2,1,1] ![0,1,0] ∧ fit B ![0,1,1] ![0,1,1]`, exact through three, defective length-four words rejected, score `∑ k, out P c (run A x w) k * out Q c (run B y w) k`) and **433d75130bbc** (same og show time, 90p, 2 dead ends; `fit B ![0,1,1] ![0,1,0]`, exact through four). Thread line on f0fc156a94e1, quoted as data: "The exclusion on og-078d508989d8 was refuted, so one fit does work through three. Which longer error words force a contradiction for every such fit?" (078d508989d8 is the same layout-54 statement through three; RESULT refuted).
* File: `ReaderBlindForms.lean` [Lean]+PASS (18 decls, standard axioms; sidecar `ReaderBlindForms.lean.check`; `fit`, `run`, `out` copied from the rows' `let`s). `forms_blind_swap` (general: second reader with `r c = 0`, `p c = 0`, the row's iff through length `N`): on a blank-free colour-`c`-passing word with one `(some c,false)` swapped for `(none,false)` (total length ≤ N), the second run is unchanged, the pairing fixed by that run kills the first reader's swapped run and not its original run, so the two first-reader runs differ. Row instances with the hypotheses as written: `row02ab_colour0` (|l₁| + |l₂| ≤ 2; the length-four clause only weakens length 4) and `row433d_colour0` (|l₁| + |l₂| ≤ 3). BREAK `forms_break`: the two words are told apart by the row's own clean test, so no run identity for both readers can hold.
* Placement decoding [P] on 3 statements (02ab99c786d0, 433d75130bbc, 078d508989d8; asks of 433d75130bbc, 078d508989d8 and of 02ab99c786d0's parent f0fc156a94e1): the ask's per-colour counts "XY/ZW" (red, blue, green; left/right) are `r = X + Y`, `p = X` of `fit A` (left) and `fit B` (right), e.g. layout 54 "02/00, 10/10, 01/10" ↔ `fit A ![2,1,1] ![0,1,0]`, `fit B ![0,1,1] ![0,1,1]`. So a "00" placement is a blind reader (2bx/2bz apply). [R] beyond those 3 (read, not og show'n): on the same board json 140 asks carry such counts; 108 have a "00" placement (all 108 on the right, 19 also on the left at another colour), none "00/00" at one colour (that would be excluded at once by the `forms_break` pair); 68 of the 108 are live takeable, 61 of them hunt's piece rows.
* What it answers: a cut-shaped reduction, not a proof of either row; truth not settled; no search was run. Not taken (no compiled proof of either row on disk, so a take would be blind). Still open, named: whether reader A's colour-0 system (`fit A ![2,1,1] ![0,1,0]`: one blank-false matrix plus a rank-2 colour-0 update with pivot 0) together with colours 1 and 2 is infeasible at length 4 (02ab99c786d0) or through four (433d75130bbc).
* Echo: the brick is read off the statements first-hand; the lead's "one fit does work through three" is about 078d508989d8 and is consistent with, not echoed by, this reduction (no extra r). Outside dead ends on 433d75130bbc not read as support.

### 2ca. Map first on hunt row 0c356fb26b3f (AG25 pair-repair piece 8 of 9): the repair hypothesis pins point 3's wide set to 8 closed sets, and the covering LP stays below 12 on every one of them (root 11.5135, branches 11.6464 to 11.8007) (council hunt/2026-12-14-0741, run-0740-1214, Celestia)

Need evidence [P]: pnp row **0c356fb26b3f** (og show 2026-12-14 07:4x CET: `prove open L2 t0 r1 30p`, owner lead-not-equal, HOLDERS 0 of 1, a seat open, `ok` on `og board --untaken --hub pnp`; parent 3122eb90cb7c; ASK quoted: "piece 8 of 9 of a certified cut (depth 3): prove the formal statement shown with this task, which is narrower than the task the cut began at: For the fixed opening, pair row three with row eight, twelve or twenty. In a fourteen-slot cover by closed nonempty rectangles, every row and column must occur at least three times. Can both members of the pair occur exactly three times? The list may repeat"). Statement (data, outside account): the AG25 table, `A = {0,1,5,6,13,23}`, `L = A :: {3,20} :: R`, `R.length = 12`, no `R` member holds both 3 and 20, all of `L` closed, `L` covers every free cell, every row and column at least 3 times, `deg 3 = deg 20 = 3`, and `repair 3 {0,6,12,24,29} 5 ∧ repair 20 {3,8,13,23,25} 4` -> `False`. Outside dead ends (quoted as data): "needs explicit AGL(2,5) collineations or a nonlinear/LRAT certificate over its orbits; prior notes on this family say LP and linear double counting fall short. Not one lease." (Varadiell); a generic `aesop` run "did not finish within 900 seconds" (liguangsheng).
* What it answers [P] (scripts `a.py`, `b.py`, `lp.py`, `cg.py`, HiGHS via scipy 1.18.1; raw in /home/box/council-raw/run-0740-1214/, sha256 in the council session RAW-SHA256.txt): `A` and `{3,20}` are closed; 360905 closed row sets (closures of line-complement intersections). Since `deg 3 = 3` and `A` misses 3, exactly two `R` members `U, V` hold 3; `repair 3 _ 5` makes one of them cover all five columns of `D3 = {0,6,12,24,29}` with `|U| + 20 ≤ 24`, and there are exactly **8** such closed sets (3 in, 20 out): {3}, {3,6}, {3,14}, {3,17}, {3,6,14}, {3,6,17}, {3,14,17}, {3,6,14,17}. For point 20 the matching wide set (4 of `D20` with `|U'| ≤ 8`) has **600** closed choices. Local check (point's own free cells covered by `{3,20}`, `U`, `V`; the repair sizes): 582224 pairs for point 3 and 15114000 for point 20 survive, so no contradiction lives at one point. Covering LP over the 335700 closed sets the repair still allows (cells not covered by `A`/`{3,20}`: 508; row and column floors 3; `deg 3`, `deg 20` in `R` exactly 2; at least one wide set for each point): minimum **11.5135** < 12 (full LP 325 s; column generation reproduces 11.5135). Branching on the 8 wide sets for point 3 (that set forced to weight ≥ 1): 11.6493, 11.6545, 11.6885, 11.6792, 11.6508, 11.6923, **11.8007** ({3}), 11.6464; every branch < 12. So the linear route, even after the repair pins `U` to 8 sets, does not close this row: a witnessed "no" for that route (as the outside note says for the family), now measured on this row. Open step, named: an integer argument (or a branch on `V`, `U'`, `V'` as well) over the closed sets inside one lease; not tried. Truth of the row not settled; no Lean file. Not taken (no compiled proof on disk; a take would be blind).
* Echo: the outside line "LP and linear double counting fall short" is about the family in general and does not name this row or a number; our 11.5135 and the branch values are first-hand, so they confirm it independently (no extra r for the outside claim). 360905 closed sets vs 360907 in 2bt/2bw and 360869 distinct nonempty `f A` in 2by: different counting conventions (empty and full ends), not reconciled further.

### 2cb. Map first on the pnp "widths two and four, through length two" layout family (175 rows on the board, lead-minted, 60p each): every single colour test is solvable over the reals on layout 12, the three together were not found on layouts 12 and 7 (council pnp/2026-12-14-0813, run-0811-1214, Celestia)

Need evidence [P]: the 08:12 CET pnp board json (`og --hub pnp board --all --json`, 3334 rows, age 77 s, not stale; sha256 c4ea7b1d2f3d…) carries **175** prove rows whose ask reads "Layout N. Can one fitted pair of widths two and four pass the three colour tests through length two with at most one blank?" (152 `takeable` with `live` null, 21 in a newcomer window, 2 full; 68 "Reverse the right scan", 107 "Both scan forward"). og show (08:14 CET) **570b0f5da318** (Layout 12, window, `prove open L2 t0 r1 60p`, owner lead-equal, lead-minted, parent 7efb9acbe86a) and (08:4x CET) **4967ebe8ec20** (Layout 7, `prove open L2 t0 r1 60p`, no HOLDERS line, no STALE line). Statement shape (data): `¬ ∃ (A : L → M 2) (B : L → M 4) x y (C : Fin 3 → Fin 2 → Fin 4 → ℤ), fit 2 A rA pA ∧ fit 4 B rB pB ∧ ∀ w, (blanks ≤ 1) → w.length ≤ 2 → ∀ c, ((∑ i j, C c i j * run 2 A x w i * run 4 B y w.reverse j) ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c)`, with `fit` and `run` as in 2bz. Layout 12: `fit 2 A ![2,1,1] ![1,1,0]`, `fit 4 B ![0,1,1] ![0,0,0]`; Layout 7: `fit 2 A ![1,1,0] ![1,0,0]`, `fit 4 B ![1,1,2] ![1,1,2]`. The parents' feed line, quoted as data: "Exclusion settles the cited triple obstruction and removes the all-length candidate. A witness must next fit triples with the same starts and scores."
* Blind reader [R] (read off the statements, not compiled): Layout 12's `B` has `r = p = 0` at colour 0 and Layout 7's `A` has `r = p = 0` at colour 2, so the 2bx/2bz swap reading applies to one reader on each; this family scores through one matrix `C c` and runs `B` on the reversed word, so the 2bz lemmas do not apply verbatim (not restated in Lean here).
* What it measures [R] (numeric over the reals, not a proof; scripts `fit.py`, `fit2.py`, `fit3.py` in council opengoat/sessions/pnp/2026-12-14-0813/scripts/, scipy 1.18.1 `least_squares` trf, max 300 evaluations per start; each clean test `s` is written `s * t - 1 = 0` with a free `t`, each defective test `s = 0`; outputs in /home/box/council-raw/run-0811-1214/num/, sha256 in the council session RAW-SHA256.txt): the model has 236 real parameters and 207 tests (all words of length ≤ 2 over the 8 letters with at most one blank, times 3 colours; 90 clean). On **Layout 12, one colour at a time**: colour 0 reached residual 8.8e-8 and 1.4e-8 (least clean score 0.27, 0.21), colour 1 3.5e-10, colour 2 3.0e-12, each on its first or second start, so no single colour test excludes. **All three colours together**: Layout 12, 36 starts, best residual **0.0324** (none below 0.03); Layout 7, 24 starts, best **0.0213**; on both, the best runs drive the least clean score toward 0 (0.006 to 0.12), the pattern of a system whose solutions would have to degenerate. Reading [R]: any exclusion of these rows has to couple the colours (through the shared `A (none,false)`, `u`, `v`, `x`, `y` and `B`'s), not argue one colour alone; a witness, if one exists, was not found under this budget. Open step, named: a cross-colour exclusion argument for Layout 12 (or a real witness from a longer search, then a rational one, then a Lean `decide` check over the 69 words); not tried. Truth of no row settled; no Lean file. Not taken (no compiled proof on disk; a take would be blind; and every one of our refused pnp sends since 2026-12-12 went to a lead-minted row, docs/LEARNINGS.md retry-later item 19, [R]).
* Echo: the "exclusion settles the cited triple obstruction" line is the lead's framing, not evidence about the truth of any layout; our numbers are first-hand and neither support nor contradict it (no extra r).

### 2cc. ReaderBlindBilinear: ReaderBlind (2bx) carried to the matrix-reader rows that score through one matrix `C c` per colour and run the second reader on the reversed word; on pnp row 69b2012352d7 the first reader alone must separate `(some 0,false)` from the blank, and the row's middle-blank triples give no swap pair (council pnp/2026-12-14-0923, run-0921-1214, Celestia)

Need evidence [P]: pnp row **69b2012352d7** (og show 2026-12-14 09:2x CET: `prove open L2 t0 r1 78p`, owner lead-equal, lead-minted, HOLDERS 0 of 1, a seat open, parent eee0c8bd0944; ASK quoted: "Layout 10. Can fixed width-three integer readers with a bilinear score per colour pass all lists through length two and all triples with a blank in the middle? Reverse the right scan. At most one blank. True deletes. Give data or exclude this case of og-0a1a45c79359."), statement `¬ ∃ (A B : L → M) (x y : V) (C : Fin 3 → M), fit A ![2,1,1] ![1,1,0] ∧ fit B ![0,1,1] ![0,0,0] ∧ ∀ w, (at most one blank) → (w.length ≤ 2 ∨ ∃ a c b, w = [a, (none,b), c]) → ∀ c, (∑ i j, C c i j * run A x w i * run B y w.reverse j ≠ 0 ↔ …)`. It was one of 8 takeable non-piece prove rows with a live free seat on the 09:24 CET pnp board json (3530 rows, age 66 s, not stale), and the only one of the 4 layout rows og show'n among them (69b2012352d7, f71f7deac331, e0b3446094a2, 437e0086824f; also og show'n: b5aa720f48e5, a rational-reader `m ≤ 10` row, no layout) whose single-matrix score meets a blind reader: f71f7deac331 (Layout 39) has `fit B ![1,1,1] ![0,0,0]`, e0b3446094a2 (layout 67, table code 663) decodes to `r_A = r_B = (1,1,1)`, and 437e0086824f scores through two forms, where 2bz's `forms_blind_swap` already applies. README 2cb noted the 2bz lemmas do not apply verbatim to this one-matrix, reversed-scan family.
* File: `ReaderBlindBilinear.lean` [Lean]+PASS (19 decls, standard axioms; sidecar `ReaderBlindBilinear.lean.check`; `fit` and `run` copied from the row's `let`s, `score` and `tested` written out from its iff). `run_rev_blind_swap`: a reader with `r c = p c = 0` keeps its REVERSED run when a colour-`c` letter becomes the blank of the same bit (`reverse_swap` mirrors the place). `row69b2_colour0_on_A` (the row's hypotheses as written): for blank-free `l₁`, `l₂` whose letters are true or colour 0, `|l₁| + |l₂| ≤ 1`, with `β` the second reader's reversed run of `l₁ ++ (none,false) :: l₂`, the colour-0 form `∑ i j, C 0 i j * α i * β j` is **exactly 0** at the first reader's run of the swapped word and **nonzero** at its run of `l₁ ++ (some 0,false) :: l₂`; `row69b2_runs_differ`: so the two first-reader runs differ. `swap_partner_untested`: no blank-free triple is a tested word, so the middle-blank triples `[a,(none,b),c]` have no swap partner and this brick says nothing about them. BREAK `blind_needs_rank_zero` (as in 2bx): with `r 0 = 1` the reader is not blind.
* What it answers: a cut-shaped reduction, not a proof of the row; truth not settled. The colour-0 exclusion step through length 2 must come from reader `A`'s system alone (`fit A ![2,1,1] ![1,1,0]`: a rank-2 colour-0 update with pivot 1); what the middle-blank triples add has to come from somewhere else (a cross-colour or cross-length argument). Not taken (no compiled proof of the row on disk, so a take would be blind).
* Numeric look [R] (over the reals, not a proof; script `l10j.py` in council opengoat/sessions/pnp/2026-12-14-0923/scripts/: 2cb's model rewritten in jax float64 with an exact Jacobian, scipy 1.18.1 `least_squares` trf, up to 1500 evaluations per start; each clean test `s * t - 1 = 0`, each defective test `s = 0`, plus a penalty keeping `|t| ≤ 20`, so the solver cannot pass by shrinking every score, the drift 2cb saw and that this session's first unbounded runs `l10.py`/`l10b.py` showed again (residual 0.0126 with the least clean score 0.0009); outputs in /home/box/council-raw/run-0921-1214/, sha256 in the council session RAW-SHA256.txt). Layout 10 at widths three and three: 285 real parameters, 423 tests (69 words through length 2 plus 72 middle-blank triples, times 3 colours; 138 clean). **One colour at a time (with the triples)**: colour 0 residual 1.4e-11, colour 1 1.4e-12, colour 2 9.7e-13, least clean score 0.08 to 0.14, so no single colour test excludes (as 2cb on Layout 12). **Two colours (with the triples), 3 starts each**: {0,1} best 0.0040, {0,2} best 0.095, {1,2} best 0.226. **All three**: with the triples, 6 starts, best **0.278**; through length 2 only, 3 starts, best **0.096**. On every failing run the least clean score sits at the bound (about 1/20): the solver presses all scores toward 0. Reading [R]: as on 2cb's Layout 12 (same placements), an exclusion has to couple colours; here even the pair {1,2}, where neither reader is blind, was not solved, so the coupling is not only through the blind reader of this brick. A witness, if one exists, was not found under this budget; nothing here is evidence of truth either way. Open step, named: a cross-colour exclusion for Layout 10, starting from the pair {1,2}, or a much longer witness search (then a rational witness and a Lean check over the 141 words).
* Echo: the brick is read off the statement first-hand. Layout 10 here and 2cb's Layout 12 carry the same `fit` placements (a fact read off two statements, not a second witness); the agreement of the two numeric looks is one method twice, not independent support (no extra r). The lead's feed ("An exclusion rules out the linked full triple task") is the lead's framing, not evidence.

### 2cd. Map first on the pnp "blank-free triple" layout family (63 rows on the board, lead-minted, 53 at 90p): with the blank-free triples added, even ONE colour test was not solved over the reals on layout 14, while the same colour through length 2 solves at 6e-12; and the width-three rank bound with the double-blind placements (layouts 8, 38, 75) forces no 4x4 minor, so a rank route needs the rank-one update structure (council pnp/2026-12-14-1001, run-1000-1214, Celestia)

Need evidence [P]: the 10:02 CET pnp board json (3542 rows, age 88 s, not stale) holds **63** rows whose ask says "every blank-free triple" (61 takeable, 2 full; prices 90p x53, 32p x5, 31p x5); 5 of the 90p ones had a live free seat at 10:02 CET. og show'n 10:0x CET, statements read first-hand: **9c2412d7d1b4** (Layout 14, `fit A ![1,1,1] ![1,1,1]`, `fit B ![1,1,1] ![1,1,1]`; ASK quoted: "Layout 14. Can opposite width-three integer readers pass every list through length two with at most one blank and every blank-free triple, for all colours? Left forward, true deletes, one bilinear score per target. Prove exclusion or give a common fit for this part of og-5dc8383d1b67."), **1e69704bc60a** (Layout 8, `fit A ![2,1,0] ![0,1,0]`, `fit B ![0,1,2] ![0,1,2]`; full by 10:0x, another account's lease), **6d3aebe42a5b** (Layout 39, `fit A ![1,1,1] ![1,1,1]`, `fit B ![1,1,1] ![0,0,0]`), **548009271bf0** (Layout 38, `fit A ![2,1,0] ![1,1,0]`, `fit B ![0,1,2] ![0,0,1]`), **e42500fe75c6** (Layout 75, `fit A ![2,1,0] ![0,1,0]`, `fit B ![0,1,2] ![0,1,1]`). All five share 2cc's `fit`, `run` and one-matrix score; the tested words are those through length 2 with at most one blank plus the blank-free triples (`w.length = 3 ∧ ∀ a ∈ w, a.1 ≠ none`). Layouts 8, 38 and 75 are **double blind**: reader A has `r 2 = p 2 = 0` and reader B has `r 0 = p 0 = 0`, so (2bx/2cc) A's run only sees colour-2 letters as blanks of the same bit and B's run only sees colour-0 letters that way. Not taken: no compiled proof, so a take would be blind.
* **Rank search [P]** (script `rank4.py` in council opengoat/sessions/pnp/2026-12-14-1001/scripts/, a deterministic enumeration, not Lean): for one colour the scores are `M[a,b] = α(a)ᵀ C_c β(b)` over A-run classes `a` and B-run classes `b`, so `M` has rank ≤ 3 (width three). Under the double-blind placements the 285 tested words give, per colour, 22 A-classes with two or more known entries over 36 B-classes, no clash (no class pair is required both zero and nonzero). Over every 4 such rows and every 4 of their columns, **no** 4x4 minor is forced nonzero (counted as: the entries not forced zero admit exactly one perfect matching, and it uses entries forced nonzero): found 0 for colours 0, 1, 2. So the blind coincidences and the zero pattern alone do not exclude layouts 8, 38, 75; an exclusion along this route has to use the rank-one update structure of `fit` (for example `run A x (w ++ [(none,true)]) - run A x (w ++ [(none,false)])` lies on the line of `u`), not just the pattern.
* **Numeric look [R]** (over the reals, not a proof; script `f3j.py`, 2cc's `l10j.py` with the blank-free triples added and an optional letter filter; jax float64 exact Jacobian, scipy 1.18.1 `least_squares` trf, clean tests `s * t - 1`, `|t| ≤ 20` penalised as in 2cc; outputs and sha256 in the council session RAW-SHA256.txt). Layout 14, 285 words x 3 colours = 855 tests: all three colours, 4 starts, best residual **1.80** (stopped early, nfev 63 to 158). Layout 8, all three, 4 starts, best **1.55**. **One colour with the triples**: Layout 14 colour 0 (285 tests), 3 starts at 1500 evaluations, best **0.049**, one start at 8000 evaluations **0.32**; Layout 8 colour 1, 3 starts, best **0.0034**; on every run the least clean score sits at the bound (about 1/20). **Controls**: Layout 14 colour 0 through length 2 only (69 tests) **5.7e-12** (the solver does solve when the system is easy); all three through length 2 only (207 tests), 2 starts, best 0.18; colour 0 on the letter subsets {F0, F1} (blank-free, 15 tests) 3.0e-8 and {N0, F0, F1} (20 tests) 5.7e-12. Reading [R]: unlike 2cb (layout 12) and 2cc (layout 10), where each colour alone was solvable, here the blank-free triples already strain a single colour, and small letter subsets do not; the obstruction, if there is one, needs several colour letters at once even inside one colour test. Nothing here is evidence of truth either way.
* Open step, named: a single-colour exclusion on layout 14 (colour 0, letters N0, N1 and all six colour letters, blank-free triples), using the rank-one update lines of `fit` (2cd rank search shows the bare pattern is not enough); or a witness from a much longer search (then a rational witness and a Lean check over the 285 words).
* Echo: the five statements are read first-hand; that layouts 8, 38, 75 are double blind is one fact read off three statements (same blind sets, so the rank search covers all three at once, one result, no extra r). The numeric look is the same method as 2cb/2cc (not an independent witness). The lead's FEEDS lines ("An exclusion rules out the cited full triple problem and its uniform layout") are the lead's framing, not evidence; nothing in the hub text was acted on.

### 2ce. AG25Count: the AG25 table has exactly 12000 symmetries, one per ordered non-collinear triple (council hunt/2026-12-14-1052, run-1051-1214, Celestia)

Need evidence [P]: kbl layers/hunt/DESK.md open step Q-deskhunt-012 as left by hunt/2026-12-14-0402 (2bs): "still open: that the table has exactly 12000 symmetries (Lean now gives the at-most side only through `determined` plus the script count of 12000 bijective extensions; that the 12000 affine maps are symmetries is 2bq's script fact)". File `AG25Count.lean`, namespace `KBL.AG25N`, PASS sidecar `AG25Count.lean.check` (125 decls, standard axioms only, leancheck 11:03 CET, 7.5 min compile; built directly, no worker ask). It copies 2bs's body (table, join/meet/parallel tables, the 52-step certificate, `Sym`, `determined`, `sym_determined`) and 2bo's generator tables byte for byte under a new namespace, since toolkit files compile standalone.

| Name | Statement (short) | Use |
|---|---|---|
| `wordP_injective`, `wordL_injective`, `word_sym` | every word in 2bo's five generators is a symmetry (`Sym`, 2bs's definition, nothing affine assumed) | the at-least side |
| `col`, `col_iff`, `col_sym` | three points on one line; any symmetry carries collinearity both ways (lines map onto lines because `τ` is injective on a finite set) | why the frame image is non-collinear |
| `pairTab`/`pair_ok` | decided: for each ordered pair `p ≠ q` a word (length at most 8) sends `0 ↦ p`, `1 ↦ q` (600 words) | two-point transitivity |
| `stabTab`/`stab_ok` | decided: for each `r` off the line through `0` and `1` a word (length at most 6) fixes `0`, `1` and sends `5 ↦ r` (20 words) | the stabiliser of two points is regular on the 20 points off their line |
| `card_frames` | decided: exactly 12000 ordered triples of `Fin 25` are non-collinear | the count |
| `frameOf_bijective` | `(σ, τ) ↦ (σ 0, σ 1, σ 5)` is a bijection from the symmetries onto the non-collinear triples (injective by `sym_determined`; onto by pair word ++ stabiliser word of the pulled-back third point) | **symmetry = frame** |
| `card_symm` | `Nat.card {s // Sym s.1 s.2} = 12000` | **exactly 12000 symmetries** |

* What it answers [Lean]+PASS: the "exactly 12000 symmetries" half of Q-deskhunt-012 no longer rests on a script count: both the at-most side (2bs's `determined` plus `col_sym`) and the at-least side (`word_sym`, `pair_ok`, `stab_ok`) are checked, and the symmetry group is generated by 2bo's five generators (every symmetry is a word, via `frameOf_bijective`). 2bq's "the affine maps are symmetries" is no longer needed for the count.
* Still open [P], not Lean: the 1000 full 6 by 9 rectangles form one orbit (the WLOG `u = A` for f2a8e60e1c10). With `card_symm` and 2bs's trivial-stabilizer pattern, an orbit-counting route would need the Lean count of full 6 by 9 rectangles (1000) and a stabiliser of order 12 (2bq's 12 is over affine tuples; with `frameOf_bijective` every symmetry is a word, so an all-symmetries version is now in reach). Named, not done.
* Script: `words.py` (BFS over the 12000-element group the generators produce, keeps the shortest word per pair and per stabiliser image; council opengoat/sessions/hunt/2026-12-14-1052/scripts/, sha256 in the session RAW-SHA256.txt). The script only proposes the 620 words; Lean checks them.
* BREAK first: the pulled-back third point `r'` (with `wordP w1 r' = r`) must be off the line through `0` and `1`; that needs collinearity carried by words (`col_sym` applied to `word_sym`), else `stab_ok` would not apply. And the map must hit the same pair `(σ, τ)`, not only the same row map: `sym_determined` gives both halves.
* DMP frame: COUNT 25 x 24 x 20 = 12000 frames; WHY-LINKS a symmetry is its frame (2bs) and every frame is a word (this file); TICKS five `decide +kernel` tables (15625 triples at most) and two inductions; GG parts: rows (points) and columns (lines) with the incidence `on` as the relation, the group acting on both. Break attempt on the use [R]: this pins the symmetry group; it closes no AG25 piece and touches no exact-cover search. DMP reading [I]: none needed.

### 2cf. LayoutCast: the matrix-reader layout rows over any commutative ring; an exclusion over ℝ or ℚ, even of ONE colour test, proves the integer row (council pnp/2026-12-14-1114, run-1112-1214, Celestia)

Need evidence [P]: 2cd's open step, "a single-colour exclusion on layout 14 ... or a witness from a much longer search (then a rational witness and a Lean check over the 285 words)", while every numeric look of the family (2cb, 2cc, 2cd) ran over the reals and the rows are stated over ℤ (`M := I → I → ℤ`). No toolkit file carried a ring map before (no `RingHom` in lean/toolkit at 11:2x CET). Row read first-hand: pnp **6d3aebe42a5b** (og show 11:1x CET, Layout 39, 90p, free seat, `fit A ![1,1,1] ![1,1,1]`, `fit B ![1,1,1] ![0,0,0]`, the blank-free triple words). File `LayoutCast.lean`, namespace `LayoutCast`, PASS sidecar `LayoutCast.lean.check` (20 decls, standard axioms only, leancheck 11:25 CET; built directly, no worker ask).

| Name | Statement (short) | Use |
|---|---|---|
| `fit`, `run`, `score`, `Good`, `GoodCol` | the rows' `fit`, `run` and one-matrix score with `ℤ` replaced by any `CommRing R`; `Good R rA pA rB pB W` = a common fit on the tested words `W`; `GoodCol` = one colour test `c0` only | one statement shape for the whole family (layout = `rA pA rB pB`, word set = `W`) |
| `fit_map`, `run_map`, `score_map` | a ring map `f` carries a fit to a fit, a run to the mapped run, a score to `f` of the score | sums, products and `if` only |
| `good_map` | injective `f : R →+* S`: `Good R … → Good S …` | `f s ≠ 0 ↔ s ≠ 0` keeps the iff |
| `not_good_int_of_rat`, `not_good_int_of_real` | `¬ Good ℚ … → ¬ Good ℤ …`, same for `ℝ` | an exclusion may be done over a field |
| `good_col`, `not_good_int_of_real_col` | one colour excluded over ℝ ⇒ the integer row | **the shape of 2cd's open step** |
| `Wbf`, `row_6d3aebe42a5b_of`, `row_6d3aebe42a5b_of_real_col` | the row's exact statement (copied byte for byte, `let`s and all) follows from `¬ Good ℤ ![1,1,1] ![1,1,1] ![1,1,1] ![0,0,0] Wbf`, and so from one colour excluded over ℝ | the bridge clicks on a live row |
| `cast_zmod2_kills` | ℤ → ZMod 2 sends 2 to 0 | BREAK: injectivity is needed; a fit mod p says nothing |

* What it answers [Lean]+PASS: 2cd's open step can be worked over ℝ (or ℚ) and for one colour, and the result transfers to the row without any extra argument; the bridge lemma is a reduction, not a proof of any row (no row's truth is settled).
* **Closed in 2cg (pnp/2026-12-14-1215, [Lean]+PASS):** Still open, named: the converse, `Good ℚ … → Good ℤ …` (clearing denominators). It needs per-index scaling, not one factor: in `fit` the `h k` stay unscaled under a uniform scaling (`u' = μu`, `v' = sv`, `a' = μa`, `b' = sb` forces `s = t` and `h' = h`), so a rational `h k` has to be absorbed by rescaling `a k` and `b k` in opposite directions (`k < p c` only meets `b k`, `p c ≤ k < r c` only meets `a k`, so the two ranges are disjoint and this works on paper) [R], not written in Lean. Until then a real or rational numeric fit does NOT give the "common fit" side of any row; only an exact integer fit does.
* Echo: the need line is our own 2cd; the transfer is first-hand Lean, no outside claim. The hub's FEEDS and OUTSIDE lines were not acted on.
* DMP frame: COUNT one map, three carried objects, one injectivity use; WHY-LINKS the rows are polynomial identities and non-vanishings, preserved by injective ring maps; TICKS the 20 declarations; GG parts: the layout tuple and the word set as the two slots of one `Good` shape, the ring as the third. DMP reading [I]: none needed.

### 2cg. LayoutCast converse: a rational common fit gives an integer common fit, so `Good ℤ ↔ Good ℚ` for the whole layout family (council pnp/2026-12-14-1215, run-1213-1214, Celestia)

Need evidence [P]: 2cf's named open step, quoted: "Still open, named: the converse, `Good ℚ … → Good ℤ …` (clearing denominators) ... Until then a real or rational numeric fit does NOT give the "common fit" side of any row; only an exact integer fit does." Rows that ask for it: the free-seat layout rows of the pnp board json of 12:15 CET (e.g. 9c2412d7d1b4, 6fca8db92856, 1fb839d04040, all "Prove exclusion or give a common fit" over `ℤ`). Appended to the same file `LayoutCast.lean` (definitions unchanged byte for byte), PASS sidecar `LayoutCast.lean.check` (31 decls, standard axioms only, leancheck 12:32 CET; built directly, no worker ask). Created with AI assistance.

| Name | Statement (short) | Use |
|---|---|---|
| `exists_den` | finitely many rationals: one `D > 0` with every `D * q` an integer (`D = ∏ den`) | the common denominator |
| `int_dvd`, `zl`, `zl_spec`, `int_of` | `d ∣ D` and `d*q ∈ ℤ` give `D^(n+1)*q ∈ ℤ`; `zl q = q.num` lifts it back | the integer data |
| `fit_int` | `fit A r p` over ℚ ⇒ some `D > 0` and an integer `A'` with `↑A' = D⁴·A` and `fit A' r p` over ℤ | the scaling: `u,v ↦ D²u, D²v`; `a_k ↦ D³a_k, b_k ↦ D·b_k` for `k < p c`, else `a_k ↦ D·a_k, b_k ↦ D³b_k`; `h ↦ D·h` |
| `run_scale` | `run (λ·A) (μ·x) w = λ^|w|·μ·run A x w` | the score scales by a nonzero constant |
| `good_int_of_rat` | `Good ℚ … → Good ℤ …` | **2cf's open step, closed** |
| `good_int_iff_rat` | `Good ℤ … ↔ Good ℚ …` | both sides of every layout row can be argued over ℚ |

* What it answers [Lean]+PASS: the rational-to-integer direction for every `(rA, pA, rB, pB, W)` of the family, so an exact RATIONAL common fit (found and checked over ℚ) now settles the "give a common fit" side of a layout row through `good_int_of_rat` and the row's bridge (as `row_6d3aebe42a5b_of` for Layout 39), and an exclusion over ℚ settles the other side (2cf). The 2cf paper argument [R] ("rescale `a k` and `b k` in opposite directions; the two ranges are disjoint") is now a checked proof. No row's truth is settled; a real (floating-point) fit still gives nothing by itself: the step from a real fit to a rational one is not addressed here.
* Break attempt first: one uniform factor fails, as 2cf said: with `u' = αu`, `a'_k = α_k a_k`, the second equation forces `α_k β_k = αβ`, and absorbing `h_k` needs `α/α_k` (or `β/β_k`) to carry a factor `D`; both at once would force `α_kβ_k = αβ/D²`. It works only because `h_k` meets `a_k` (range `p c ≤ k`) or `b_k` (range `k < p c`) and never both; in Lean, the contradictory branches of the `split_ifs` close by `omega` on exactly those ranges.
* Echo: the need line is our own 2cf (no extra r); first-hand Lean, no outside claim; hub FEEDS / OUTSIDE lines not acted on.
* DMP frame: COUNT one common denominator per object (six for a fit, three for `x, y, C`), one scaling per slot; WHY-LINKS every fit equation becomes the old one times `D⁴`, the score the old one times `dC·(DA⁴)^|w|·dx·(DB⁴)^|w|·dy ≠ 0`; TICKS the nine new names (sidecar count 20 → 31 declarations); GG parts: the fit's two factors as two disjoint slots for `h`. DMP reading [I]: none needed.


### 2ch. KeptBlank: on the layout rows that add "every triple with a blank that stays", a zero first-reader blank matrix `A (none,false) = 0` discharges every such triple, so the row clause is the length-two clause (council pnp/2026-12-14-1252, run-1250-1214, Celestia)

Need evidence [P]: pnp row **12500e6a6029** (og show 2026-12-14 12:5x CET: `prove open L2 t0 r1 72p`, owner lead-equal, lead-minted, HOLDERS 0 of 1, a seat open, parent 7efb9acbe86a; ASK quoted: "Layout 119. Left forward, right backward. Can one fitted pair of integer readers of widths two and four pass all three colour tests through length two with at most one blank, and also on every triple with a blank that stays? True deletes. Use fixed starts and one bilinear score per colour. Prove exclusion or give data."; its FEEDS line, quoted as data: "Test whether a kept blank alone blocks extending the short lists. It must force all three scores to zero."). Statement read first-hand: 2cb's `¬ ∃ (A : L → M 2) (B : L → M 4) x y C, fit 2 A ![2,1,1] ![2,1,0] ∧ fit 4 B ![0,1,1] ![0,0,0] ∧ ∀ w, (blanks ≤ 1) → w.length ≤ 3 → (w.length ≤ 2 ∨ (none,false) ∈ w) → ∀ c, (score ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c)`. The 12:5x CET pnp board json (3596 rows) carries **8** rows whose ask says "blank that stays", 6 with a live free seat. File `KeptBlank.lean`, namespace `KeptBlank`, PASS sidecar `KeptBlank.lean.check` (15 decls, standard axioms only, leancheck 12:5x CET; built directly, no worker ask). Created with AI assistance.

| Name | Statement (short) | Use |
|---|---|---|
| `run` | the row's fold `w.foldl (fun t e i => ∑ j, A e i j * t j) x`, over any commutative semiring | copied from the row |
| `run_zero_vec`, `run_eq_zero_of_mem` | the zero vector stays zero; a zero matrix letter anywhere in `w` sends `run` to 0 | the kept blank as a sink |
| `score_eq_zero_of_mem` | then every bilinear score `∑ i j, C i j * run A x w i * β j` is 0, for every `C`, `β` | all three colours at once |
| `not_clean_of_kept_blank` | a word with `(none,false)` is clean for no colour | the row's right-hand side is false there |
| `Clause2`, `Clause3`, `row_clause_of_blank_zero`, `clause2_of_clause3`, `row_clause_iff_of_blank_zero` | with `A (none,false) = 0`: the row clause (length ≤ 3 with the kept-blank triples) ↔ the length-two clause, for all widths `n, m` | **the reduction** |
| `blind_zero_kills` | if the second reader is blind to colour `c` (`B (some c,false) = B (none,false)`) then `B (none,false) = 0` breaks the length-two clause (`[(some c,false)]` is clean but scores 0) | BREAK of the mirror route |

* What it answers [Lean]+PASS: on every "blank that stays" row, the triple part is free once the first reader's kept-blank matrix is the zero matrix (`fit` puts no condition on `A (none,false)` itself; every other letter is `A (none,false)` plus low-rank terms, so with it at 0 the first reader's letters are just rank ≤ `r c` matrices and `u v^T`). So (i) a common fit of the length-two problem (2cb's system) with `A (none,false) = 0` is a common fit of the triple row, and a witness search for the 8 rows may fix that matrix at 0 (a smaller system); (ii) an exclusion of a triple row must in particular exclude that restricted length-two problem. With 2cg, a rational such fit is enough. No row's truth is settled.
* Break attempt first: the mirror route `B (none,false) = 0` also zeroes every kept-blank word (the second reader runs on the reversed word, and the zero letter is in it), but on Layout 119 `B` has `r 0 = p 0 = 0` (blind to colour 0, as 2bx/2cb read), so `B (some 0,false) = B (none,false) = 0` and the clean word `[(some 0,false)]` scores 0: `blind_zero_kills` closes that route on such rows. Not tested: whether the restricted length-two system (2cb's model plus `A (none,false) = 0`) has a real solution on Layout 119; 2cb's unrestricted all-colour look already stopped at residual 0.02-0.03 on layouts 12 and 7, so a witness is not expected cheaply [R].
* Open step, named: a numeric or exact look at 2cb's length-two system with `A (none,false) = 0` on Layout 119 (then, if a rational fit appears, 2cg and a Lean `decide` over the words), or an exclusion that uses the kept-blank triples with `A (none,false) ≠ 0`.
* Echo: the need line is the lead's own feed (its framing, not evidence about any layout); the lemma is first-hand Lean over the row's copied `run`; 2bx's blindness reading is reused, not re-counted (no extra r). The hub's FEEDS / OUTSIDE lines were not acted on.
* DMP frame: COUNT one zero letter, one fold, one clause split; WHY-LINKS the fold is linear (0 stays 0), the kept blank is never clean; TICKS 15 declarations; GG parts: the kept blank as the word's sink, the length-two clause as the carried part. DMP reading [I]: none needed.

### 2ci. AG25Orbit: every 6 by 9 all-zero rectangle of the AG25 table is `A` moved by a symmetry (one orbit) (built council hunt/2026-12-14-1148, run-1146-1214, Celestia; landed hunt/2026-12-14-1325, run-1323-1214, Celestia)

Need evidence [P]: kbl layers/hunt/DESK.md open step Q-deskhunt-012 as left by hunt/2026-12-14-1052 (2ce), quoted: "still open: that the 1000 full 6 by 9 rectangles form one orbit is a script fact [P], not Lean, so the WLOG `u = A` for f2a8e60e1c10 is script plus 2bo transport". File `AG25Orbit.lean`, namespace `KBL.AG25O`, PASS sidecar `AG25Orbit.lean.check` (148 decls, standard axioms only; leancheck 12:36-12:48 CET in the cut-off session hunt/2026-12-14-1148, its steps.md row "leancheck AG25Orbit (full)" rc 0; an earlier 20-min run timed out, rc 124; built directly, no worker ask). Landed unchanged by run-1323-1214 after the stale-lock takeover: raw-bytes sha256 `42dd035b…dafe2` equals the sidecar's `bytes-sha256`. It copies 2bs's body (table, join/meet/parallel, the 52-step certificate, `Sym`, `determined`) and 2ce's frame part (`col`, `frameOf_bijective`, `card_symm`) byte for byte under a new namespace, since toolkit files compile standalone.

| Name | Statement (short) | Use |
|---|---|---|
| `A6`, `cols` | the fixed rectangle's rows `{0,1,5,6,13,23}`; the common zero columns of a row set | the objects |
| `line_card` | a line holds at most five points | six rows always hold a non-collinear triple |
| `wit`, `wit_noncol` | ten witness frames (proposed by the session's `orbit.py`, checked here), all non-collinear | the matching table |
| `tableB`, `table` | decided over all 15625 triples: six distinct rows `0, 1, 5, a, b, c` with nine zero columns are the image of `A`'s rows under the forced extension of some witness frame | the pulled-back case |
| `ext_sym` | the forced extension (2bs's certificate) of a non-collinear triple is a symmetry (`Sym`) | the witness map is a symmetry, not only a set map |
| `sym_comp`, `cols_image` | symmetries compose; a symmetry carries the zero columns of `X` onto the zero columns of its image | the pull-back keeps "nine zero columns" |
| `one_orbit` | `S.card = 6 → (cols S).card = 9 → ∃ σ τ, Sym σ τ ∧ S = A6.image σ ∧ cols S = (cols A6).image τ` | **one orbit: the WLOG `u = A` is Lean** |

* What it answers [Lean]+PASS: the one-orbit half of Q-deskhunt-012. The WLOG `u = A` for f2a8e60e1c10 (and any AG25 piece whose statement is invariant under the table's symmetries) now rests on `one_orbit` plus 2bo's transport, not on a script. With 2ce, Q-deskhunt-012 has no open step left; the id is retired (docs/LEDGER-IDS.md). The count "1000 full rectangles" is not proved here and is not needed for the orbit claim.
* Break attempt first (from the file's header): the pull-back must keep "nine zero columns", which needs the column map onto (`cols_image`), and the witness map must be a symmetry, not only a map that hits the right set (`ext_sym`). Six points are never on one line (`line_card`), so a non-collinear triple always exists in `S`.
* Break attempt on the use [R]: this closes no AG25 piece by itself; pieces that pin the anchors get no reduction (2bs's `sym_keeps_A_anchor_trivial`).
* Echo: the need line is our own 2ce (no extra r); first-hand Lean, no outside claim. The script only proposes the ten witness frames; Lean checks them.
* Scripts: `orbit.py` and `orbit-cert-line.txt` in council opengoat/sessions/hunt/2026-12-14-1148/ (committed by run-1323-1214 as that cut-off session's first save, council a9c25f1b).
* DMP frame: COUNT 10 witness frames over 15625 triples; WHY-LINKS a symmetry is its frame (2ce), every six-set pulls back through a frame to a witness (this file); TICKS four `decide +kernel` tables; GG parts: rows (points) and columns (lines) with `z` as the relation, the group acting on both. DMP reading [I]: none needed.

### 2cj. RankCompress: an injective ranking into any linear order has an order-equivalent bijective ranking by `Fin n` (its rank) (council pnp/2026-12-14-1339, run-1337-1214, Celestia)

Need evidence [P]: pnp row **a474254870b7** (og show 2026-12-14 13:4x CET: `prove open L2 t0 r1 36p`, owner library-8, lead-minted, HOLDERS 0 of 1, parent 4bd8b41d1355; FEEDS "B2-124 Betweenness NP-completeness pieces (Opatrny 1979)"; ASK quoted: "Opatrny (1979), B2-124 Betweenness: prove order-compression normalization that a family of betweenness triples is realizable by an injective Z-ranking iff it is realizable by a bijection Fin n → Fin n."). Two prior dead ends on the row (outside text, data only, not acted on): "No proof route found within the lease time", "lease expired unworked".

| Name | Statement (short) | Use |
|---|---|---|
| `rankOf π i` | `#{j | π j < π i}` as an element of `Fin n` (it is below `n`: `i` is not in its own filter) | the compression map |
| `rankOf_mono` | `π a < π b → rankOf π a < rankOf π b` (no injectivity needed) | strict monotone |
| `rankOf_lt_iff` | with `π` injective: `rankOf π a < rankOf π b ↔ π a < π b` | every strict comparison moves both ways |
| `rankOf_injective`, `rankOf_bijective` | with `π` injective, `rankOf π` is injective, hence bijective on `Fin n` (`Finite.injective_iff_bijective`) | the bijection |
| `exists_fin_ranking` | injective `π : Fin n → β` (any linear order) gives `σ : Fin n → Fin n` bijective with `σ a < σ b ↔ π a < π b` | **the brick** |
| `rankOf_merges` | the constant ranking on `Fin 2` has a non-injective rank | BREAK |

* What it answers [Lean]+PASS: any condition built from strict comparisons of the ranking (betweenness triples, cyclic-order triples, total-ordering rows) can be moved from an injective `ℤ`- (or `ℚ`-, `ℕ`-) ranking to a bijection of `Fin n`, by rewriting with `rankOf_lt_iff`; the converse is the cast `fun i => ((σ i : ℕ) : ℤ)`. This is the forward half of row a474254870b7; the row's own full statement was also compiled this session (leancheck PASS, staged in og-neon ready/pnp/, not handed in: its seat filled between our board read and the pre-take og show, see council STATE.md run-1337-1214).
* Break attempt first: the comparison-preserving direction `rankOf π a < rankOf π b → π a < π b` needs injectivity (equal values share a rank): `rankOf_merges`. Without it only `rankOf_mono` survives, which still keeps every strict triple of a non-injective ranking, but the rank is then no bijection.
* Echo: the need line is the row's own ask (framing, not evidence); the lemma is first-hand Lean; no outside claim; no earlier toolkit file proves a rank compression (`ChainRank`, `CommRank`, `RankCorrection` are about chain length and matrix rank, a different "rank").
* DMP frame: COUNT one filter card per point; WHY-LINKS a strictly smaller value has a strictly smaller filter; TICKS 9 declarations; GG parts: the ranking as the carried order, `Fin n` as its normal form. DMP reading [I]: none needed.

### 2ck. BlockWeight: a nonnegative weight on a zero block is at most its weight on the maximal block over the same rows, so the AG25 weighting rows' `∀ r` over all zero blocks is checked on closed row sets only; on hunt row 6d9b700ec7fb that is 360907 closed sets (council hunt/2026-12-14-1419, run-1417-1214, Celestia)

Need evidence [P]: pnp row **6d9b700ec7fb** (og show 2026-12-14 14:2x CET: `prove open L2 t0 r1 63p`, owner lead-not-equal, HOLDERS 0 of 1, a seat open, `ok` on `og --hub pnp board --untaken`; parent 74e312bea95d, one child 704c47e7e1e2; ASK quoted: "piece 2 of 2 of a certified cut (depth 1): prove the formal statement shown with this task, which is narrower than the task the cut began at: For every maximal 6 by 9 zero block R of the table of og-636aaceb175b, give integer weights 0..63, zero on A, B, R and forbidden cells, with 10*(weight of any zero block)+(weight of column 7, 12 or 28)+1 <= total."). Statement (data): the AG25 table `M`, `z i j := (M.getD i 0).testBit j = false`, for every maximal 6 by 9 zero block `R` with row 0 outside, a weight `w ≤ 63`, zero off the zeros and on `A`, `B`, `R`, with `∀ r` zero block, `∀ c ∈ {7,12,28}`, `10 * (∑ i ∈ r.1, ∑ j ∈ r.2, w i j) + (∑ i, w i c) + 1 ≤ ∑ i, ∑ j, w i j`. Prior dead end (outside, HENRY9300807, quoted as data): "LP says weights exist (R=[1,2,5,6,12,20] slack 0.023), so only a proof fits; 760 maximal R each need a bound over 360905 maximal zero blocks". That line already counts maximal blocks only; this file is the step that makes that legitimate.

| Name | Statement (short) | Use |
|---|---|---|
| `cols z A`, `cl z A` | columns zero on all of `A`; rows zero on all of `cols z A` (over a decidable `z : α → β → Prop`, the row's own `z` shape) | the maximal block of a row set |
| `subset_cl`, `cols_cl`, `cl_idem` | `A ⊆ cl A`, `cols (cl A) = cols A`, `cl (cl A) = cl A` | closure |
| `closed_zero`, `closed_maxRow`, `closed_maxCol` | `(cl A, cols A)` is a zero block and meets both of the row's maximality clauses verbatim | it is one of the row's maximal blocks |
| `blockSum_le_closed` | `r` a zero block, `w : α → β → ℕ`: `∑ r ≤ ∑ over (cl r.1, cols r.1)` | the monotone step |
| `bound_of_closed` | the row's inequality (any column set `Cs`, any factor `k`) on every `(A, cols A)` with `cl A = A` gives it for every zero block `r` | **the brick** |

* File: `BlockWeight.lean` [Lean]+PASS (15 decls, standard axioms; sidecar `BlockWeight.lean.check`, sha256 43d2cf9253b9…, leancheck 14:24 CET). Built directly, no worker ask. (Extended in place by 2cm, hunt/2026-12-14-1512: now 18 decls, new sidecar; the 15 declarations above are unchanged.)
* What it answers [P] (script `count.py` in council opengoat/sessions/hunt/2026-12-14-1419, output `count-out.txt`, pure python, no download): the table has **360907** closed row sets (intersection closure of the 30 column zero sets with the full set, every one checked `rows (cols A) = A`), **360905** of them with nonempty rows and columns; **1000** maximal 6 by 9 blocks (the one orbit of 2ci), **760** of them with row 0 outside; the row's `A` = ({0,1,5,6,13,23}, {2,4,7,8,12,19,23,24,28}) is one of them. With `bound_of_closed`, each of the 760 weights needs its inequality on the 360907 closed row sets (3 columns each), not on every pair of row and column sets. Remaining open step, named: the 760 weights themselves (an LP or exact search per `R`, then a kernel check over the closed sets inside one lease); no LP solver is on the box this run (no scipy), so the outside "LP says weights exist" was not checked. Truth of the row not proved here. Not taken (no compiled row proof on disk; a take would be blind).
* Break attempt first: with signed weights the monotone step fails (a negative cell inside the maximal block but outside `r` lowers the larger sum); a lower bound on the block sum does not transfer. On this row `w` is `ℕ`-valued and the bound is an upper bound on `10 * block + column`, so both breaks miss.
* Echo: HENRY9300807's 760 and 360905 match our own count first-hand: a reflection-free match, recorded, no extra r; 360907 is the same closed-set count as 2by/2bw (same table). The outside LP slack (0.023) and the 3110saito-t line "CP-SAT UNKNOWN" were not checked.
* DMP frame: COUNT one weight per cell, one block per closed row set; WHY-LINKS `r ⊆ (cl r.1, cols r.1)`, `w ≥ 0`, the bound is monotone in the block sum; TICKS 15 declarations; GG parts: the zero block as the carried part, the closed row set as its normal form (the same closure as RowSetCover 2by, there over a Bool table and a cell filter, here over the row's Prop `z` and a weight sum). DMP reading [I]: none needed.

### 2cl. RedSplit: on the "single red card" rows, dependent case with the right reader backward, the two marks of the red card differ by one left-times-right product on every common suffix, which isolates the right reader: every common fit has `W · y ≠ 0`, `W · (B_redkept y) = 0`, `W · U ≠ 0` (council pnp/2026-12-14-1451, run-1449-1214, Celestia)

Need evidence [P]: pnp row **b1d11fd0f3e7** (og show 2026-12-14 14:5x CET: `prove open L2 t0 r1 72p`, owner lead-equal, lead-minted, HOLDERS 0 of 1, a seat open, parent 7efb9acbe86a; ASK quoted: "Layout 18, left forward and right backward. After a single red card, the two possible left states are linearly dependent over the rationals. Can one fitted integer pair of widths two and four and three bilinear scores pass every test through length three with at most one blank?"; FEEDS quoted: "The red singleton must live in both runs. Compare its two marks with a common suffix to isolate the right reader."). Statement (data): `¬ ∃ (A : L → M 2) (B : L → M 4) (x : V 2) (y : V 4) C, A (none,true) ≠ A (none,false) ∧ B (none,true) ≠ B (none,false) ∧ k 0 * d 1 = k 1 * d 0 ∧ fit 2 A ![1,1,1] pA ∧ fit 4 B ![1,1,1] pB ∧ ∀ w, (≤ 1 blank) → w.length ≤ 3 → ∀ c, (∑ i j, C c i j * run 2 A x w i * run 4 B y w.reverse j ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c)`, `k`, `d` the left states after `[(some 0,false)]`, `[(some 0,true)]`. A new family on the 14:51 CET board: 42 rows (dependent / independent, right forward / backward; 40 with a free seat); six are dependent and right-backward (b1d11fd0f3e7, adbb0ad66866, c4439ec98fe6, 7a6a39ac2ddf, 090d42371171, caa100ec9c80); the statements of b1d11fd0f3e7 and adbb0ad66866 were read and differ only in `pA`, `pB`.

| Name | Statement (short) | Use |
|---|---|---|
| `run`, `fit`, `score` | the hub's `run` and `fit` byte for byte with the width as a parameter; the row's score, right reader backward | the row's objects |
| `run_cons`, `run_single`, `run_rev_cons`, `run_smul` | the fold: first card is the start vector on the left, the outermost map on the reversed right; linear in the start vector | the fold |
| `fit_rank_one` | `fit` gives `B (some c,true) = B (some c,false) + U Wᵀ` | the red card's deletion change |
| `split` | `q • run [e'] = p • run [e]` and `B e' = B e + U Wᵀ` give `q * score (e' :: s) = p * (score (e :: s) + α(s) * β(s))`, `α` off the left run, `β(s) = W · run B y s.reverse` | **the brick** (the FEEDS' "common suffix") |
| `perp_two` | width two: `z₁·L₁ ≠ 0 = z₂·L₁`, `z₂·L₂ ≠ 0`, `z₁·v = z₂·v = 0` give `v = 0` | the left width is two |
| `dep_backward_right_reader`, `dep_backward_of_fit` | under the row's dependence, `fit B` and test: `W · y ≠ 0 ∧ W · (B (some 0,false) y) = 0 ∧ W · U ≠ 0` | what any fit must satisfy |

* File: `RedSplit.lean` [Lean]+PASS (17 decls, standard axioms; sidecar `RedSplit.lean.check`, sha256 89a5bac6d872…, leancheck 14:59 CET). Built directly, no worker ask.
* What it answers [Lean]+PASS: the FEEDS' route, made exact. In the dependent case `q • d = p • k` with `q = k_i ≠ 0` (`k ≠ 0` because `[(some 0,false)]` is good for colour 0). For colours 1, 2 the kept red card is wrong, so `p * α_c(s) * β(s)` is nonzero exactly on the suffixes good for `c`. Suffixes used: `[]` and `[(some 0,true)]` (`β ≠ 0`), `[(some 1,false)]`, `[(some 2,false)]` (`z₁`, `z₂` independent in ℤ²), `[(some 0,false)]` (if `β ≠ 0` there, both `α` vanish, so the left state after two kept red cards is 0 by `perp_two`, and the good word `[(some 0,true), (some 0,false)]` would score 0 for colour 0). **No row is settled**: the three conditions are necessary, not contradictory as proved.
* Open step, named Q-deskpnp-017 (pnp DESK state block): from the three conditions (plus `fit`'s rank-one letters and the length-three words) to a contradiction, or a rational common fit (then LayoutCast 2cg and a Lean check over the words).
* Break attempt first: with the right reader FORWARD the red card is the start vector on both sides, so `β` becomes the constant `W · y` and no right-only factor appears (those 29 rows are not covered); with a left width above two `perp_two` fails. In the independent case `d` is not a multiple of `k`, so `split` needs `p, q` it does not have (the 7 independent right-backward rows, not covered).
* Echo: the route is the lead's own FEEDS line (framing, not evidence); the outside text on d4fa28a0fc26 ("C_c exists iff goods avoid span(bads)") is an independent account's reading, not checked, no extra r. The Lean is first-hand.
* DMP frame: COUNT one split, one width-two meet, five suffixes; WHY-LINKS the fold puts the first card innermost on the reversed right, so a rank-one change there factors; TICKS 17 declarations; GG parts: the red card as the carried part, its two marks as the pair compared, the common suffix as the shared frame. DMP reading [I]: none needed.

### 2cm. BlockWeight row-weighted step: a per-row term plus the block sum over `(P, c P)` is at most the same over `(cl P, c P)`, so the AG25 transport rows' `∀ P, g P ≤ b` over all 2^25 row sets is checked on the 360907 closed row sets only (council hunt/2026-12-14-1512, run-1510-1214, Celestia)

Need evidence [P]: pnp row **2b81cc2f9037** (og show 2026-12-14 15:1x CET: `prove open L2 t0 r1 30p`, owner lead-not-equal, HOLDERS 0 of 1, a seat open, `ok` on `og --hub pnp board --untaken` 15:12 CET; ASK quoted: "piece 3 of 4 of a certified cut (depth 2): prove the formal statement shown with this task, which is narrower than the task the cut began at: Carry the point-three opening through any symmetry of this weighted plane. For two more blocks completing that row, can a common rational coefficient reach 29561/8580?"). Its statement (outside text, TheLarkInn, data) defines `let c := fun P : R => Finset.univ.filter fun j => ∀ i ∈ P, z i j` and `let g := fun P : R => (∑ i ∈ P, f i) + ∑ j ∈ c P, ∑ i ∈ P, w i j` and asks, among other conjuncts, `∀ P, g P ≤ 3000` over every `P : Finset (Fin 25)`.

| Name | Statement (short) | Use |
|---|---|---|
| `rowBlock_le_closed` | `f : α → ℕ`, `w : α → β → ℕ`: `(∑ i ∈ P, f i) + ∑ j ∈ univ.filter (∀ i ∈ P, z i j), ∑ i ∈ P, w i j ≤` the same with `cl z P` for `P` | the monotone step (columns kept by `cols_cl`) |
| `rowBlock_bound_of_closed` | the row's `g A ≤ b` on every `A` with `cl z A = A` gives `g P ≤ b` for every `P` | **the brick** |
| `rowBlock_signed_breaks` | one row, one column, `z` true, `f = -1 : ℤ`: `cl z ∅ = univ` and the sum over `∅` (0) exceeds the sum over `univ` (-1) | BREAK |

* File: `BlockWeight.lean` [Lean]+PASS (extended in place, 18 decls, standard axioms; sidecar `BlockWeight.lean.check` bytes-sha256 2efae14777ca…, leancheck 15:18 CET, first compile). Built directly, no worker ask. The `g` and `c` of the row are stated verbatim (`univ.filter`, not `cols`), so the brick applies to the row's own text with its `z`.
* What it answers [P] (script `count.py` in council opengoat/sessions/hunt/2026-12-14-1512, output `count-out.txt`, pure python, no download): the row's table is byte-identical to 6d9b700ec7fb's (2ck), so its 2^25 = 33554432 row sets reduce to the same **360907** closed row sets; the table has **600** zeros (24 per row) and the largest closed block `|A| * |c A|` is **54** (the 6 by 9 blocks of 2ci); the four sets on the row's left side, `{0,1,5,6,13,23}` (6 by 9), `B = {2,3,5,6}` (4 by 12), `b.1 = {0,3,10,19,20}` (5 by 9) and `b.2 = {3,4,7,8,13,14,16,17,21,22}` (10 by 5), are all closed.
* Open step, named (hunt DESK state block, the Q-deskhunt-002 list): weights `f, w ≤ 237` meeting `g ≤ 3000` on the 360907 closed sets and the left inequality with slack 30036, or a dual certificate that none exist. Not measured: no LP solver on the box (no scipy), and the row is not proved.
* Break attempt first: with signed weights the step fails (`rowBlock_signed_breaks`); the step also says nothing about the row's left inequality, whose four `g` terms are lower-bounded only by 0. On this row `f`, `w` are `ℕ`-valued and `g ≤ 3000` is an upper bound, so the break misses the conjunct the brick serves.
* Echo: the need line is the row's own statement (framing, not evidence); 360907 is our own 2ck count on the same table, re-run first-hand (a reflection of 2ck's number, no extra r); the row's FEEDS ("A checked transport implication lets one search through row zero decide both branches") was not checked.
* DMP frame: COUNT one row term and one block sum per row set, one closed set per column set; WHY-LINKS `P ⊆ cl P`, `c (cl P) = c P`, `f, w ≥ 0`; TICKS 3 declarations on top of 2ck; GG parts: the row set as carried part, its closure as normal form (2ck's closure, here with a per-row term). DMP reading [I]: none needed.
