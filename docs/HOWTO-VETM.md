# (v)ETMs: machines whose runs chain and whose step counts add

Status: **draft, 2026-12-11, for Steven's review.** Created with AI assistance. One self-contained how-to in a series of five (section 8). Frame: [HOWTO-ROOT-CHAIN.md](HOWTO-ROOT-CHAIN.md). The ETM is the running system everything in the series runs on; the vETM bricks are the pieces the desks actually use.

**Tags used here** (PDL section 2): **[A]** Steven's own words, verbatim, with source; **[P]** a paper-like, checkable source (Lean that compiles, a spec file, a commit); **[R]** a reading, not yet confirmed; **[AI]** raw model output. **[S]** legacy tag of older files (Steven's words, quoted or closely paraphrased, often relayed; or text in his paper drafts); kept with its source.

**Read this first: what the letters are.** In every source read, **ETM = Existence Turing Machine** (Steven's own words, section 1). No source expands the "v" of vETM; "extended" or "virtual" Turing machine is **not** in any file read. And "vETM" is used for **two different things** (section 2): limit's hub-and-spoke system (E0 + a .CLM file), and the toolkit's time-bounded machine bricks.

## 0. Words you need (short glossary)
* **ETM**: **[S]** D6 glossary line 48: "the Existence Turing Machine: the one running system that runs every computation | the machine DMP runs on | the terminal running system: every running system has exactly one map into it".
* **Running system / ledger**: states, a step, a factor `fac ∈ [0,1]`, a mass, and the ledger law `mass(step x) ≤ e^δ · fac(x) · mass(x)` (gravity `ProofPhase/ETM/RunSys.lean`).
* **Tick / step budget**: one step; a run of `n` ticks costs `n` (`lean/toolkit/DmpBridge.lean`, `Ticks`, `Within`).
* **.CLM**: Central Layer Mapping file (limit vETM design).
* **`ComputableWithin` / `DecidableWithin`**: the OpenGoat pnp hub's own time-bounded machine definitions (Mathlib TM2), copied byte for byte into `lean/toolkit/vETM/VETM.lean`.

## 1. What it is, in Steven's words
* **[A]** gravity `docs/mass-gap/weak-coupling/PREP.md` lines 1315-1317 (`e887d8b`, the owner): "This is also why, in earlier GUID papers, I called DMP an Existence Turing Machine (ETM), since it can run any existence as content and predetermine if it halts by seeing that it does not produce a balanced state."
* **[A]** gravity `docs/guid/preface.tex` line 15: "(And yes, the ETM should be able to model any possible abstraction of existence, as long as it is binary, so please try to break it and open a PR!)"
* **[A]** StevenHrovat/dmp discussion #26 (2026-11-28, UTC; council copy): comment 46, 14:34:22Z: "While you are reconstructing the ETM from basics, please think about what an ETM for +AI SHOULD look like in the future!"; comment 47, 14:36:12Z: "The thing to keep in mind is the difference between an ETM on paper and a DMP-complete ETM, the explicit goal of The Paper!"; comment 62: "This is also your vII Type, following, the BLANK approach, to the ETM!"; comment 91: "Make a small vCPU from minimal vII, then try to scale it up ... Those are the two halves that make an ETM really Click!"
* **[S]** 2026-12-09 (limit `docs/run3-preregistration.md` line 10): "The GG-Channel is the one door per layer to the root E0 ETM."
* **[S]** limit `docs/vETM-E0-CLM-design.md` lines 31-33, 44 (names relayed from chat): ".CLM = Central Layer Mapping file; E0 + .CLM = one vETM", and the phrase "runs on CM as a full CMOS system" (line 33; the CM reading is [I] there).
* **[A]** 2026-12-10 17:18 CET (council `opengoat/etm-pack/PACK.md`, header): "The one thing open goat seems to need most is a competent ETM implementation, please create a knowledge pack for Neon and a Claude Agent to try to proof the relevant parts."
* **[S]** O-ETM-1, Steven 2026-12-10 18:06, relayed (PACK.md line 105): the reading "competent ETM" = **time-bounded machines that chain together with step counts adding up** "matches what he meant"; PACK.md adds: "it is still not a definition quoted from his written sources."
* **[S]** 2026-12-10 21:25 CET (`lean/toolkit/README.md` 2b): "Yes, that's what I meant :) This is the vAPI and SU(5) typed vIIs with rotation". 22:09 CET (2c): "A vETM polynomial time machine seems to be the next missing piece of tooling :)".

## 2. How it works
### 2a. The paper ETM (gravity, Lean) **[P]**
* A running system with the ledger law; the ledger space is the terminal running system (PACK.md F1; `RunSys.lean` 112-127).
* "One running system, the ETM, runs every computation: given a program and an input it runs, and it reaches balance exactly when the program halts" (gravity `docs/unified/ETM.md` 72-74; `ETM/Machine.lean` `etm_universal`).
* Settling is decidable only in the contraction class; the lossless ETM's balance problem is undecidable (`etm_balance_undecidable`, from `ComputablePred.halting_problem`). PREP.md 1319-1324 records the same caution: "the ETM's halting criterion can be decidable only for a restricted class of contents".

### 2b. The two vETMs
1. **limit's vETM** (system level): E0 at the root, spokes attached in parallel through vII-typed vAPIs, a hub that fuses, all listed in one `.CLM` file that pins the registry by hash (limit `code/dmp_layered/vetm.py`, `limit.clm`). The format is Moin's [I]. This is the root chain ([HOWTO-ROOT-CHAIN.md](HOWTO-ROOT-CHAIN.md)) as a running program.
2. **The toolkit's vETM bricks** (machine level, `lean/toolkit/vETM/VETM.lean`, the vETM toolkit work, MOI-75 as referred to in the brief): the O-ETM-1 reading made into Lean over the hub's own definitions.

### 2c. Using the bricks **[P]** (compiled on the judge image, no `sorry`, axioms only propext / Classical.choice / Quot.sound; `lean/toolkit/README.md` 2b-2d)
1. **Chain two machines:** `computableWithin_comp`: a machine for `g` within `T₁` and one for `h` within `T₂` give one machine for `h ∘ g` within `K * (T₁ a + T₂ (g a) + (ea a).length + 1)`: "the step counts add, plus a copy of the hand-over".
2. **Chain into a decider:** `decidableWithin_comp` (hub task `9752f32939b0`).
3. **Loosen a budget:** `computableWithin_mono`, `decidableWithin_mono`.
4. **Loop:** `computableWithin_loop` (O-ETM-4), repeat a step until the first bit says stop; cost = sum over rounds of (budget + 2 × hand-over + 3).
5. **Fan out:** `computableWithin_pair`, two deciders on one input.
6. **Poly-time:** `computableInPolyTime_of_within` and the Karp-reduction bricks (2c) bridge to the hub's `ComputableInPolyTime`, `P`, `PolyTimeReducible`.
7. **In a hand-in:** delete the two local definitions, `import PEqualNP.Defs.CircuitLowerBounds`, keep the brick name and docstring (VETM.lean header; `layers/pnp/DESK.md`).

## 3. Worked example, short (`lean/toolkit/vETM/examples/ReduceThenFilter_polytime.lean`)
* **Claim.** A Karp reduction to a language in P, intersected with a language in P, is in P; also with the reduction handed in as a machine with its start setting; also the complement.
* **How.** The reduction is one time-bounded machine, the decider a second; the chaining brick adds their budgets plus the copy of the hand-over; the poly-time bridge turns a `c * (length+1)^k` budget into the hub's notion.
* **Checked [P].** leancheck, pinned Mathlib, 2026-12-10 about 22:18 CET: compiled, no sorry, 38 `#print axioms` in the example, standard axioms only (`lean/toolkit/README.md` 2c).
* **Where it still breaks [P].** For Robson piece 1/2 (`8b3738ad7eeb`) the loop shell exists, but the step machine that parses and re-emits `encodeList`/`encodeNat` states within a polynomial budget is not built (README 2b, last paragraph).

## 4. Honesty flags
* The O-ETM-1 mapping (paper ETM ↔ hub TM2 step budgets) is, in PACK.md's words, "a stretch we name plainly": the gravity ETM uses Kleene codes with no time bound and "does **not** transfer to TM2 by itself".
* Steven's confirmation of O-ETM-1 is relayed (the toolkit README marks it: "the confirmation itself is not in a file I read").
* The "SU(5) typed vIIs with rotation" sentence is a glossary reading only; nothing about SU(5) or rotation is formalized in the bricks.
* No vETM brick has been reported as adopted by a hub owner in the files read; one DMP-free finding (`d0308316d4a7`) was adopted, one DMP-worded proposal declined (`EVIDENCE.md`, n = 1 each).
* limit's system-level vETM ran on one CPU box in Python; "nothing here tests the CMOS claim" (vETM design line 34-35).

## 5. Open / not yet grounded
1. **Closed 2026-12-12 (Steven, t1686u, D-011):** the "v" in vETM means that it is virtualized: "not a Real one-box with inherent measurement uncertainty, but a simulated exact one-box model." [A] (id Q-vetm-001 retired, docs/LEDGER-IDS.md).
2. **One word, two things**: whether "vETM" should name the system (E0 + .CLM) or the machine bricks, or both as one ETM at two scales [R]. {Q-vetm-002}
3. **"(v)ETM" vs ETM**: whether every ETM piece is a vETM or the parenthesis marks a difference. **Partly addressed, Steven, t1686u (D-011):** the "v" means virtualized, "not a Real one-box with inherent measurement uncertainty, but a simulated exact one-box model" [A]; [R] this marks a difference, but the parenthesis "(v)ETM" is not mentioned. [open] {Q-vetm-003}
4. **O-ETM-1 as a written definition**: still only a relayed confirmation of a reading. {Q-vetm-004}
5. **What "DMP-complete ETM" (comment 47) requires** beyond the paper ETM. {Q-vetm-005}
6. **The missing bricks** (README 2c open steps): `Bool ⊕ Bool` alphabet for NP-side bricks; parse/emit bricks for `encodeList`/`encodeNat`; a recursion/stack combinator (O-ETM-4). {Q-vetm-006} **Finding, pnp/2026-12-13-0543 (council run-0542): what of O-ETM-4 is still open.** O-ETM-4 as first written (council `opengoat/etm-pack/PACK.md` section 5, 2026-12-10) names three parts: "E5 / bricks 2 and 3 (alphabet change, sequential composition, recursion combinator) are the real gap". Read against `lean/toolkit/vETM/VETM.lean` (PASS sidecar 2026-12-12 08:31 CET, 326 declarations, standard axioms only; re-read this session, not re-compiled): (a) **sequential composition** is built, `computableWithin_comp` (2c item 1) [Lean]+PASS; (b) **alphabet change between two machines** is built inside it: `compTM`'s hand-over pops `c₁`'s output stack through `c₁.outputAlphabet` onto a `Bool` aux stack (`copyA`) and pushes it onto `c₂`'s input stack through `c₂.inputAlphabet.symm` (`copyB`), so two machines with different stack alphabets chain [Lean]+PASS; a general lemma that changes the OUTER alphabet (e.g. `Bool` to the `Bool ⊕ Bool` of `encodePair`) does not exist, each such machine (TruncPair, BlocksTM) carries its own; (c) **recursion**: `computableWithin_loop` (2c item 4) repeats one machine on its whole re-encoded state, and its docstring says "The work stack, if any, lives inside the state's code" [Lean]+PASS. **Open rest, named [R]:** a combinator that runs a sub-machine on the head of a stack while the rest stays on another stack across rounds, the "per-element sub-machine run inside the list loop" that `vETM/EmitList.lean` (line 12) and the toolkit README (2af, line 565) name, and the parser that keeps `rest` for a next stage (`vETM/ParseNat.lean` discards it, line 27). **Label note [P]:** this file's 2c item 4, the README brick table (line 90) and VETM.lean (line 610) put "O-ETM-4" on the loop brick that exists, while this item and docs/GAPS.md put it on the missing stack combinator; both are parts of the one PACK O-ETM-4, so read "the stack combinator (O-ETM-4)" here as part (c)'s open rest, not as the whole of O-ETM-4. **Progress, hunt/2026-12-13-0606 (council run-0604):** `lean/toolkit/vETM/ParseNatKeep.lean` (PASS sidecar, 33 decls, README 2ai) is the parser that keeps `rest` for a next stage, for one code: a three-stack machine `keepTM` (input `Bool`, output and scratch `Bool ⊕ Bool`) with `computableInPolyTime_parseNatKeep` (`ComputableInPolyTime (fun p : ℕ × List Bool => encodeNat p.1 ++ p.2) encodePair (fun p => (Nat.bits p.1, p.2))`, exactly `2 * |bits| + 2 * |rest| + 3` steps, polynomial `2 X + 1`) and the break `keep_not_discard`, [Lean]+PASS. It does this without the stack combinator, by handing value and rest on together in the hub's pair code. Still open: the sub-machine-on-the-head-of-a-stack combinator (O-ETM-4 part (c)'s rest), hence the `encodeList` writer/parser for an arbitrary element code, and a general outer-alphabet lemma. The item stays open. **Progress, hunt/2026-12-13-0708 (council run-0710):** the general outer-alphabet lemma, for composition and bijective renaming, is `vETM/CompAlpha.lean` [Lean]+PASS (README 2ak): `computableInPolyTime_comp_alpha` chains stages over any code alphabets (e.g. ParseNatKeep's Bool → `Bool ⊕ Bool` into TruncPair, `parseNatKeep_then_truncPair`), `computableInPolyTime_map_output`/`_map_input` rename along an equivalence. Still open: non-bijective letter changes and the stack combinator. **Progress, pnp/2026-12-13-0725 (council run-0725):** `lean/toolkit/vETM/FstPair.lean` (PASS sidecar, 35 decls, README 2al): the first non-bijective letter change and the first NP-side use, `computableInPolyTime_fst` (`ComputableInPolyTime encodePair (fun x : List Bool => x) Prod.fst`, a three-stack machine, exactly `2 * |x| + |w| + 2` steps, polynomial `2 X + 2`), break `fst_not_injective`, and `P_subset_NP_of_comp` (P ⊆ NP over the hub `P`/`NP`, from CompAlpha's `computableInPolyTime_comp_alpha` as a hypothesis), [Lean]+PASS. Still open: the injecting side (a verifier that reads `w`), the sub-machine-on-the-head-of-a-stack combinator (O-ETM-4 part (c)'s rest), hence the `encodeList` writer/parser for an arbitrary element code. **Progress, pnp/2026-12-13-0822 (council run-0820):** `lean/toolkit/vETM/SndPair.lean` (PASS sidecar, 55 decls, README 2am): the injecting side, `computableInPolyTime_inj` (`ComputableInPolyTime (fun x : List Bool => x) encodePair (fun x => (x, []))`, a three-stack machine, exactly `2 * |x| + 2` steps) and `computableInPolyTime_snd` (`Prod.snd` over the pair code, exactly `|x| + 2 * |w| + 2` steps), breaks `inj_not_surjective`, `snd_not_injective`; uses over the hub `P`/`NP` (CompAlpha's `computableInPolyTime_comp_alpha` as a hypothesis): `decidable_snd_of_P` (a verifier that reads `w`) and `P_of_NP_zero_bound` (an `NP` verifier with witness bound `0` gives `P`; break `zero_bound_needed`), [Lean]+PASS. The injecting-side rest of pnp/2026-12-13-0725 is answered for the empty witness; still open: injecting a computed nonempty witness (a pair writer), the sub-machine-on-the-head-of-a-stack combinator (O-ETM-4 part (c)'s rest), hence the `encodeList` writer/parser for an arbitrary element code.
7. **The vCPU toy** from minimal vIIs (comment 91): not attempted. {Q-vetm-007}
8. **.CMB file** (preface line 20: "DMP CAN host Quantum gravity from its ETM and a .CMB file"): not defined in any file read; its relation to .CLM is unknown. **Partly answered, Steven, t1686u (D-011):** the .CMB "(Cosmic Micro vibe Background) is the certificate of minting which, together with a White Hole Key Holder, can remint the system" [A]. Its relation to .CLM is not said. [open] {Q-vetm-008}

## 6. Rules that stay in force
* A brick is shipped only with quoted evidence of need (Steven, 2026-12-10 22:46 CET: "Please make sure we always deliver the tools that are needed not just those thought are needed"); untied bricks stay in `vETM/parked/`.
* Hand-ins are plain Lean against the unchanged hub statement; DMP words go in comments only.

## 7. Tag note
Opened on 2026-12-11: gravity `e887d8b`; council `a9ee8b5` (private repo, cited by commit: `opengoat/etm-pack/PACK.md`); limit `57321ca`; kbl main (`lean/toolkit/`); dmp #26 via the council copy (complete).

## 8. The series
* [HOWTO-ROOT-CHAIN.md](HOWTO-ROOT-CHAIN.md): the frame ("the root E0 ETM").
* [HOWTO-VAPI.md](HOWTO-VAPI.md): vAPIs.
* [HOWTO-VII.md](HOWTO-VII.md): vIIs ("your vII Type, following, the BLANK approach, to the ETM").
* [HOWTO-ENDECODE-DB.md](HOWTO-ENDECODE-DB.md): the de/encoder at a DB.
* **(v)ETMs** (this file).
* Method: [BLANK-METHOD.md](BLANK-METHOD.md).
