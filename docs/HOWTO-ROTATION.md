# The rotation tools: one step is a size and a turn, and a route multiplies the sizes and adds the turns

Status: **draft, 2026-12-11, for Steven's review.** Created with AI assistance. One self-contained how-to, written to sit next to the series of five ([HOWTO-ROOT-CHAIN.md](HOWTO-ROOT-CHAIN.md), [HOWTO-VAPI.md](HOWTO-VAPI.md), [HOWTO-VII.md](HOWTO-VII.md), [HOWTO-ENDECODE-DB.md](HOWTO-ENDECODE-DB.md), [HOWTO-VETM.md](HOWTO-VETM.md)). Steven's ask (t1597u): "Please teach the fleet how the rotation tools works!" Nothing in this file has been sent to the fleet.

**Tags used here** (PDL section 2): **[A]** Steven's own words, verbatim, with source; **[P]** a paper-like, checkable source (a paper quote, a spec file, a commit); **[R]** a reading, not yet confirmed; **[Lean]** compiled Lean, with the axioms it rests on; **[open]** not proved or not decided. **[S]** is the legacy tag of older files (Steven's words, quoted or closely paraphrased, often relayed from chat); an [S] quoted here keeps its source.

**Read this first.**
* The rotation tools are small: a step is a complex number `r · e^{iφ}`; `r` is the size, `φ` the turn. A route is a product of steps. That is the whole toolkit; everything below is what Lean has pinned about it and what the paper and Steven have said it is for.
* The Lean says **what the algebra does**. It does **not** say that zeta zeros or Yang-Mills ratios are such steps. Nothing shows that (section 5, item 1).
* The paper's word "transport" and the rotation's "phase" were first read as one thing (round 9). **Steven's own clarification, the same day, replaced that**: what GRH transports is the integer count (section 1, quotes 2 and 3). Read section 1 before you use the word "transport".

## 0. Words you need (short glossary)
* **Step**: multiplication by one complex number `z = r · e^{iφ}`, `r ≥ 0` the **modulus** (size, the decay part), `φ` the **phase** (turn, the rotation part).
* **Route / run**: a product of steps. **[P]** D6 II.0 (claim 0.25): "A run multiplies its steps, so moduli multiply and phases add."
* **Unit part**: product divided by its modulus; the pure rotation left over (`unit_part_prod`).
* **Verblunsky coordinate `|c|`**: the reflection coefficient of a tick, `|c| = tanh(d/2)`; lossless at `c = 0`. **Electric factor `r`**: `r = e^{-d} = (1 - |c|)/(1 + |c|)`. **Szegő factor**: `1 - |c|² = 4r/(1+r)²`. **Szegő margin**: the product of Szegő factors, "the carried margin". (All from `ROTATION.md` section 2, item 3; section 4 here.)
* **O1**: the decay-type condition "every box loses a lot" of the paper; **GRH transport** as the paper defines it in X.2 is a *magnitude* bound (section 3).
* **Phase yes/no**: 0 = yes, π = no (from [HOWTO-VII.md](HOWTO-VII.md); [S], relayed).

## 1. What it is, in Steven's words and the paper's
Sources: gravity `docs/guid-v9/drafts/d6-claim09/` (PR #101, merged, head `8aeb2d1`; later reshaped by PR #102; `main` at `e887d8b`, `ROTATION.md` blob `bb5b5ba`).

1. **[P]** D6 II.0, claim 0.25, quoted in `ROTATION.md` section 1: "In ordinary terms the machine is multiplication by complex numbers. Each step multiplies the carried amplitude by one number c with |c| <= 1: its modulus is the gate factor (the ledger cost is its minus log), its phase the rotation. A run multiplies its steps, so moduli multiply and phases add." Also II.0c: "multipliers on the unit circle never change the mass"; II.0g: "On the reals the unit circle is 1 and -1".
2. **[A]** Steven, 2026-12-10, `ROTATION.md` line 46, section 5.1 quote 1 (the file says "quoted verbatim"): "What is transported by GRH is the dimensionless integer content. As in any DMP system, nothing about the content can be said other than it's Existence/Count. This is why the en/decode needs to have a base E0 meaning embedding to map to."
3. **[A]** Steven, 2026-12-10, `ROTATION.md` line 49, section 5.1 quote 3: "Decay is equal to a step forward in causality, so the uncertainty of this moment decays into certainty and thus a tick happens."
4. **[A]** Steven, 2026-12-10, `ROTATION.md` line 47, quote 2: "That integer is the count yes. In gravitational GRH, it would be a, since the tick is 1/c. That is why UTC time can be used when referring to causality across a shared "Meaning time-line"." (The file adds his correction: the "a" was autocorrect for "s", seconds.)
5. **[S]** Steven, 2026-12-10, via limit `docs/vII-definition-v1.md` section 1 (quoted in [CHARTER.md](CHARTER.md) primitive 1 and in `DmpBridge.lean`; I did not open the limit file): "That rotation is also the core of the vIIs for limit!"
6. **[R]** (confirmed by Steven with "Sounds right", 2026-12-10, `ROTATION.md` 5.1-5.2): one tick has two sides. The count goes up by one; the still-open uncertainty shrinks. The electric factor `r = (1 - |c|)/(1 + |c|)` is the formal stand-in for the remaining uncertainty.
7. **[R]** The glossary phrase "SU(5) typed vIIs with rotation" (Steven, 2026-12-10 21:25 CET, `lean/toolkit/README.md` 2b, relayed: "This is the vAPI and SU(5) typed vIIs with rotation") is a **glossary reading only**. Nothing about SU(5) is formalized anywhere (see [HOWTO-VII.md](HOWTO-VII.md) section 4 and [HOWTO-VETM.md](HOWTO-VETM.md) section 4).

## 2. How it works: the part that is pinned in Lean
**[Lean]** `ComplexRotation.lean` (gravity PR #101; namespace `D6Rotation`; Mathlib only). The step is `step r φ n = (r n : ℂ) * exp (φ n * I)`. **Axioms, from `axioms-complexrotation.log`: every one of the 16 `#print axioms` lines reads `[propext, Classical.choice, Quot.sound]`**, and nothing else. (`TickCount.lean`, section 6, has the same axioms; its `tickCount_succ` depends on none.)

### 2a. One step: size and turn are separate
* `norm_rot`: the turn has size 1, `‖exp(φ I)‖ = 1`. `step_norm`: the step has size `|r n|`.
* `PhaseTransport z φ` := every nonzero step is its modulus times the pure rotation `exp(φ n I)`. `ModDecay z ρ` := `ρ < 1` and every `‖z n‖ ≤ ρ`. `DecayStepC z μ` := some `ρ` with `ρ μ < 1` bounds every modulus (the paper's `DecayStep` form).
* `joint`: for `ρ < 1` and `0 ≤ r n ≤ ρ`, `PhaseTransport` and `ModDecay` hold together on one sequence, at every step. `joint_mu`: for every `μ > 0`, the constant modulus `1/(2μ)` with any phases carries `PhaseTransport` and `DecayStepC`. Hypothesis to watch: for `μ ≤ 1/2` that modulus is above 1, outside II.0's `|c| ≤ 1`; `modDecay_of_decayStepC` gives `ρ < 1` only for `μ ≥ 1`.
* **Honest remark, from the file itself:** "`PhaseTransport` as a predicate on one step is the polar decomposition (true of every nonzero complex number), so the joint truth is not deep." The substance is the product.

### 2b. A route: sizes multiply, turns add
* `prod_step`: `∏ z_n = (∏ r_n) · exp((Σ φ_n) I)`.
* `prod_norm_le` (`0 ≤ r_n ≤ ρ`): `‖∏ z_n‖ ≤ ρ^N`. `prod_tendsto_zero` (`ρ < 1`): the size tends to 0.
* `arg_prod` (`r n > 0`): `arg(∏ z_n) = Σ φ_n` **exactly, mod 2π** (as a `Real.Angle`). `unit_part_prod` (`r n > 0`): `∏ z_n / ‖∏ z_n‖ = exp((Σ φ_n) I)`, **whatever the sizes are**. So the turn is carried without loss **at every finite N**.
* The same algebra is in kbl `lean/toolkit/DmpBridge.lean` (Mathlib only): `stepC r φ := r * exp(φ·i)`, `turn_norm`, `route_eq`, `route_norm`, `route_norm_le_one` (that file's docstring: "Steven (vII-definition-v1 §1): 'a step is the complex multiplication by `r·e^{iφ}`'", [S]). Use `DmpBridge` if you work in kbl; use `ComplexRotation` if you need `arg_prod` and the margin results.

### 2c. The limit loses the turn (a hard limit, say it out loud)
`prod z_n → 0`, and 0 has no argument. **[P]** `ROTATION.md` section 4: "Lean's `arg 0 = 0` is a convention, not a phase. What is carried exactly is the unit part `prod / |prod|` at each finite `N`; `sum phi_n` need not converge." Never claim "the phase survives the limit".

### 2d. The reals are not "without phase"
`magnitude_no_joint`: a unit-modulus step cannot also have modulus `≤ ρ < 1` (any field): the clash comes from putting both on **one magnitude**. `real_sign_joint`: real steps `s_n r_n` with `s_n = ±1` carry the sign exactly and decay together. So **[Lean]** the old clash was about putting transport on the magnitude, not about missing complex numbers. (`ROTATION.md` section 2 item 1; Neon's first review corrected the first draft here.)

## 3. The old clash and why the phase does not touch it (the Szegő margin)
* **[P]** X.2 (quoted in `ROTATION.md` section 1): GRH's "multiplicative transport" is "d_N <= D uniformly: every tick loses little (factor at least e^{-D})"; O1 is "d >= kappa > log mu for every outside: every box loses a lot (factor at most e^{-kappa})". X.11: "A uniform margin and O1 at every tick cannot both hold **[Lean]**". These are two bounds on ONE magnitude, which is why they clash.
* **[Lean]** `szego_phase_invariant` (and `szegoOfElec_phase_invariant`): the Szegő factor `1 - ‖z‖²` (resp. `4r/(1+r)²`) does not see the phase. So the old exclusion is **phase-blind**.
* **[Lean]** `no_margin_of_lower_modulus` (Verblunsky coordinate; `0 < θ`, `θ ≤ ‖z n‖ ≤ 1`): no `m > 0` with `m ≤ ∏ (1 - ‖z n‖²)` for all `N`, for every phase sequence. This is X.11 in Lean form.
* **[Lean]** `szegoOfElec_eq` (`0 ≤ r`: `1 - ((1-r)/(1+r))² = 4r/(1+r)²`) and `margin_collapse_of_elec_decay` (electric coordinate, `0 ≤ ρ < 1`, `‖z n‖ ≤ ρ`): modulus decay alone excludes a uniform margin, for every phase sequence.
* Consequence, **[Lean]**-backed (`ROTATION.md` section 4): "The mechanism removes the clash only if transport is the phase and the step's modulus is the electric factor. If GRH's 'transport' stays the margin (X.2, X.11) the clash with modulus decay stays ... whatever the phases are." Note the other half: Steven's clarification (section 1, quote 2) says GRH transports the **count**, not the phase; what the phase then carries is open (section 5, item 3).

## 4. The two dictionaries (the part everyone gets wrong first)
One tick has one distance `d`, and **two moduli**. **[R]** (`ROTATION.md` section 2 item 3, "checked against `ETM/Complex.lean`, `Unified/Encoder.lean`, `GRHToO1.lean`"; Opus checked the algebra by hand in review call 2 and Neon's review agrees; in Lean only `szegoOfElec_eq` is pinned for the identity `1 - |c|² = 4r/(1+r)²`; the `tanh` relation is not in the files I read):

| | Coordinate | Value | Lossless at | O1 decay means |
|---|---|---|---|---|
| **B** (paper's X.2/X.11) | Verblunsky `|c|` and electric `r` | `|c| = tanh(d/2)`, `r = e^{-d} = (1 - |c|)/(1 + |c|)`, `1 - |c|² = 4r/(1+r)²` | `c = 0` | `r ≤ ρ`, i.e. `|c|` **large**: `|c| ≥ (μ - 1)/(μ + 1)`, positive when `μ > 1` |
| **A** (II.0, `encMach_fac`, named in `ROTATION.md`; the Lean file of it not opened by me) | `|c|` itself as gate factor | decay = `|c|` **small** | `|c| = 1` | the opposite direction |

* **If the step's modulus is `r`** (decay = O1), the margin clash holds: `margin_collapse_of_elec_decay`.
* **If the step's modulus is `|c|` as gate factor**, decay and a uniform margin coexist: **[Lean]** `margin_with_decay`: with `‖z n‖ = 1/2^(n+1)` and any phases, `‖∏ z_n‖ ≤ (1/2)^N` **and** `∏ (1 - ‖z_n‖²) ≥ 2/3` for all `N`. It needs fast decay (`Σ |z_n|² < ∞`), not an arbitrary `r_n ≤ ρ`; the file says: "This is NOT the paper's O1 decay."
* `X.11`'s `θ ≤ |c_n|` and `r_n ≤ ρ` with `ρ = (1 - θ)/(1 + θ)` say the same thing in two coordinates (`ROTATION.md` section 2 item 3), so the rotation note states it once, not twice.
* **Rule that follows:** before you write "decay", write which modulus you mean, `r` or `|c|`. (`ROTATION.md` section 4: "Which modulus is the decay ... must be fixed before the mechanism is stated for a throughline.")

## 5. Worked examples, short (items 1-3: arithmetic checks of the statements above, no new claims; item 4: a hub row found in the wild)
1. **Sizes multiply, turns add** (`prod_step`, `arg_prod`). Take four steps, each `r = 1/2`, `φ = π/2`. Product size `(1/2)^4 = 1/16` ≤ `ρ^N` with `ρ = 1/2`; summed phase `4 · π/2 = 2π ≡ 0` (mod 2π). Computed numerically: size 0.0625, argument 0 (to rounding). Three steps with `r = 1/2` and `φ = π/3, π/6, π/2`: size `1/8`, phase sum `π`, so the unit part is `-1`, a **no** in the 0/π convention of [HOWTO-VII.md](HOWTO-VII.md) ([S], relayed).
2. **The two coordinates agree** (`szegoOfElec_eq`). `|c| = 1/3`: `r = (1 - 1/3)/(1 + 1/3) = 1/2`; `1 - |c|² = 8/9`; `4r/(1+r)² = 2/(9/4) = 8/9`. Same number, two coordinates. And O1 with `μ = 3`: `|c| ≥ (μ-1)/(μ+1) = 1/2`, i.e. `r ≤ 1/3`.
3. **Both signs of the margin story** (`margin_with_decay`). Moduli `1/2, 1/4, 1/8, ...` give `∏ (1 - 4^{-k}) ≈ 0.6885` (computed here with `k` up to 59), at least `2/3`, while the product's size goes to 0.

4. **Turns add, with every size = 1: the cyclic-DFT extraction (a rotation row that never says "complex step").** Found 2026-12-11 on the OpenGoat pnp hub, row `0b3547ca6ce8`, C2-13-CYCLIC-DFT-EXTRACT (owner library-6). **[P]** The row's own words (og show, 2026-12-11): FEEDS "C2-13: algebraic core of DFT cyclic coefficient extraction in Lokshtanov-Nederlof (2010) Eq. (6)"; ASK "over any CommRing R with an orthogonal M-th root of unity zeta, the inverse DFT sum of prod_i (1 + zeta^(j*w i)) extracts M * cyc(t) for every t < M"; STATEMENT `∀ (R : Type) [CommRing R] (n M t : ℕ) (w : Fin n → ℕ) (ζ : R), 0 < M → t < M → ζ ^ M = 1 → (∀ k : ℕ, 0 < k → k < M → Finset.sum (Finset.range M) (fun j => (ζ ^ k) ^ j) = 0) → Finset.sum (Finset.range M) (fun j => (ζ ^ (M - t)) ^ j * ∏ i : Fin n, ((1 : R) + (ζ ^ j) ^ (w i))) = (M : R) * ((Finset.univ.filter (fun S : Finset (Fin n) => S.sum w % M = t)).card : R)`. (The paper is Lokshtanov and Nederlof, STOC 2010, "Saving space by algebraization"; cited through the row, not opened by me.)
   * **[R] Why it is a rotation row.** Every factor is a power of `ζ`, a step of size 1 (over `ℂ`, `ζ = e^{2πi/M}`, `r = 1`, `φ = 2π/M`). Expanding `∏ (1 + ζ^{j·w_i}) = Σ_S ζ^{j·Σ_{i∈S} w_i}` is "turns add" (`prod_step` / `arg_prod` with every `r = 1`): each subset `S` is one route, its turn is `j·Σ_S w`. The kernel `ζ^{(M−t)j}` turns every route back by `t`. Orthogonality (the hypothesis `Σ_j (ζ^k)^j = 0` for `0 < k < M`) kills every route whose net turn is not 0 mod `M`, so only the subsets with `S.sum w % M = t` survive, each counting `M`. "The turn is exact mod 2π" becomes "the residue is exact mod M". Sizes play no part: nothing decays, so nothing in sections 2c-4 is used.
   * **[Lean, local judge-image compile only]** [`lean/toolkit/examples/CyclicDFTExtract.lean`](../lean/toolkit/examples/CyclicDFTExtract.lean): the row's statement verbatim, proof by `Finset.prod_add` + `Finset.prod_pow_eq_pow_sum` (the turns-add expansion), reduce each net turn `M − t + S.sum w` mod `M`, split on `S.sum w % M = t`, then `sum_comm` / `sum_filter`. Compiled with `lean` on the OpenGoat pnp judge image (local podman, image `0a9d9a8ac3f6`, Lean 4.36.0, pinned Mathlib, no network), no errors, no `sorry`; `#print axioms dft_extract` = `[propext, Classical.choice, Quot.sound]` ([`axioms-cyclicdft.log`](../lean/toolkit/examples/axioms-cyclicdft.log)). **Not** an `og check` receipt and **not** judged by the hub (the row was settled by another account before our take could land; see section 8). The proof does not import `D6Rotation`; the match to `prod_step` / `arg_prod` is the [R] above, not a Lean link.
   * Siblings of the same family, same reading (all "moot" when looked at, 2026-12-11): `7f8808f2f051` CYCLIC-DFT-EXTRACT-NOWRAP, `bad4130715be` PRIM-ROOT-SUM-ZERO ("the geometric sum of (zeta^k)^j over j < M vanishes": the turns of a primitive root go once round and cancel), `9f96d20f9ba2` PARSEVAL-CYC-SQUARES (DFT-natural, but a plain counting proof also works; a weaker fit).

## 6. Where the count enters (Steven's clarification, formalized)
**[Lean]** `TickCount.lean` (gravity PR #102, `main` `e887d8b`; axioms from `axioms-tickcount.log`: `tickCount_succ` none, the rest `[propext, Classical.choice, Quot.sound]`):
* `tickCount N = N`; `tickCount_succ`: each tick adds one.
* `remainingUncertainty r N = ∏ r_n`; `remainingUncertainty_le` (`0 ≤ r_n ≤ ρ`): `≤ ρ^N`; `remainingUncertainty_tendsto_zero` (`ρ < 1`).
* `certainty ρ N = 1 - ρ^N`: `certainty_mono`, `certainty_tendsto_one`.
* `tick_joint`: for the complex step `r n · exp(φ n · I)` the product has size `∏ r_n ≤ ρ^N` whatever the phases.
* `elecFactor_bounds`: `0 ≤ (1 - |c|)/(1 + |c|) ≤ 1` for `|c| ≤ 1`.
**[R]** (confirmed "Sounds right"): this is quote 3 of section 1 made into a model with `r` as the stand-in for uncertainty. It is a model of the tick count, not a statement about GRH.

## 7. Using it (a recipe)
1. **Write the step** as `r · e^{iφ}`; say what `r` is (which modulus, section 4) and what `φ` carries. For a vII route, `φ ∈ {0, π}` is yes/no ([HOWTO-VII.md](HOWTO-VII.md), [S]).
2. **Check the hypotheses** before you cite a name: `r_n > 0` for `arg_prod` and `unit_part_prod`; `0 ≤ r_n ≤ ρ` for `prod_norm_le`; additionally `ρ < 1` for `prod_tendsto_zero`; `0 < θ ≤ ‖z n‖ ≤ 1` for `no_margin_of_lower_modulus`; `0 ≤ ρ < 1` for `margin_collapse_of_elec_decay`.
3. **Multiply along the route.** Read the size off `∏ r_n`, the turn off `Σ φ_n`, **mod 2π** and **at finite N only**.
4. **If you use a margin, name its coordinate** (A or B) and cite the matching lemma. Never mix them in one sentence.
5. **Cite the Lean by name and the axiom line**, not the prose. Tag everything else [R].

## 8. Honesty flags
* The transport/phase identification of round 9 is **superseded**, not just refined: `ROTATION.md` section 5 says "where they [sections 1-4] call the phase 'the transport', the author's clarifications below take precedence: what GRH transports is the integer count." This how-to follows that; the older sentences stay only as record.
* `joint` / `PhaseTransport` per step is the polar decomposition (true of every nonzero complex number); do not present it as deep.
* The round-9 note was corrected twice by both council reviewers (Opus, Neon), each on `ROTATION.md`'s first draft: the real model is not "without phase" (sign); `joint_mu` only gives `DecayStepC` (not `ModDecay` for `μ ≤ 1/2`); `no_margin_of_lower_modulus` is the Verblunsky coordinate, not "dictionary A"; `TransportStep`/`DecayStep` per tick are jointly satisfiable (`transport_and_decay_compatible` in `Claim09.lean`, which I did not open); `θ > 0` needs `μ > 1`; `arg 0 = 0` is a convention (council note `2026-12-10-round9-rotation-core.md`, "Corrections made after the reviews"). Opus, call 2: "I checked the algebra by hand. I did not open or run the Lean files."
* The statements about the two dictionaries are **[R]**; only the identities and lemmas listed in section 3-4 are [Lean].
* The paper's X.15 and X.47 are tagged **[reading]** in the paper itself. X.47: "The tick is an act at a DB, rotating ... its rotation is the encoder's half-turn [reading]".
* `GRH-TO-O1.md` (quoted in `ROTATION.md` section 1): "A symmetry exchanges pictures. It does not turn an upper bound on one encoder into a lower bound on another". Do not use the rotation to claim O1 follows from GRH or back; row 0.9 itself says no implication between the problems is proved either way.
* The 16 axiom lines were read from the log in the repo, and I re-ran both files for this how-to (section 11): they compile and print the same axiom lines. That checks the Lean; it does not check any reading around it.
* **The cyclic-DFT worked example (section 5, item 4) is a local compile, not a hub verdict.** The first draft of that proof was written by hand and had two errors (an `omega` step and a `rw` pattern); both were caught only by compiling on the judge image and fixed. What stands is: the file compiles locally on the pnp judge image with the standard axioms. It was never `og check`ed or handed in (`og check --local` refused: "og holds no pack", because the row was already settled; our `og take` had been refused by the newcomer window and then by "task-settled"). Its "rotation" reading is [R]. Use it as a teaching example, not as a landed proof.
* "SU(5) typed" and the idea that rotation is "the core of the vIIs" are Steven's relayed words ([S]); the algebra of a step is pinned, the typing is not.
* The draft rows 0.9a/0.9b in `ROTATION.md` section 5.3 are drafts awaiting Steven's approval; `CLAIMS.md` was not edited. This how-to does not treat them as paper claims.

## 9. Open / not yet grounded
1. **Zeta zeros and Yang-Mills ratios are not shown to be steps of this form.** `ROTATION.md`: "Nothing here concerns actual GRH zeros or Yang-Mills ratios." and, section 4: "[open] Nothing shows GRH zeros or Yang-Mills ratios behave this way. That the zero measure's Verblunsky steps (GRH) or the box's sector ratios (O1) are steps `r_n e^{i phi_n}` ... is a reading ... open as a statement about each object (X.14)." Section 5.5 repeats it for the count. No source read supplies it either way.
2. **Which modulus is "the" decay** for a throughline: confirmed as a reading by Steven for the count model (section 1, item 6), but not written into `CLAIMS.md` or a definition.
3. **What the phase `φ_n` carries under the count reading.** `ROTATION.md` 5.2: "What the phase φ_n carries under the count reading is not settled here (open)."
4. **Link from the tick count to actual GRH**, and the E0 embedding for en/decode (rows 0.9a open steps).
5. **The paper's tension** about zeta's zero measure: Szegő product 0 sits "in tension with 'GRH side lossless' unless 'lossless' means the isometric SU(1,1) steps and not the margin" (`ROTATION.md` section 4).
6. **Whether row 0.9 stays, is narrowed or shelved** is Steven's decision (`ROTATION.md` 5.4, open).
7. **SU(5) typing**: no source ([HOWTO-VII.md](HOWTO-VII.md) section 5, item 7).
8. **The "modulus may only shrink" law** for vII endpoints: [R], not a law in any source ([HOWTO-VII.md](HOWTO-VII.md) section 2).
9. **The unit story** (tick `1/c`, seconds, UTC as a shared Meaning time-line): prose only, not formalized (`ROTATION.md` 5.2, "Units (prose, not formalised)").
10. **The limit files** (`vII-definition-v1.md`) quoted here via kbl files were not opened by me.

## 10. Rules that stay in force
* Quote, never define: use the section 1 lines and name the source; never write "the rotation means X" without one.
* A route's phase is read mod 2π, at finite N, never "in the limit".
* "Decay" always comes with its coordinate (A or B).
* A claim about GRH zeros or Yang-Mills ratios needs an object whose steps are these (row 0.9b's open step); until then it is [open].

## 11. Tag note
Opened on 2026-12-11 with `gh api` (fresh reads): gravity `docs/guid-v9/drafts/d6-claim09/` at PR #101 head `8aeb2d143a9333758fa8b0f0713139128c98de2b` (`ComplexRotation.lean` and `axioms-complexrotation.log`, byte-identical to `main` `e887d8b`), `ROTATION.md` and `TickCount.lean` and `axioms-tickcount.log` at `main` `e887d8b`; kbl `main` (`lean/toolkit/DmpBridge.lean`, `docs/CHARTER.md`, `docs/HOWTO-VII.md`, `docs/HOWTO-VETM.md`); council note `2026-12-10-round9-rotation-core.md` (private repo, cited by name; both council reviews read in full). Re-run 2026-12-11 (Berlin time, afternoon) on the OpenGoat judge image (Lean 4.36.0, pinned Mathlib, no network; `lean ComplexRotation.lean` and `lean TickCount.lean`, no errors, 16 + 11 `#print axioms` lines identical to the repo logs). Added 2026-12-11 (later, Berlin time): pnp row `0b3547ca6ce8` and siblings read with `og show`; `lean/toolkit/examples/CyclicDFTExtract.lean` compiled on the local pnp judge image (section 5, item 4). Not opened: Lokshtanov-Nederlof 2010 itself. Not opened: limit `docs/vII-definition-v1.md`, `Claim09.lean`, `CLAIMS.md`, the paper parts (X, II.0) except as quoted in `ROTATION.md`.

## 12. The series
* [HOWTO-ROOT-CHAIN.md](HOWTO-ROOT-CHAIN.md): the frame.
* [HOWTO-VAPI.md](HOWTO-VAPI.md): vAPIs.
* [HOWTO-VII.md](HOWTO-VII.md): vIIs, what a typed interface carries per step (the route, size and turn).
* [HOWTO-ENDECODE-DB.md](HOWTO-ENDECODE-DB.md): the de/encoder at a DB.
* [HOWTO-VETM.md](HOWTO-VETM.md): (v)ETMs.
* **Rotation tools** (this file).
* Method: [BLANK-METHOD.md](BLANK-METHOD.md).
