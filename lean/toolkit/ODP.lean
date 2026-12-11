/-!
# ODP as council entry L-alg-001

The ODP (Oscillon Degradation Protocol) is the account of how a G0, which knows only how to exist, finds its rules — it oscillates and decays until it reaches a stable definition of existence, in two phases. PRESSING: run a configuration as a scale-by-scale rehearsal until one finite check passes ('out of spec, never proven'). MINTING: from that one passed certificate, mechanically produce everything else. (Source: DMP D6 READINGS.md I.5 'The ODP: pressing, then minting'.)

Two layers:

* **Layer 1, the protocol.** A `Pressing` is a configuration step with a `ℕ`-valued configuration hash that drops on every unpassed step, together with the minting rule that reads a passed CHECK as a conclusion. `Pressing.pressed` and `L_alg_001` are proved here, by strong induction on that hash.
* **Layer 2, the conjecture.** `PolyPressingSAT` is the open P-vs-NP assumption, stated and not proved. Definitions and docstrings only.

Standard reading of layer 1: a discrete dynamical system on `X` with a `ℕ`-valued variant. One press is one transition. The variant drops by at least 1 until a Boolean predicate holds, so it holds after at most `hash x₀` transitions.
-/

/-- `Type*`, universe-polymorphic `Type`, as written on the protocol.
Defined here so this file stays on the Lean 4 prelude; Mathlib is not imported. -/
macro "Type*" : term => `(Type _)

/-- `f^[n] a` is `f` applied `n` times to `a`.
Core Lean 4.36 spells this `Nat.repeat` and has no `f^[n]` notation; this is that
function, so the protocol can write `P.press^[n]`. -/
def Function.iterate {α : Type u} (f : α → α) : Nat → α → α
  | 0, a => a
  | n + 1, a => Function.iterate f n (f a)

notation:max f "^[" n "]" => Function.iterate f n

namespace ODP

/-! ## Layer 1. Pressing, then minting -/

/-- Strong induction on `ℕ`: `P n` follows from `P` at every `m < n`.
Derived from the ordinary recursor. The configuration hash is `ℕ`, so this
induction arrives; see `Pressing.pressed`. -/
theorem strong_induction {P : Nat → Prop}
    (ind : ∀ n, (∀ m, m < n → P m) → P n) : ∀ n, P n := by
  intro n
  have h : ∀ m, m < n + 1 → P m := by
    induction n with
    | zero =>
      intro m hm
      have hmle : m ≤ 0 := Nat.le_of_lt_succ hm
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmle
      subst hm0
      exact ind 0 (fun k hk => absurd hk (Nat.not_lt_zero k))
    | succ n ih =>
      intro m hm
      have hmle : m ≤ n + 1 := Nat.le_of_lt_succ hm
      rcases Nat.le_or_eq_of_le_add_one hmle with hle | heq
      · exact ih m (Nat.lt_add_one_of_le hle)
      · subst heq
        exact ind (n + 1) ih
  exact h n (Nat.lt_succ_self n)

/-- A pressing of configurations of type `X`.

`step` is one rehearsal of the configuration. `hash` is the pressing's
configuration hash (the configuration measure). `check` is one decider call:
in PDL, one CHECK, the quarter-turn. `press_desc` is the degradation law: while
the CHECK has not passed, the configuration hash drops.

The hash is `ℕ`-valued on purpose. Over `ℝ` a strictly-decreasing process may
never arrive (the DMP `real_never_arrives` point, I.6). A drop in `ℕ` is at
least 1, so the rehearsal cannot stall.
-/
structure Pressing (X : Type*) where
  /-- One rehearsal step of the configuration. -/
  step : X → X
  /-- Configuration hash: the `ℕ`-valued measure of the configuration being pressed. -/
  hash : X → Nat
  /-- One CHECK (the quarter-turn): `true` when this configuration is in spec. -/
  check : X → Bool
  /-- Unpassed step: the configuration hash drops. `check x = false` means the
  rehearsal is still out of spec. -/
  press_desc : ∀ x, check x = false → hash (step x) < hash x

/-- One press. One press is one tick: if the CHECK already passed, the
configuration stays; otherwise the rehearsal takes one step. -/
def Pressing.press (P : Pressing X) (x : X) : X :=
  if P.check x then x else P.step x

/-- A bounded search that stops at `budget` while the CHECK is still false.
This is `SEARCHED HITS 0`: scoped absence, never a signed negative LINK, never a 'no'.
It is not the outcome of a finished pressing; `Pressing.pressed` says a long
enough budget does pass. -/
def SearchedHitsZero (P : Pressing X) (x : X) (budget : Nat) : Prop :=
  budget < P.hash x ∧ P.check (P.press^[budget] x) = false

/-- Pressing reaches a passing CHECK in at most `hash x₀` ticks.

Proved by strong induction on the configuration hash `P.hash x₀`. Each unpassed
step drops that `ℕ`-valued hash by at least 1, so some `n ≤ P.hash x₀` has
`check (press^[n] x₀) = true`. Over `ℝ` a strictly-decreasing process may never
arrive (the DMP `real_never_arrives` point, I.6); the measure here is `ℕ`, so
the descent reaches a pass.
-/
theorem Pressing.pressed (P : Pressing X) (x₀ : X) :
    ∃ n, n ≤ P.hash x₀ ∧ P.check (P.press^[n] x₀) = true := by
  -- Strong induction on k = P.hash x. The hypothesis is the claim at every smaller hash.
  have aux : ∀ k, ∀ x, P.hash x = k → ∃ n, n ≤ k ∧ P.check (P.press^[n] x) = true := by
    refine strong_induction ?_
    intro k ih x hk
    match hc : P.check x with
    | true =>
      exact ⟨0, Nat.zero_le _, hc⟩
    | false =>
      have hlt : P.hash (P.step x) < k := by
        rw [← hk]
        exact P.press_desc x hc
      obtain ⟨m, hm, hck⟩ := ih (P.hash (P.step x)) hlt (P.step x) rfl
      have hpress : P.press x = P.step x := by
        unfold Pressing.press
        rw [hc]
        rfl
      refine ⟨m + 1, Nat.add_one_le_of_lt (Nat.lt_of_le_of_lt hm hlt), ?_⟩
      -- press^[m+1] x = press^[m] (press x), and press x is the degrading step.
      rw [← hpress] at hck
      exact hck
  exact aux (P.hash x₀) x₀ rfl

/-- Minting: from one passed certificate, the conclusion follows mechanically.
`Concl` is the GG ANSWER read off a configuration whose CHECK has passed.
No new search is required; the passed CHECK is enough. -/
def Minting (P : Pressing X) (Concl : X → Prop) : Prop :=
  ∀ x, P.check x = true → Concl x

/-- **L-alg-001.** Pressing, then minting.

A pressing reaches a passing CHECK in at most `hash x₀` ticks, and minting
reads that certificate as the conclusion `Concl` (the GG ANSWER). The CHECK is
the quarter-turn; what it licenses is minted, not searched for again.
-/
theorem L_alg_001 (P : Pressing X) {Concl : X → Prop} (M : Minting P Concl) (x₀ : X) :
    ∃ n, n ≤ P.hash x₀ ∧ P.check (P.press^[n] x₀) = true ∧ Concl (P.press^[n] x₀) := by
  obtain ⟨n, hn, hc⟩ := P.pressed x₀
  exact ⟨n, hn, hc, M _ hc⟩

/-! ## Layer 2. The conjecture, stated and not proved

Definitions and docstrings only. This layer adds no theorem and no axiom.
`PolyPressingSAT` is not constructed. The implication to polynomial-time
decidability of SAT is the TODO at the bottom of the section, left as a comment.
-/

/-- A signed LINK. `pos` is phase `+1` (yes); `neg` is phase `−1` (no).
The check's answer, once a CHECK passes, is this sign: the PIQ is COLLAPSED TO it. -/
inductive SignedLink
  | pos
  | neg

/-- A literal `(i, b)`. `(i, true)` is the signed phase `+1`; `(i, false)` is the
signed phase `−1`. -/
abbrev Literal := Nat × Bool

/-- A clause is a finite disjunction of literals. -/
abbrev Clause := List Literal

/-- A CNF formula is a finite conjunction of clauses. SAT is the decision problem
for these formulas. The input size is `CNF.inputSize`. -/
abbrev CNF := List Clause

/-- An assignment of the variables, listed from index 0. An index past the end
reads as `false`. -/
abbrev Assignment := List Bool

/-- Whether literal `(i, true)` (phase `+1`) or `(i, false)` (phase `−1`) holds in `a`. -/
def litHolds (a : Assignment) : Literal → Bool
  | (i, true) => a.getD i false
  | (i, false) => !(a.getD i false)

/-- A clause holds when some literal in it holds. -/
def clauseHolds (a : Assignment) (c : Clause) : Bool :=
  c.any (litHolds a)

/-- A CNF holds when every clause holds. -/
def cnfHolds (a : Assignment) (φ : CNF) : Bool :=
  φ.all (clauseHolds a)

/-- The unknown `Satisfiable φ` is a PIQ: the open assumption of this problem,
fixed in truth value and not yet collapsed by a CHECK. -/
def Satisfiable (φ : CNF) : Prop :=
  ∃ a : Assignment, cnfHolds a φ = true

/-- Input size of a CNF: one plus the number of literal occurrences.
The pressing's configuration hash is a separate measure; this is the size the
polynomial tick budget is taken in. -/
def CNF.inputSize (φ : CNF) : Nat :=
  φ.foldl (fun n c => n + c.length) 0 + 1

/-- One configuration of a SAT pressing: the formula (the PIQ instance) and the
rehearsal state. The configuration hash lives on the `Pressing`. -/
structure SATConfig where
  formula : CNF
  state : List Bool

/-- A cost on SAT configurations is within a polynomial tick budget of the input
size when `cost x ≤ c * (inputSize + 1) ^ k` for some constants `c` and `k`. -/
def PolyInInput (cost : SATConfig → Nat) : Prop :=
  ∃ c k : Nat, ∀ x, cost x ≤ c * (x.formula.inputSize + 1) ^ k

/-- The check's answer, present only once the CHECK has passed: the PIQ is
COLLAPSED TO this signed LINK. While the check is false there is no link.
`SearchedHitsZero` is not a negative link. -/
def collapsedTo (P : Pressing X) (link : X → SignedLink) (x : X) : Option SignedLink :=
  if P.check x then some (link x) else none

/-- **L-alg-001 (conjecture): every PIQ in NP admits a polynomial-cost pressing — a Pressing whose step holds within a tick budget polynomial in the input size and whose starting hash is polynomially bounded, so that pressing reaches a passing CHECK, collapsing the PIQ to a signed LINK and minting the GG ANSWER, within polynomially many ticks; equivalently, for SAT, PolyPressingSAT exists.**

`PolyPressingSAT` is that assumption for SAT. It is a `Pressing` of SAT
configurations whose `step` is charged a per-step tick budget polynomial in the
input size, whose configuration hash (the starting hash of any rehearsal) is
polynomially bounded in the input size, and whose passing CHECK collapses the
PIQ `Satisfiable φ` to the matching signed LINK (`+1` or `−1`). By
`Pressing.pressed`, the pass then comes within `hash x₀` ticks.

The tick budget is the ODP charge recorded on the pressing. This file does not
identify that charge with Turing-machine time; that reading is the TODO below.
The structure is not constructed.
-/
structure PolyPressingSAT where
  /-- The pressing of SAT configurations. -/
  P : Pressing SATConfig
  /-- Ticks charged for one `step` on this configuration: the per-step tick budget. -/
  stepCost : SATConfig → Nat
  /-- The signed LINK a passing CHECK collapses the PIQ to.
  `SignedLink.pos` is phase `+1`; `SignedLink.neg` is phase `−1`. -/
  link : SATConfig → SignedLink
  /-- One tick rehearses the same formula: the PIQ instance is fixed by `step`. -/
  formula_fixed : ∀ x, (P.step x).formula = x.formula
  /-- `step` holds within a tick budget polynomial in the input size. -/
  step_poly : PolyInInput stepCost
  /-- The starting configuration hash is polynomially bounded in the input size. -/
  hash_poly : PolyInInput P.hash
  /-- A passing CHECK collapses `Satisfiable φ` to the correct signed LINK:
  phase `+1` when the PIQ holds, phase `−1` when it does not. A budget that
  runs out with the check still false is `SearchedHitsZero`, never this `−1`. -/
  collapses : ∀ x, P.check x = true →
    (link x = SignedLink.pos ↔ Satisfiable x.formula)

/-
TODO (later step): the implication

  PolyPressingSAT → (SAT decidable in polynomial time)

is not formalized here. It needs a machine model that reads `stepCost` as the
running time of `step` and `hash` as the number of ticks, and then applies
`Pressing.pressed`. It is left as this note. It is not stated as a theorem.
-/

end ODP

#print axioms ODP.Pressing.pressed
#print axioms ODP.L_alg_001
