import Mathlib

/-!
# DmpBridge: Steven's DMP words, each pinned down by one Lean statement (Mathlib only)

For a reader with no DMP background. Each section gives
  (1) one plain English sentence (the docstring of the theorem),
  (2) the standard-math reading (named in the section header),
  (3) the Lean statement that pins the notion down.
Nothing here is a new axiom; `#print axioms` at the end of the file lists only Lean's standard three.
Sources are named in `lean/toolkit/README.md`. A notion with no written definition in Steven's sources
(vBox, vAPI, the formal E0) is NOT defined here.
-/

open Complex

namespace Dmp

/-! ## 1. count / existence.  Standard reading: cardinality of a finite type. -/

/-- A finite collection exists (has at least one member) exactly when its count is at least 1. -/
theorem exists_iff_count_pos {α : Type*} [Fintype α] :
    Nonempty α ↔ 0 < Fintype.card α :=
  Fintype.card_pos_iff.symm

/-- Two finite collections with the same count can be relabelled into each other, so the count
is the only thing that survives a relabelling. -/
theorem same_count_relabel {α β : Type*} [Fintype α] [Fintype β]
    (h : Fintype.card α = Fintype.card β) : Nonempty (α ≃ β) :=
  Fintype.card_eq.mp h

/-! ## 2. tick = one step forward; ETM = a machine whose runs chain with step counts adding.
Standard reading: `n`-step reachability in a transition system (a step-indexed version of
`Relation.ReflTransGen`), and a step budget. -/

/-- `Ticks R n a b`: the transition relation `R` takes `a` to `b` in exactly `n` single steps. -/
inductive Ticks {σ : Type*} (R : σ → σ → Prop) : ℕ → σ → σ → Prop
  | zero (a : σ) : Ticks R 0 a a
  | tick {n : ℕ} {a b c : σ} : R a b → Ticks R n b c → Ticks R (n + 1) a c

/-- If a run of `m` ticks takes `a` to `b` and a run of `n` ticks takes `b` to `c`,
then `m + n` ticks take `a` to `c`: step counts add. -/
theorem Ticks.trans {σ : Type*} {R : σ → σ → Prop} {m n : ℕ} {a b c : σ}
    (h₁ : Ticks R m a b) (h₂ : Ticks R n b c) : Ticks R (m + n) a c := by
  induction h₁ with
  | zero a => simpa using h₂
  | @tick k x y z hxy _ ih =>
    have := Ticks.tick hxy (ih h₂)
    simpa [Nat.add_right_comm] using this

/-- Reading a run with its length forgotten gives the usual "eventually reaches" relation. -/
theorem ticks_iff_reflTransGen {σ : Type*} {R : σ → σ → Prop} {a b : σ} :
    (∃ n, Ticks R n a b) ↔ Relation.ReflTransGen R a b := by
  constructor
  · rintro ⟨n, h⟩
    induction h with
    | zero a => exact Relation.ReflTransGen.refl
    | tick hxy _ ih => exact Relation.ReflTransGen.head hxy ih
  · intro h
    induction h with
    | refl => exact ⟨0, Ticks.zero _⟩
    | tail _ hbc ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, by simpa using hn.trans (Ticks.tick hbc (Ticks.zero _))⟩

/-- `Within R t a b`: `b` is reached from `a` in at most `t` ticks (a step budget). -/
def Within {σ : Type*} (R : σ → σ → Prop) (t : ℕ) (a b : σ) : Prop :=
  ∃ n ≤ t, Ticks R n a b

/-- Two budgeted runs in a row cost at most the sum of their budgets (the ETM chaining rule:
step counts add up). -/
theorem Within.trans {σ : Type*} {R : σ → σ → Prop} {s t : ℕ} {a b c : σ}
    (h₁ : Within R s a b) (h₂ : Within R t b c) : Within R (s + t) a c := by
  obtain ⟨m, hm, p⟩ := h₁
  obtain ⟨n, hn, q⟩ := h₂
  exact ⟨m + n, Nat.add_le_add hm hn, p.trans q⟩

/-- A bigger budget still works. -/
theorem Within.mono {σ : Type*} {R : σ → σ → Prop} {s t : ℕ} {a b : σ}
    (h : Within R s a b) (hst : s ≤ t) : Within R t a b := by
  obtain ⟨m, hm, p⟩ := h
  exact ⟨m, hm.trans hst, p⟩

/-- Link to Mathlib's own deterministic step counter: a run of `n` ticks of the step relation
"`f x = some y`" is the iterate that `StateTransition.EvalsTo` records. -/
theorem ticks_to_iterate {σ : Type*} (f : σ → Option σ) {n : ℕ} {a b : σ}
    (h : Ticks (fun x y => f x = some y) n a b) :
    ((flip bind f)^[n] (some a) : Option σ) = some b := by
  induction h with
  | zero a => rfl
  | tick hxy _ ih =>
    rw [Function.iterate_succ_apply]
    simpa [flip, hxy] using ih

/-- A run of `n` ticks of a deterministic step function is a Mathlib `EvalsToInTime` witness
with budget `n`, so Mathlib's own composition lemmas apply to it. -/
theorem ticks_to_evalsToInTime {σ : Type*} (f : σ → Option σ) {n : ℕ} {a b : σ}
    (h : Ticks (fun x y => f x = some y) n a b) :
    Nonempty (StateTransition.EvalsToInTime f a (some b) n) :=
  ⟨⟨⟨n, ticks_to_iterate f h⟩, le_rfl⟩⟩

/-! ## 3. ledger over steps.  Standard reading: a Lyapunov / potential function that every
step can only shrink by a given factor (accounting along a path). Source: ETM.md law
`mass (step x) ≤ e^δ · fac x · mass x`, here with `δ = 0` (the contracting case). -/

/-- A step ledger: each step multiplies the mass by at most the factor `fac x`, a number in `[0,1]`. -/
structure Ledger (σ : Type*) where
  step : σ → σ
  fac : σ → ℝ
  mass : σ → ℝ
  fac_nonneg : ∀ x, 0 ≤ fac x
  fac_le_one : ∀ x, fac x ≤ 1
  mass_nonneg : ∀ x, 0 ≤ mass x
  law : ∀ x, mass (step x) ≤ fac x * mass x

/-- After `n` ticks the mass is at most the product of the `n` per-step factors times the
starting mass. -/
theorem Ledger.mass_run_le {σ : Type*} (L : Ledger σ) (n : ℕ) (x : σ) :
    L.mass (L.step^[n] x) ≤ (∏ i ∈ Finset.range n, L.fac (L.step^[i] x)) * L.mass x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, Finset.prod_range_succ']
    have h1 := ih (L.step x)
    have h2 := L.law x
    have hp : 0 ≤ ∏ i ∈ Finset.range n, L.fac (L.step^[i] (L.step x)) :=
      Finset.prod_nonneg fun i _ => L.fac_nonneg _
    calc L.mass (L.step^[n] (L.step x))
        ≤ (∏ i ∈ Finset.range n, L.fac (L.step^[i] (L.step x))) * L.mass (L.step x) := h1
      _ ≤ (∏ i ∈ Finset.range n, L.fac (L.step^[i] (L.step x))) * (L.fac x * L.mass x) :=
          mul_le_mul_of_nonneg_left h2 hp
      _ = _ := by simp only [Function.iterate_succ_apply, Function.iterate_zero, id]; ring_nf

/-- If every factor is at most `θ`, then after `n` ticks the mass is at most `θ ^ n` times the
starting mass: shrinking at every tick is progress toward zero. -/
theorem Ledger.mass_run_le_pow {σ : Type*} (L : Ledger σ) {θ : ℝ}
    (hθ : ∀ x, L.fac x ≤ θ) (n : ℕ) (x : σ) :
    L.mass (L.step^[n] x) ≤ θ ^ n * L.mass x := by
  refine (L.mass_run_le n x).trans ?_
  have : ∏ i ∈ Finset.range n, L.fac (L.step^[i] x) ≤ θ ^ n := by
    calc ∏ i ∈ Finset.range n, L.fac (L.step^[i] x)
        ≤ ∏ _i ∈ Finset.range n, θ :=
          Finset.prod_le_prod₀ (fun i _ => L.fac_nonneg _) (fun i _ => hθ _)
      _ = θ ^ n := by simp
  exact mul_le_mul_of_nonneg_right this (L.mass_nonneg x)

/-! ## 4. a vII step and a route.  Steven (vII-definition-v1 §1): "a step is the complex
multiplication by `r·e^{iφ}`"; the phase `φ` is carried without loss, the modulus `r` shrinks.
Standard reading: polar form of a complex number; magnitudes multiply, angles add. -/

/-- One step of a route: multiply by `r · e^{iφ}`. -/
noncomputable def stepC (r φ : ℝ) : ℂ := (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)

/-- The turning part of a step never changes the size: `e^{iφ}` has modulus exactly 1
(the lossless transport). -/
theorem turn_norm (φ : ℝ) : ‖Complex.exp ((φ : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I φ

/-- A route of steps multiplies the moduli and adds the phases:
`∏ r_k e^{iφ_k} = (∏ r_k) · e^{i (∑ φ_k)}`. -/
theorem route_eq {ι : Type*} (s : Finset ι) (r φ : ι → ℝ) :
    ∏ k ∈ s, stepC (r k) (φ k) =
      ((∏ k ∈ s, r k : ℝ) : ℂ) * Complex.exp (((∑ k ∈ s, φ k : ℝ) : ℂ) * Complex.I) := by
  unfold stepC
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
  push_cast
  congr 2
  rw [Finset.sum_mul]

/-- The size of a whole route is the product of the step sizes, so with every `r ≤ 1` a longer
route can only get smaller (decay) while its phase stays exact (transport). -/
theorem route_norm {ι : Type*} (s : Finset ι) (r φ : ι → ℝ) (hr : ∀ k, 0 ≤ r k) :
    ‖∏ k ∈ s, stepC (r k) (φ k)‖ = ∏ k ∈ s, r k := by
  rw [route_eq, norm_mul, turn_norm, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Finset.prod_nonneg fun k _ => hr k)]

/-- A route whose steps all have size at most 1 has size at most 1. -/
theorem route_norm_le_one {ι : Type*} (s : Finset ι) (r φ : ι → ℝ)
    (h0 : ∀ k, 0 ≤ r k) (h1 : ∀ k, r k ≤ 1) :
    ‖∏ k ∈ s, stepC (r k) (φ k)‖ ≤ 1 := by
  rw [route_norm s r φ h0]
  exact Finset.prod_le_one₀ (fun k _ => h0 k) (fun k _ => h1 k)

/-! ## 5. why-link, phase = yes / no.  Steven (vII-definition-v1 §9): "The phase should be yes/no
to a relational why". Moin's reading [I]: a link is (A, why, B); phase 0 = yes, π = no.
Standard reading: a sign `+1` / `-1` (parity) multiplying along a path. -/

/-- The answer to a why. -/
inductive Answer | yes | no

/-- Phase of an answer: `0` for yes, `π` for no. -/
noncomputable def Answer.phase : Answer → ℝ
  | .yes => 0
  | .no => Real.pi

/-- A yes multiplies by `+1`. -/
theorem yes_is_plus_one : Complex.exp ((Answer.yes.phase : ℂ) * Complex.I) = 1 := by
  simp [Answer.phase]

/-- A no multiplies by `-1`. -/
theorem no_is_minus_one : Complex.exp ((Answer.no.phase : ℂ) * Complex.I) = -1 := by
  simp [Answer.phase, Complex.exp_pi_mul_I]

/-- Two no's in a row make a yes (the phases add to a full turn). -/
theorem no_no_is_yes :
    Complex.exp ((Answer.no.phase : ℂ) * Complex.I) * Complex.exp ((Answer.no.phase : ℂ) * Complex.I)
      = 1 := by
  rw [no_is_minus_one]; norm_num

/-- A yes-state: how much of the link is decided yes, a number in `[0,1]`; the rest is undecided. -/
structure YesState where
  yes : ℝ
  nonneg : 0 ≤ yes
  le_one : yes ≤ 1

/-- The undecided remainder of a yes-state. -/
def YesState.undecided (y : YesState) : ℝ := 1 - y.yes

/-- Decided plus undecided is everything. -/
theorem YesState.yes_add_undecided (y : YesState) : y.yes + y.undecided = 1 := by
  simp [YesState.undecided]

/-- The undecided part is itself between 0 and 1. -/
theorem YesState.undecided_mem (y : YesState) : 0 ≤ y.undecided ∧ y.undecided ≤ 1 := by
  unfold YesState.undecided
  constructor <;> linarith [y.nonneg, y.le_one]

/-! ## 6. quarter-turn (the "kink" `r`, Steven-confirmed four-sector phase).
Standard reading: multiplication by `i`. -/

/-- A quarter-turn done twice is a no, done four times is back to the start. -/
theorem quarter_turn : Complex.I * Complex.I = -1 ∧ Complex.I ^ 4 = 1 := by
  refine ⟨Complex.I_mul_I, ?_⟩
  have : Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
  rw [this, Complex.I_sq]; norm_num

/-! ## 7. E0 (the base meaning).  Lessons 2: "nothing about the content can be said other than its
Existence/Count; the en/decode needs a base E0 meaning embedding to map to." No formal definition
of E0 is written in Steven's sources, so only this one sentence is pinned [I]. -/

/-- A count means something only through a shared decoder: two decoders can disagree on the very
same count, so counts alone do not fix a meaning. -/
theorem count_needs_shared_decoder : ∃ d₁ d₂ : ℕ → Bool, d₁ 0 ≠ d₂ 0 :=
  ⟨fun _ => true, fun _ => false, by decide⟩

/-- With one shared decoder, the same count always decodes to the same meaning. -/
theorem shared_decoder_agrees {M : Type*} (d : ℕ → M) {a b : ℕ} (h : a = b) : d a = d b :=
  congrArg d h

end Dmp

#print axioms Dmp.Ticks.trans
#print axioms Dmp.Within.trans
#print axioms Dmp.ticks_iff_reflTransGen
#print axioms Dmp.ticks_to_evalsToInTime
#print axioms Dmp.Ledger.mass_run_le_pow
#print axioms Dmp.route_eq
#print axioms Dmp.route_norm
#print axioms Dmp.no_no_is_yes
#print axioms Dmp.quarter_turn
