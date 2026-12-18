import Mathlib

/-!
CompetitorTestCollapse: toolkit brick for the competitor-test pricing family on the pnp hub
(e.g., rows `909f448266e5` and `cea544e09cce`, "one competitor test A and threshold l (at least 12)
... (if o then l else 11 - l) * Z").

Because `l : ℕ` with `k + 1 ≤ l` forces truncated natural subtraction `k - l = 0`, the `o = false`
branch contributes `0 * Z = 0` to the RHS while adding `(if A w = false then Z else 0) ≥ 0` to
every `w`-constraint on the LHS. Consequently:

1. `competitorTest_iff_zeroZ`: the existential competitor-test pricing statement is logically
   equivalent to the pure `Z = 0` (competitor-free) pricing statement.
2. `not_zeroZ_of_fractionalCover`: Farkas refutation bridge — a single eligible `t` together with
   a finite weighted family of eligible `w` of total weight `≤ B * K` covering every cell, row,
   and column demand at scale `K > 0` refutes the `Z = 0` pricing statement.
3. `not_competitorTest_of_fractionalCover`: combines (1) and (2) to refute the entire
   competitor-test statement from one `t` and one rational fractional cover.

This brick proves the structural reduction and Farkas refutation bridge; it does not decide the
concrete 25×30 instance `909f448266e5` itself.
Created with AI assistance.
-/

namespace CompetitorTestCollapse

open Finset

section Reduction

variable {S T P : Type*}

/-- Abstract competitor-test pricing condition matching the `909f448266e5` / `cea544e09cce` shape:
    `k + 1 ≤ l` (e.g. `k = 11`, `12 ≤ l`) and `(if o then l else k - l) * Z` over `ℕ`. -/
def CompetitorTest (k B : ℕ) (EligT : T → Prop) (EligW : T → S → Prop)
    (rhs : T → P → ℕ) (lhs : T → S → P → ℕ) : Prop :=
  ∃ (A : S → Bool) (l : ℕ), k + 1 ≤ l ∧
    ∀ t : T, EligT t → ∀ o : Bool,
      ∃ (π : P) (M Z : ℕ),
        B * M + 1 ≤ rhs t π + (if o then l else k - l) * Z ∧
        ∀ w : S, EligW t w → lhs t w π + (if A w = o then Z else 0) ≤ M

/-- Pure `Z = 0` (competitor-free) pricing condition. -/
def ZeroZPricing (B : ℕ) (EligT : T → Prop) (EligW : T → S → Prop)
    (rhs : T → P → ℕ) (lhs : T → S → P → ℕ) : Prop :=
  ∀ t : T, EligT t →
    ∃ (π : P) (M : ℕ),
      B * M + 1 ≤ rhs t π ∧
      ∀ w : S, EligW t w → lhs t w π ≤ M

/-- Because `k + 1 ≤ l` implies `k - l = 0` in `ℕ`, instantiating `o = false` eliminates `Z`
    from the RHS while keeping `lhs ≤ lhs + (if A w = false then Z else 0) ≤ M`. -/
theorem zeroZ_of_competitorTest {k B : ℕ} {EligT : T → Prop} {EligW : T → S → Prop}
    {rhs : T → P → ℕ} {lhs : T → S → P → ℕ}
    (h : CompetitorTest k B EligT EligW rhs lhs) :
    ZeroZPricing B EligT EligW rhs lhs := by
  rcases h with ⟨A, l, hl, hbody⟩
  have hsub : k - l = 0 := Nat.sub_eq_zero_of_le (by omega)
  intro t ht
  rcases hbody t ht false with ⟨π, M, Z, hrhs, hlhs⟩
  refine ⟨π, M, ?_, ?_⟩
  · simp [hsub] at hrhs
    exact hrhs
  · intro w hw
    have h1 := hlhs w hw
    omega

/-- Conversely, pure `Z = 0` prices discharge both `o = true` and `o = false` for any `A` and
    `l = k + 1`. -/
theorem competitorTest_of_zeroZ {k B : ℕ} {EligT : T → Prop} {EligW : T → S → Prop}
    {rhs : T → P → ℕ} {lhs : T → S → P → ℕ}
    (h : ZeroZPricing B EligT EligW rhs lhs) :
    CompetitorTest k B EligT EligW rhs lhs := by
  refine ⟨fun _ => false, k + 1, le_rfl, ?_⟩
  intro t ht _o
  rcases h t ht with ⟨π, M, hrhs, hlhs⟩
  refine ⟨π, M, 0, ?_, ?_⟩
  · simpa using hrhs
  · intro w hw
    simpa using hlhs w hw

/-- Exact equivalence: `CompetitorTest` with `k + 1 ≤ l` and `k - l` over `ℕ` collapses to
    `ZeroZPricing`. -/
theorem competitorTest_iff_zeroZ {k B : ℕ} {EligT : T → Prop} {EligW : T → S → Prop}
    {rhs : T → P → ℕ} {lhs : T → S → P → ℕ} :
    CompetitorTest k B EligT EligW rhs lhs ↔ ZeroZPricing B EligT EligW rhs lhs :=
  ⟨zeroZ_of_competitorTest, competitorTest_of_zeroZ⟩

end Reduction

section Farkas

variable {X I J S : Type*} [DecidableEq X] [DecidableEq I] [DecidableEq J] [DecidableEq S]
  [Fintype I] [Fintype J]

/-- Pricing tuple `(p, f, g)` for cell, row, and column prices. -/
structure Prices (X I J : Type*) where
  p : X → ℕ
  f : I → ℕ
  g : J → ℕ

/-- RHS of the dual pricing inequality for a fixed remaining cell set `Drem` and row/column demands. -/
def pricingRhs (Drem : Finset X) (rowDem : I → ℕ) (colDem : J → ℕ) (π : Prices X I J) : ℕ :=
  (∑ x ∈ Drem, π.p x) + (∑ i : I, rowDem i * π.f i) + (∑ j : J, colDem j * π.g j)

/-- LHS of the `w`-constraint for a box `w` with covered cells `boxCells w`, rows `boxRows w`,
    and columns `boxCols w`. -/
def pricingLhs (Drem : Finset X) (boxCells : S → Finset X) (boxRows : S → Finset I)
    (boxCols : S → Finset J) (w : S) (π : Prices X I J) : ℕ :=
  (∑ x ∈ Drem ∩ boxCells w, π.p x) + (∑ i ∈ boxRows w, π.f i) + (∑ j ∈ boxCols w, π.g j)

/-- Weighted sum of `∑_{x ∈ Drem ∩ boxCells w} p x` swaps into cell-wise coverage weights. -/
lemma sum_cells_swap (W : Finset S) (α : S → ℕ) (Drem : Finset X)
    (boxCells : S → Finset X) (p : X → ℕ) :
    ∑ w ∈ W, α w * (∑ x ∈ Drem ∩ boxCells w, p x) =
      ∑ x ∈ Drem, (∑ w ∈ W.filter (fun w => x ∈ boxCells w), α w) * p x := by
  have h1 : ∀ w ∈ W, α w * (∑ x ∈ Drem ∩ boxCells w, p x) =
      ∑ x ∈ Drem, if x ∈ boxCells w then α w * p x else 0 := by
    intro w _
    rw [Finset.mul_sum, Finset.sum_ite_mem]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul, Finset.sum_filter]

/-- Weighted sum of `∑_{i ∈ boxRows w} f i` swaps into row-wise coverage weights. -/
lemma sum_rows_swap (W : Finset S) (α : S → ℕ) (boxRows : S → Finset I) (f : I → ℕ) :
    ∑ w ∈ W, α w * (∑ i ∈ boxRows w, f i) =
      ∑ i : I, (∑ w ∈ W.filter (fun w => i ∈ boxRows w), α w) * f i := by
  have h1 : ∀ w ∈ W, α w * (∑ i ∈ boxRows w, f i) =
      ∑ i : I, if i ∈ boxRows w then α w * f i else 0 := by
    intro w _
    rw [Finset.mul_sum, ← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun i => i ∈ boxRows w) = boxRows w := by
      ext i; simp
    rw [hfilt]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, Finset.sum_filter]

/-- Farkas refutation bridge for `ZeroZPricing`: a finite weighted cover `(W, α)` at scale `K > 0`
    with total weight `≤ B * K` refutes strict `Z = 0` dual pricing for that `t`. -/
theorem not_zeroZ_single {B K : ℕ} (hK : 0 < K)
    {Drem : Finset X} {rowDem : I → ℕ} {colDem : J → ℕ}
    {boxCells : S → Finset X} {boxRows : S → Finset I} {boxCols : S → Finset J}
    {EligW : S → Prop}
    (W : Finset S) (α : S → ℕ)
    (hElig : ∀ w ∈ W, EligW w)
    (hTot : ∑ w ∈ W, α w ≤ B * K)
    (hCell : ∀ x ∈ Drem, K ≤ ∑ w ∈ W.filter (fun w => x ∈ boxCells w), α w)
    (hRow : ∀ i : I, rowDem i * K ≤ ∑ w ∈ W.filter (fun w => i ∈ boxRows w), α w)
    (hCol : ∀ j : J, colDem j * K ≤ ∑ w ∈ W.filter (fun w => j ∈ boxCols w), α w) :
    ¬ ∃ (π : Prices X I J) (M : ℕ),
        B * M + 1 ≤ pricingRhs Drem rowDem colDem π ∧
        ∀ w : S, EligW w → pricingLhs Drem boxCells boxRows boxCols w π ≤ M := by
  rintro ⟨π, M, hrhs, hlhs⟩
  -- Upper bound: ∑ w ∈ W, α w * lhs w ≤ (∑ w ∈ W, α w) * M ≤ B * K * M
  have hUpper : ∑ w ∈ W, α w * pricingLhs Drem boxCells boxRows boxCols w π ≤ B * K * M := by
    calc ∑ w ∈ W, α w * pricingLhs Drem boxCells boxRows boxCols w π
        ≤ ∑ w ∈ W, α w * M :=
          Finset.sum_le_sum fun w hw => Nat.mul_le_mul_left (α w) (hlhs w (hElig w hw))
      _ = (∑ w ∈ W, α w) * M := (Finset.sum_mul W α M).symm
      _ ≤ B * K * M := Nat.mul_le_mul_right M hTot
  -- Lower bound: K * rhs ≤ ∑ w ∈ W, α w * lhs w
  have hCellSum : K * (∑ x ∈ Drem, π.p x) ≤ ∑ w ∈ W, α w * (∑ x ∈ Drem ∩ boxCells w, π.p x) := by
    rw [sum_cells_swap, Finset.mul_sum]
    exact Finset.sum_le_sum fun x hx => Nat.mul_le_mul_right (π.p x) (hCell x hx)
  have hRowSum : K * (∑ i : I, rowDem i * π.f i) ≤ ∑ w ∈ W, α w * (∑ i ∈ boxRows w, π.f i) := by
    rw [sum_rows_swap, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc K * (rowDem i * π.f i) = (rowDem i * K) * π.f i := by ring
      _ ≤ (∑ w ∈ W.filter (fun w => i ∈ boxRows w), α w) * π.f i :=
          Nat.mul_le_mul_right (π.f i) (hRow i)
  have hColSum : K * (∑ j : J, colDem j * π.g j) ≤ ∑ w ∈ W, α w * (∑ j ∈ boxCols w, π.g j) := by
    rw [sum_rows_swap, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    calc K * (colDem j * π.g j) = (colDem j * K) * π.g j := by ring
      _ ≤ (∑ w ∈ W.filter (fun w => j ∈ boxCols w), α w) * π.g j :=
          Nat.mul_le_mul_right (π.g j) (hCol j)
  have hExpand : ∑ w ∈ W, α w * pricingLhs Drem boxCells boxRows boxCols w π =
      (∑ w ∈ W, α w * (∑ x ∈ Drem ∩ boxCells w, π.p x)) +
      (∑ w ∈ W, α w * (∑ i ∈ boxRows w, π.f i)) +
      (∑ w ∈ W, α w * (∑ j ∈ boxCols w, π.g j)) := by
    simp only [pricingLhs, mul_add, Finset.sum_add_distrib]
  have hLower : K * pricingRhs Drem rowDem colDem π ≤
      ∑ w ∈ W, α w * pricingLhs Drem boxCells boxRows boxCols w π := by
    rw [hExpand]
    simp only [pricingRhs, mul_add]
    omega
  have hStrict : K * (B * M + 1) ≤ K * pricingRhs Drem rowDem colDem π :=
    Nat.mul_le_mul_left K hrhs
  have hContradict : K * (B * M + 1) ≤ B * K * M := le_trans hStrict (le_trans hLower hUpper)
  have hEq : K * (B * M + 1) = B * K * M + K := by ring
  omega

/-- Combined refutation: a single eligible `t₀` with a finite rational cover of total weight
    `≤ B` refutes the entire `CompetitorTest` statement (for any `A`, any `l ≥ k + 1`). -/
theorem not_competitorTest_of_fractionalCover {T : Type*} {k B K : ℕ} (hK : 0 < K)
    {EligT : T → Prop} {EligW : T → S → Prop}
    {Drem : T → Finset X} {rowDem : T → I → ℕ} {colDem : T → J → ℕ}
    {boxCells : S → Finset X} {boxRows : S → Finset I} {boxCols : S → Finset J}
    (t₀ : T) (ht₀ : EligT t₀)
    (W : Finset S) (α : S → ℕ)
    (hElig : ∀ w ∈ W, EligW t₀ w)
    (hTot : ∑ w ∈ W, α w ≤ B * K)
    (hCell : ∀ x ∈ Drem t₀, K ≤ ∑ w ∈ W.filter (fun w => x ∈ boxCells w), α w)
    (hRow : ∀ i : I, rowDem t₀ i * K ≤ ∑ w ∈ W.filter (fun w => i ∈ boxRows w), α w)
    (hCol : ∀ j : J, colDem t₀ j * K ≤ ∑ w ∈ W.filter (fun w => j ∈ boxCols w), α w) :
    ¬ CompetitorTest k B EligT EligW
        (fun t π => pricingRhs (Drem t) (rowDem t) (colDem t) π)
        (fun t w π => pricingLhs (Drem t) boxCells boxRows boxCols w π) := by
  intro hCT
  have hZZ := zeroZ_of_competitorTest hCT t₀ ht₀
  exact not_zeroZ_single hK W α hElig hTot hCell hRow hCol hZZ

end Farkas

end CompetitorTestCollapse
