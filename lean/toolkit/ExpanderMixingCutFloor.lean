import Mathlib

/-!
# ExpanderMixingCutFloor: Alon-Chung (1988) spectral cut lower bound for symmetric regular matrices
(KBL toolkit, brick 2mq)

Need evidence: pnp hub row `1ae9cda0a76e` (prove drafted L2 t0 r1 60p, parent `25e8e5577eb4`):
"Expander mixing cut floor (classical, Alon-Chung 1988): a symmetric matrix with row sums d and
Rayleigh quotient at most l on vectors summing to 0 has cut(S) at least (d - l)|S|(n - |S|)/n.
Test vector 1_S - (|S|/n)1."
Feeds: explicit constant c for odd-charge Tseitin resolution width on LPS X(5,13) (2184 vertices)
from the 2*sqrt(5) spectral bound.

DMP / PDL IM frame (verbose IM):
- SAY: Scale the centered indicator vector `1_S - (|S|/n) 1` by `n` to avoid division:
  `x i = if i ∈ S then n - |S| else -|S|`. Then `∑ i, x i = 0`, `⟨x, x⟩ = n |S| (n - |S|)`,
  and by symmetry and constant row sum `d`,
  `⟨x, A x⟩ = n d |S| (n - |S|) - n^2 cut(S)`.
  Applying the Rayleigh upper bound `⟨x, A x⟩ ≤ l ⟨x, x⟩` and cancelling `n > 0` yields
  `(d - l) |S| (n - |S|) ≤ n cut(S)` (and `n = 0` holds trivially with `0 ≤ 0`).
- COUNT:
  - Test vector `testVec S`: two values (`n - |S|` on `S`, `-|S|` on `Sᶜ`), zero sum.
  - Quadratic form splits into internal sum `∑_{i∈S, j∈S} A i j` and row-sum remainder;
    the internal sum equals `|S| d - cut(S)`.
  - Block check: elementary finite-sum linear algebra; no ETM, vII, vBox, or vAPI claimed.
- WHY-LINKS:
  1. [phase 0, 1.0] `testVec_sum_zero`: `|S|(n - |S|) + (n - |S|)(-|S|) = 0`.
  2. [phase 0, 1.0] `testVec_dot_self`: `|S|(n - |S|)^2 + (n - |S|)|S|^2 = n |S| (n - |S|)`.
  3. [phase 0, 1.0] `testVec_quad_form`: writing `x i = n · 1_S i - |S|`, the constant
     part of `A x` is orthogonal to `x` (since `∑ x = 0`), symmetry gives column sums `d`,
     and `∑_{i∈S, j∈S} A i j = |S| d - cut(S)`.
  4. [phase 0, 1.0] `expander_mixing_cut_floor`: `hRay (testVec S)` gives
     `n ((d - l) |S| (n - |S|)) ≤ n (n cut(S))`; cancel `n > 0` (handle `n = 0` directly).
- TICKS: 1 algebraic reduction (no iteration, no case split beyond `n = 0` vs `n > 0`).
- BREAK:
  - Sharpness (`break_complete_graph_tight`): on the complete graph `K_n`
    (`A i j = if i = j then 0 else 1`), `d = n - 1`, `l = -1`, equality holds identically
    for every `S : Finset (Fin n)`, so the factor `(d - l)` cannot be improved.
  - Hypothesis tightness (`break_rayleigh_hypothesis_needed`): on `K_2` with `d = 1` and
    `l = -2 < -1` (violating the Rayleigh hypothesis), the inequality fails on `S = {0}`.
-/

namespace KBL.ExpanderMixingCutFloor

open Matrix

/-- The cut weight between `S` and `Sᶜ` for a matrix `A : Matrix (Fin n) (Fin n) ℝ`. -/
def cutSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ Sᶜ, A i j

/-- Division-free scaled centered indicator `n · 1_S - |S| · 1`. -/
def testVec {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : ℝ :=
  if i ∈ S then (n : ℝ) - (S.card : ℝ) else -(S.card : ℝ)

/-- Alternative form `testVec S i = n * (if i ∈ S then 1 else 0) - |S|`. -/
theorem testVec_eq_scaled_indicator {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    testVec S i = (n : ℝ) * (if i ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) := by
  unfold testVec
  split_ifs <;> ring

/-- Cardinality of the complement `Sᶜ` in `Fin n` cast to `ℝ`. -/
theorem card_compl_real {n : ℕ} (S : Finset (Fin n)) :
    ((Sᶜ : Finset (Fin n)).card : ℝ) = (n : ℝ) - (S.card : ℝ) := by
  have h : S.card + Sᶜ.card = n := by
    simp [Fintype.card_fin]
  have h' : (S.card : ℝ) + (Sᶜ.card : ℝ) = (n : ℝ) := by exact_mod_cast h
  linarith

/-- The test vector sums to zero. -/
theorem testVec_sum_zero {n : ℕ} (S : Finset (Fin n)) :
    ∑ i : Fin n, testVec S i = 0 := by
  have hsplit :
      (∑ i : Fin n, testVec S i) =
        (∑ i ∈ S, testVec S i) + ∑ i ∈ Sᶜ, testVec S i := by
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  rw [hsplit]
  have h1 : ∑ i ∈ S, testVec S i = (S.card : ℝ) * ((n : ℝ) - (S.card : ℝ)) := by
    have : ∑ i ∈ S, testVec S i = ∑ _i ∈ S, ((n : ℝ) - (S.card : ℝ)) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [testVec, hi]
    rw [this, Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ i ∈ Sᶜ, testVec S i = ((Sᶜ : Finset (Fin n)).card : ℝ) * (-(S.card : ℝ)) := by
    have : ∑ i ∈ Sᶜ, testVec S i = ∑ _i ∈ Sᶜ, (-(S.card : ℝ)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hni : i ∉ S := Finset.mem_compl.mp hi
      simp [testVec, hni]
    rw [this, Finset.sum_const, nsmul_eq_mul]
  rw [h1, h2, card_compl_real]
  ring

/-- Squared Euclidean norm of the test vector: `n |S| (n - |S|)`. -/
theorem testVec_dot_self {n : ℕ} (S : Finset (Fin n)) :
    dotProduct (testVec S) (testVec S) =
      (n : ℝ) * (S.card : ℝ) * ((n : ℝ) - (S.card : ℝ)) := by
  unfold dotProduct
  have hsplit :
      (∑ i : Fin n, testVec S i * testVec S i) =
        (∑ i ∈ S, testVec S i * testVec S i) +
        ∑ i ∈ Sᶜ, testVec S i * testVec S i := by
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  rw [hsplit]
  have h1 :
      ∑ i ∈ S, testVec S i * testVec S i =
        (S.card : ℝ) * (((n : ℝ) - (S.card : ℝ)) * ((n : ℝ) - (S.card : ℝ))) := by
    have : ∑ i ∈ S, testVec S i * testVec S i =
        ∑ _i ∈ S, (((n : ℝ) - (S.card : ℝ)) * ((n : ℝ) - (S.card : ℝ))) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [testVec, hi]
    rw [this, Finset.sum_const, nsmul_eq_mul]
  have h2 :
      ∑ i ∈ Sᶜ, testVec S i * testVec S i =
        ((Sᶜ : Finset (Fin n)).card : ℝ) * ((-(S.card : ℝ)) * (-(S.card : ℝ))) := by
    have : ∑ i ∈ Sᶜ, testVec S i * testVec S i =
        ∑ _i ∈ Sᶜ, ((-(S.card : ℝ)) * (-(S.card : ℝ))) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hni : i ∉ S := Finset.mem_compl.mp hi
      simp [testVec, hni]
    rw [this, Finset.sum_const, nsmul_eq_mul]
  rw [h1, h2, card_compl_real]
  ring

/-- Column sums of a symmetric matrix with constant row sum `d` also equal `d`. -/
theorem col_sum_eq_of_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {d : ℝ}
    (hSymm : A.IsSymm) (hRow : ∀ i, ∑ j, A i j = d) (j : Fin n) :
    ∑ i, A i j = d := by
  have hentry : ∀ i, A i j = A j i := fun i => by
    have := congr_fun (congr_fun hSymm j) i
    simpa [Matrix.transpose_apply] using this
  simp_rw [hentry]
  exact hRow j

/-- Symmetry of `cutSum` under complementation for symmetric matrices. -/
theorem cutSum_compl {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hSymm : A.IsSymm)
    (S : Finset (Fin n)) :
    cutSum A Sᶜ = cutSum A S := by
  unfold cutSum
  rw [compl_compl]
  rw [Finset.sum_comm (f := fun i j => A i j)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have := congr_fun (congr_fun hSymm i) j
  simpa [Matrix.transpose_apply] using this

/-- Internal sum plus cut sum equals `|S| d` when all row sums equal `d`. -/
theorem internal_add_cutSum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {d : ℝ}
    (hRow : ∀ i, ∑ j, A i j = d) (S : Finset (Fin n)) :
    (∑ i ∈ S, ∑ j ∈ S, A i j) + cutSum A S = (S.card : ℝ) * d := by
  unfold cutSum
  rw [← Finset.sum_add_distrib]
  have hinner : ∀ i ∈ S, (∑ j ∈ S, A i j) + (∑ j ∈ Sᶜ, A i j) = d := by
    intro i _
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    exact hRow i
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]

/-- Action of `A` on the test vector: `(A *ᵥ testVec S) i = n ∑_{j ∈ S} A i j - |S| d`. -/
theorem mulVec_testVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {d : ℝ}
    (hRow : ∀ i, ∑ j, A i j = d) (S : Finset (Fin n)) (i : Fin n) :
    A.mulVec (testVec S) i = (n : ℝ) * (∑ j ∈ S, A i j) - (S.card : ℝ) * d := by
  unfold Matrix.mulVec dotProduct
  have hterm : ∀ j : Fin n,
      A i j * testVec S j =
        (n : ℝ) * (if j ∈ S then A i j else 0) - (S.card : ℝ) * A i j := by
    intro j
    rw [testVec_eq_scaled_indicator]
    split_ifs <;> ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_ite_mem, Finset.univ_inter, hRow i]

/-- Exact quadratic form identity for `testVec S`. -/
theorem testVec_quad_form {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {d : ℝ}
    (hSymm : A.IsSymm) (hRow : ∀ i, ∑ j, A i j = d) (S : Finset (Fin n)) :
    dotProduct (testVec S) (A.mulVec (testVec S)) =
      (n : ℝ) * d * (S.card : ℝ) * ((n : ℝ) - (S.card : ℝ)) -
      (n : ℝ) ^ 2 * cutSum A S := by
  unfold dotProduct
  simp_rw [mulVec_testVec hRow S]
  have hexpand : ∀ i : Fin n,
      testVec S i * ((n : ℝ) * (∑ j ∈ S, A i j) - (S.card : ℝ) * d) =
        (n : ℝ) ^ 2 * (if i ∈ S then ∑ j ∈ S, A i j else 0)
        - (n : ℝ) * (S.card : ℝ) * (∑ j ∈ S, A i j)
        - ((S.card : ℝ) * d) * testVec S i := by
    intro i
    unfold testVec
    split_ifs <;> ring
  simp_rw [hexpand]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_ite_mem, Finset.univ_inter, testVec_sum_zero S, mul_zero, sub_zero]
  have hcol : ∑ i : Fin n, ∑ j ∈ S, A i j = (S.card : ℝ) * d := by
    rw [Finset.sum_comm (f := fun i j => A i j)]
    have hc : ∀ j ∈ S, ∑ i : Fin n, A i j = d := fun j _ =>
      col_sum_eq_of_isSymm hSymm hRow j
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
  have hint : ∑ i ∈ S, ∑ j ∈ S, A i j = (S.card : ℝ) * d - cutSum A S := by
    linarith [internal_add_cutSum hRow S]
  rw [hcol, hint]
  ring

/-- **Alon-Chung (1988) Expander Mixing Cut Floor**:
    for any symmetric matrix `A` with constant row sums `d` and Rayleigh quotient at most `l`
    on mean-zero vectors, `(d - l) |S| (n - |S|) ≤ n cut(S)`. -/
theorem expander_mixing_cut_floor
    (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (d l : ℝ)
    (hSymm : A.IsSymm)
    (hRow : ∀ i, ∑ j, A i j = d)
    (hRay : ∀ x : Fin n → ℝ, ∑ i, x i = 0 → dotProduct x (A.mulVec x) ≤ l * dotProduct x x)
    (S : Finset (Fin n)) :
    (d - l) * (S.card : ℝ) * ((n : ℝ) - (S.card : ℝ)) ≤ (n : ℝ) * cutSum A S := by
  by_cases hn : n = 0
  · subst hn
    have hS : S.card = 0 := by simp [Finset.eq_empty_of_isEmpty S]
    simp [hS]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hray := hRay (testVec S) (testVec_sum_zero S)
    rw [testVec_quad_form hSymm hRow S, testVec_dot_self S] at hray
    have hmul :
        (n : ℝ) * ((d - l) * (S.card : ℝ) * ((n : ℝ) - (S.card : ℝ))) ≤
          (n : ℝ) * ((n : ℝ) * cutSum A S) := by
      linarith
    exact le_of_mul_le_mul_left hmul hn_pos

/-- Exact statement of pnp hub row `1ae9cda0a76e` (60p, parent `25e8e5577eb4`). -/
theorem hub_1ae9cda0a76e :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (d l : ℝ),
      A.IsSymm →
      (∀ i, ∑ j, A i j = d) →
      (∀ x : Fin n → ℝ, ∑ i, x i = 0 → dotProduct x (A.mulVec x) ≤ l * dotProduct x x) →
      ∀ S : Finset (Fin n),
        (d - l) * (S.card : ℝ) * ((n : ℝ) - S.card) ≤
          (n : ℝ) * ∑ i ∈ S, ∑ j ∈ Sᶜ, A i j :=
  fun n A d l hSymm hRow hRay S =>
    expander_mixing_cut_floor n A d l hSymm hRow hRay S

/-- Cheeger-type edge-expansion corollary: for `2 |S| ≤ n` and `0 ≤ d - l`,
    `(d - l) |S| ≤ 2 cut(S)`. -/
theorem cheeger_edge_expansion
    (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (d l : ℝ)
    (hSymm : A.IsSymm)
    (hRow : ∀ i, ∑ j, A i j = d)
    (hRay : ∀ x : Fin n → ℝ, ∑ i, x i = 0 → dotProduct x (A.mulVec x) ≤ l * dotProduct x x)
    (hdl : 0 ≤ d - l)
    (S : Finset (Fin n)) (hSmall : 2 * S.card ≤ n) :
    (d - l) * (S.card : ℝ) ≤ 2 * cutSum A S := by
  by_cases hn : n = 0
  · subst hn
    have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst hS
    simp [cutSum]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hfloor := expander_mixing_cut_floor n A d l hSymm hRow hRay S
    have hhalf : (n : ℝ) ≤ 2 * ((n : ℝ) - (S.card : ℝ)) := by
      have : (2 : ℝ) * (S.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hSmall
      linarith
    have hnonneg : 0 ≤ (d - l) * (S.card : ℝ) :=
      mul_nonneg hdl (Nat.cast_nonneg S.card)
    have hmul : (n : ℝ) * ((d - l) * (S.card : ℝ)) ≤ (n : ℝ) * (2 * cutSum A S) := by
      calc (n : ℝ) * ((d - l) * (S.card : ℝ))
          ≤ (2 * ((n : ℝ) - (S.card : ℝ))) * ((d - l) * (S.card : ℝ)) :=
            mul_le_mul_of_nonneg_right hhalf hnonneg
        _ = 2 * ((d - l) * (S.card : ℝ) * ((n : ℝ) - (S.card : ℝ))) := by ring
        _ ≤ 2 * ((n : ℝ) * cutSum A S) := by linarith
        _ = (n : ℝ) * (2 * cutSum A S) := by ring
    exact le_of_mul_le_mul_left hmul hn_pos

/-- Complete-graph adjacency matrix `(K_n)_{ij} = 1_{i ≠ j}`. -/
def completeAdj (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i = j then 0 else 1

/-- **Break test (sharpness):** on `K_n` (`n ≥ 1`), `d = n - 1`, `l = -1`, all hypotheses
    of `expander_mixing_cut_floor` hold and EQUALITY holds for every `S : Finset (Fin n)`.
    Hence the spectral gap factor `(d - l)` cannot be strictly improved. -/
theorem break_complete_graph_tight (n : ℕ) (_hn : 1 ≤ n) :
    (completeAdj n).IsSymm ∧
    (∀ i, ∑ j, completeAdj n i j = (n : ℝ) - 1) ∧
    (∀ x : Fin n → ℝ, ∑ i, x i = 0 →
      dotProduct x ((completeAdj n).mulVec x) ≤ (-1 : ℝ) * dotProduct x x) ∧
    (∀ S : Finset (Fin n),
      (((n : ℝ) - 1) - (-1 : ℝ)) * (S.card : ℝ) * ((n : ℝ) - (S.card : ℝ)) =
        (n : ℝ) * cutSum (completeAdj n) S) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    simp [completeAdj, eq_comm]
  · intro i
    have hsplit :
        (∑ j : Fin n, if i = j then (0 : ℝ) else 1) =
          (∑ j : Fin n, (1 : ℝ)) - ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> ring
    simp only [completeAdj, Matrix.of_apply]
    rw [hsplit]
    simp
  · intro x hx
    have hmul : ∀ i : Fin n, (completeAdj n).mulVec x i = -x i := by
      intro i
      unfold Matrix.mulVec dotProduct
      have hterm : ∀ j : Fin n, completeAdj n i j * x j = x j - (if i = j then x j else 0) := by
        intro j
        simp only [completeAdj, Matrix.of_apply]
        split_ifs <;> ring
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, hx]
      simp
    have hdot : dotProduct x ((completeAdj n).mulVec x) = (-1 : ℝ) * dotProduct x x := by
      unfold dotProduct
      simp_rw [hmul]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    exact le_of_eq hdot
  · intro S
    have hcut : cutSum (completeAdj n) S = (S.card : ℝ) * ((n : ℝ) - (S.card : ℝ)) := by
      unfold cutSum
      have hinner : ∀ i ∈ S, ∑ j ∈ Sᶜ, completeAdj n i j = ((Sᶜ : Finset (Fin n)).card : ℝ) := by
        intro i hi
        have h1 : ∀ j ∈ Sᶜ, completeAdj n i j = 1 := by
          intro j hj
          have hne : i ≠ j := fun h => (Finset.mem_compl.mp hj) (h ▸ hi)
          simp [completeAdj, hne]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, card_compl_real]
    rw [hcut]
    ring

/-- **Break test (Rayleigh hypothesis tightness):** on `K_2` with `d = 1` and `l = -2 < -1`
    (violating the Rayleigh upper bound), the cut inequality fails on `S = {0}`. -/
theorem break_rayleigh_hypothesis_needed :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (d l : ℝ) (S : Finset (Fin 2)),
      A.IsSymm ∧
      (∀ i, ∑ j, A i j = d) ∧
      ¬ ((d - l) * (S.card : ℝ) * ((2 : ℝ) - (S.card : ℝ)) ≤ (2 : ℝ) * cutSum A S) := by
  refine ⟨completeAdj 2, 1, -2, {0}, ?_, ?_, ?_⟩
  · ext i j; simp [completeAdj, eq_comm]
  · intro i
    fin_cases i <;> simp [completeAdj, Fin.sum_univ_two]
  · have hcut : cutSum (completeAdj 2) ({0} : Finset (Fin 2)) = 1 := by
      unfold cutSum
      have hc : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
      rw [hc]
      simp [completeAdj]
    rw [hcut]
    norm_num

end KBL.ExpanderMixingCutFloor
