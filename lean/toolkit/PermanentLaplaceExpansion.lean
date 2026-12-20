import Mathlib

/-!
# PermanentLaplaceExpansion (brick 2lj, pnp/2026-12-20-1752)

DMP / PDL frame:
- COUNT: the (n + 1)! permutations σ : Equiv.Perm (Fin (n + 1)) partitioned by the
  first-row image j = σ 0 : Fin (n + 1) into n + 1 disjoint fibres of size n!,
  each parameterized bijectively by τ : Equiv.Perm (Fin n) via Equiv.Perm.decomposeFin
  and reindexed by the complement-of-j permutation π_j : Equiv.Perm (Fin n).
- WHY-LINKS:
  1. (Equiv.Perm.decomposeFin : Equiv.Perm (Fin (n + 1)) ≃ Fin (n + 1) × Equiv.Perm (Fin n)
      bijects σ with (σ 0, τ), why: Mathlib Equiv.Perm.decomposeFin) — phase yes (1.0)
  2. (For each j, k ↦ (Equiv.swap 0 j (j.succAbove k)).pred is a permutation π_j on Fin n
      satisfying Equiv.swap 0 j (π_j k).succ = j.succAbove k, why: j.succAbove k ≠ j and
      Equiv.swap 0 j is an involution sending j ↦ 0) — phase yes (1.0)
  3. (Reindexing τ ↦ π_j * τ via Equiv.mulLeft π_j turns Equiv.swap 0 j (τ i).succ into
      j.succAbove (τ i), and Finset.mul_sum pulls A 0 j out) — phase yes (1.0)
  4. (Over ZMod 2, Matrix.det_transpose aligns row/col indices and every permutation sign ±1
      acts as identity since -x = x, giving perm = det; over ℤ this fails at n = 2) — phase yes (1.0)
- TICKS: Equiv.sum_comp -> Fintype.sum_prod_type -> Equiv.mulLeft π_j -> Fin.prod_univ_succ -> Finset.mul_sum.
- BREAK:
  - permanent_ne_det_int_2x2: for A = !![(1 : ℤ), 2; 3, 4], perm A = 10 whereas
    det A = -2, confirming that sign-free Laplace expansion diverges from determinant
    outside characteristic 2 while permanent_eq_det_zmod2 collapses them over ZMod 2.

Matches OpenGoat pnp 30p t0 row b695aa42e105 (piece 3 of 3 of Moonshot #9 A
TODA-MODULUS-AMPLIFICATION-RYSER-POLYA-LIPTON-PERMANENT-WALL, parent 54f2392fc3f1).
-/

namespace PermanentLaplaceExpansion

/-- First-row Laplace expansion of the permanent over any commutative ring
(OpenGoat pnp row b695aa42e105, exact statement). -/
theorem permanent_laplace_row0 :
    ∀ (R : Type) [CommRing R] (n : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R),
      (∑ σ : Equiv.Perm (Fin (n + 1)), ∏ i : Fin (n + 1), A i (σ i)) =
      ∑ j : Fin (n + 1), A 0 j * ∑ τ : Equiv.Perm (Fin n), ∏ i : Fin n, A i.succ (j.succAbove (τ i)) := by
  intro R _ n A
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hne : ∀ k : Fin n, Equiv.swap (0 : Fin (n + 1)) j (j.succAbove k) ≠ 0 := by
    intro k h0
    have h1 : j.succAbove k = j := by
      have := congrArg (Equiv.swap (0 : Fin (n + 1)) j) h0
      simp at this
    exact Fin.succAbove_ne j k h1
  let f : Fin n → Fin n := fun k => (Equiv.swap (0 : Fin (n + 1)) j (j.succAbove k)).pred (hne k)
  have hf_succ : ∀ k : Fin n, Equiv.swap (0 : Fin (n + 1)) j (f k).succ = j.succAbove k := by
    intro k
    dsimp only [f]
    rw [Fin.succ_pred]
    simp
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ h
    have h1 : j.succAbove k₁ = j.succAbove k₂ := by
      rw [← hf_succ k₁, ← hf_succ k₂, h]
    exact Fin.succAbove_right_injective h1
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  rw [← Equiv.sum_comp (Equiv.mulLeft π), Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Equiv.Perm.decomposeFin_symm_apply_succ]
  change A i.succ (Equiv.swap (0 : Fin (n + 1)) j (f (τ i)).succ) = A i.succ (j.succAbove (τ i))
  rw [hf_succ]

/-- The permanent is invariant under matrix transposition over any commutative ring. -/
theorem permanent_transpose (R : Type) [CommRing R] (n : ℕ)
    (A : Matrix (Fin n) (Fin n) R) :
    (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, A.transpose i (σ i)) =
    ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, A i (σ i) := by
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.transpose_apply, Equiv.inv_apply]
  rw [← Equiv.prod_comp σ (fun i => A (σ⁻¹ i) i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

/-- Over ZMod 2, the permanent equals the determinant (Moonshot #9 A char-2 collapse). -/
theorem permanent_eq_det_zmod2 (n : ℕ) (A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, A i (σ i)) = A.det := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.transpose_apply]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simp [h]
  · simp [h, CharTwo.neg_eq]

/-- Break test: over ℤ, the permanent (10) and determinant (-2) of !![1, 2; 3, 4]
disagree, witnessing that characteristic 2 is essential for permanent_eq_det_zmod2. -/
theorem permanent_ne_det_int_2x2 :
    let A : Matrix (Fin 2) (Fin 2) ℤ := !![1, 2; 3, 4]
    (∑ σ : Equiv.Perm (Fin 2), ∏ i : Fin 2, A i (σ i)) = 10 ∧ A.det = -2 := by
  constructor
  · decide
  · decide

end PermanentLaplaceExpansion
