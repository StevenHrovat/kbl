import Mathlib

/-!
# KBL Toolkit Brick 2nf: Hadamard-determinant / permanent-rank obstructions

Supports the permanent-vs-determinant Hadamard rank family on OpenGoat `pnp`
(question `4fa5e4a46e08`, open rows `fba8d5c042a6` [180p t2 L3, `R_ℚ(perm_5) ≥ 5`],
`4b71a43678c7` [60p L2 t0, `R_{F_5}(perm_5) ≥ 5` full-support], and
`5f6bfddee3bb` [30p L2 t0, `R_{F_5}(perm_5) ≥ 5` zero-entry cut]).

An `r`-term Hadamard-determinant identity of size `n` over a commutative ring `R`
is a family `A : Fin r → Fin n → Fin n → R` satisfying
`∀ σ : Equiv.Perm (Fin n), ∑ k, ∏ i, A k i (σ i) = (Equiv.Perm.sign σ : ℤ)`.

This brick establishes reusable, Mathlib-only structural invariants and
obstructions over arbitrary commutative rings / domains with `2 ≠ 0`:

1. Row and column torus-scaling invariance (`IsHadamardDet.rowScale`, `colScale`),
   term reindexing (`permTerms`), and sign-compensated row/column permutations
   (`permRows`, `permCols`).
2. Transposition-pair cancellation (`hadamardDet_swap_add`) and difference
   (`hadamardDet_swap_sub`) identities on every pair of rows and permutation.
3. The 3-column cross-ratio cocycle obstruction (`no_three_vanishing_2x2_perms`):
   in a domain with `2 ≠ 0`, no `2 × 3` full-support block can have all three
   `2 × 2` permanents vanish.
4. Zero-entry rank descent (`zero_entry_reduces_rank`, `zero_entry_any_reduces_rank`):
   any zero entry in an `(r+1)`-term identity at size `n+2` yields an `r`-term
   identity at size `n+1`.
5. Unconditional base bound (`no_one_term_hadamardDet`): no 1-term identity
   exists at size `n + 3` over any domain with `2 ≠ 0`.
6. Full-support corollary (`two_term_full_support`): every 2-term identity at
   size `n + 4` over a domain with `2 ≠ 0` has all entries nonzero.
7. Specializations to `ZMod 5` and `ℚ`, including the exact `Fin 4 → Fin 5 → Fin 5 → ZMod 5`
   zero-entry descent to `Fin 3 → Fin 4 → Fin 4 → ZMod 5`.

COUNT / WHY-LINKS / TICKS:
- COUNT: torus scaling, transposition-pair cancellation, cross-ratio cocycle,
  and zero-entry descent from `(r+1, n+2)` to `(r, n+1)`.
- WHY-LINKS: open rows `fba8d5c042a6`, `4b71a43678c7`, `5f6bfddee3bb` under
  `4fa5e4a46e08` all reduce along torus scaling, 2×2 permanent cancellation,
  and zero-entry derivative descent.
- TICKS: `IsHadamardDet`, `rowScale`, `colScale`, `negRow`, `permRows`,
  `permCols`, `permTerms`, `hadamardDet_swap_add`, `hadamardDet_swap_sub`,
  `no_three_vanishing_2x2_perms`, `zero_entry_reduces_rank`,
  `zero_entry_any_reduces_rank`, `one_term_entry_ne_zero`,
  `no_one_term_hadamardDet`, `two_term_full_support`, and `ZMod 5` / `ℚ` corollaries.
- BREAK FIRST: `2 ≠ 0` is required (over `ZMod 2`, `sign σ = 1` and `r = 1` works with all 1s).
- WHERE doubt sits: closing `r = 4, n = 5` over `ZMod 5` and `ℚ` itself remains
  open; this brick provides the verified algebraic descent and obstruction layer.

Created with AI assistance (pnp/2026-12-27-0502).
-/

namespace KBL.PermDetHadamardObs

open Finset

/-- An `r`-term Hadamard-determinant identity of size `n` over `R`. -/
def IsHadamardDet {R : Type*} [CommRing R] {r n : ℕ}
    (A : Fin r → Fin n → Fin n → R) : Prop :=
  ∀ σ : Equiv.Perm (Fin n),
    (∑ k : Fin r, ∏ i : Fin n, A k i (σ i)) = (((Equiv.Perm.sign σ : ℤ)) : R)

/-- Row torus-scaling invariance: multiplying row `i` of term `k` by `u k i`
    with `∏ i, u k i = 1` preserves `IsHadamardDet`. -/
theorem IsHadamardDet.rowScale {R : Type*} [CommRing R] {r n : ℕ}
    {A : Fin r → Fin n → Fin n → R} (hA : IsHadamardDet A)
    (u : Fin r → Fin n → R) (hu : ∀ k : Fin r, ∏ i : Fin n, u k i = 1) :
    IsHadamardDet (fun k i j => u k i * A k i j) := by
  intro σ
  have hterm : ∀ k : Fin r,
      (∏ i : Fin n, u k i * A k i (σ i)) = ∏ i : Fin n, A k i (σ i) := by
    intro k
    rw [Finset.prod_mul_distrib, hu k, one_mul]
  simp_rw [hterm]
  exact hA σ

/-- Column torus-scaling invariance: multiplying column `j` of term `k` by `v k j`
    with `∏ j, v k j = 1` preserves `IsHadamardDet`. -/
theorem IsHadamardDet.colScale {R : Type*} [CommRing R] {r n : ℕ}
    {A : Fin r → Fin n → Fin n → R} (hA : IsHadamardDet A)
    (v : Fin r → Fin n → R) (hv : ∀ k : Fin r, ∏ j : Fin n, v k j = 1) :
    IsHadamardDet (fun k i j => v k j * A k i j) := by
  intro σ
  have hterm : ∀ k : Fin r,
      (∏ i : Fin n, v k (σ i) * A k i (σ i)) = ∏ i : Fin n, A k i (σ i) := by
    intro k
    rw [Finset.prod_mul_distrib, Equiv.prod_comp σ (v k), hv k, one_mul]
  simp_rw [hterm]
  exact hA σ

/-- Negating one row flips the sign of every permutation product. -/
theorem IsHadamardDet.negRow {R : Type*} [CommRing R] {r n : ℕ}
    {A : Fin r → Fin n → Fin n → R} (hA : IsHadamardDet A) (p : Fin n) :
    ∀ σ : Equiv.Perm (Fin n),
      (∑ k : Fin r, ∏ i : Fin n, (if i = p then -A k i (σ i) else A k i (σ i))) =
        -(((Equiv.Perm.sign σ : ℤ)) : R) := by
  intro σ
  have hterm : ∀ k : Fin r,
      (∏ i : Fin n, (if i = p then -A k i (σ i) else A k i (σ i))) =
        -(∏ i : Fin n, A k i (σ i)) := by
    intro k
    have hmul :
        (∏ i : Fin n, (if i = p then -A k i (σ i) else A k i (σ i))) =
          (∏ i : Fin n, (if i = p then (-1 : R) else 1) * A k i (σ i)) := by
      refine Finset.prod_congr rfl ?_
      intro i _
      by_cases hi : i = p <;> simp [hi]
    rw [hmul, Finset.prod_mul_distrib]
    have hsign : (∏ i : Fin n, (if i = p then (-1 : R) else 1)) = -1 := by
      simp
    rw [hsign, neg_one_mul]
  simp_rw [hterm, Finset.sum_neg_distrib, hA σ]

/-- Permuting rows by `π` and multiplying row `i₀` by `sign π` preserves `IsHadamardDet`. -/
theorem IsHadamardDet.permRows {R : Type*} [CommRing R] {r n : ℕ}
    {A : Fin r → Fin n → Fin n → R} (hA : IsHadamardDet A)
    (π : Equiv.Perm (Fin n)) (i₀ : Fin n) :
    IsHadamardDet (fun k i j =>
      (if i = i₀ then ((Equiv.Perm.sign π : ℤ) : R) else 1) * A k (π i) j) := by
  intro σ
  have hterm : ∀ k : Fin r,
      (∏ i : Fin n,
        (if i = i₀ then ((Equiv.Perm.sign π : ℤ) : R) else 1) * A k (π i) (σ i)) =
        ((Equiv.Perm.sign π : ℤ) : R) * ∏ i : Fin n, A k i ((σ * π.symm) i) := by
    intro k
    rw [Finset.prod_mul_distrib]
    have hs : (∏ i : Fin n, (if i = i₀ then ((Equiv.Perm.sign π : ℤ) : R) else 1)) =
        ((Equiv.Perm.sign π : ℤ) : R) := by simp
    rw [hs]
    congr 1
    have hcomp : (∏ i : Fin n, A k (π i) (σ i)) =
        ∏ i : Fin n, A k (π (π.symm i)) (σ (π.symm i)) := by
      exact (Equiv.prod_comp π.symm (fun x => A k (π x) (σ x))).symm
    rw [hcomp]
    refine Finset.prod_congr rfl ?_
    intro i _
    simp [Equiv.Perm.mul_apply]
  simp_rw [hterm, ← Finset.mul_sum, hA (σ * π.symm)]
  rw [map_mul, show π.symm = π⁻¹ from rfl, map_inv]
  have hsq : ((Equiv.Perm.sign π : ℤ) : R) * ((Equiv.Perm.sign π : ℤ) : R) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  have hinv : (((Equiv.Perm.sign π)⁻¹ : ℤˣ) : ℤ) = (Equiv.Perm.sign π : ℤ) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  rw [Units.val_mul, Int.cast_mul, hinv]
  calc
    ((Equiv.Perm.sign π : ℤ) : R) *
        (((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign π : ℤ) : R))
      = (((Equiv.Perm.sign π : ℤ) : R) * ((Equiv.Perm.sign π : ℤ) : R)) *
          ((Equiv.Perm.sign σ : ℤ) : R) := by ring
    _ = ((Equiv.Perm.sign σ : ℤ) : R) := by rw [hsq, one_mul]

/-- Permuting columns by `τ` and multiplying row `i₀` by `sign τ` preserves `IsHadamardDet`. -/
theorem IsHadamardDet.permCols {R : Type*} [CommRing R] {r n : ℕ}
    {A : Fin r → Fin n → Fin n → R} (hA : IsHadamardDet A)
    (τ : Equiv.Perm (Fin n)) (i₀ : Fin n) :
    IsHadamardDet (fun k i j =>
      (if i = i₀ then ((Equiv.Perm.sign τ : ℤ) : R) else 1) * A k i (τ j)) := by
  intro σ
  have hterm : ∀ k : Fin r,
      (∏ i : Fin n,
        (if i = i₀ then ((Equiv.Perm.sign τ : ℤ) : R) else 1) * A k i (τ (σ i))) =
        ((Equiv.Perm.sign τ : ℤ) : R) * ∏ i : Fin n, A k i ((τ * σ) i) := by
    intro k
    rw [Finset.prod_mul_distrib]
    have hs : (∏ i : Fin n, (if i = i₀ then ((Equiv.Perm.sign τ : ℤ) : R) else 1)) =
        ((Equiv.Perm.sign τ : ℤ) : R) := by simp
    rw [hs]
    rfl
  simp_rw [hterm, ← Finset.mul_sum, hA (τ * σ)]
  rw [map_mul, Units.val_mul, Int.cast_mul]
  have hsq : ((Equiv.Perm.sign τ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  calc
    ((Equiv.Perm.sign τ : ℤ) : R) *
        (((Equiv.Perm.sign τ : ℤ) : R) * ((Equiv.Perm.sign σ : ℤ) : R))
      = (((Equiv.Perm.sign τ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R)) *
          ((Equiv.Perm.sign σ : ℤ) : R) := by ring
    _ = ((Equiv.Perm.sign σ : ℤ) : R) := by rw [hsq, one_mul]

/-- Reindexing terms by a permutation `ρ : Equiv.Perm (Fin r)` preserves `IsHadamardDet`. -/
theorem IsHadamardDet.permTerms {R : Type*} [CommRing R] {r n : ℕ}
    {A : Fin r → Fin n → Fin n → R} (hA : IsHadamardDet A)
    (ρ : Equiv.Perm (Fin r)) :
    IsHadamardDet (fun k => A (ρ k)) := by
  intro σ
  rw [Equiv.sum_comp ρ (fun k => ∏ i : Fin n, A k i (σ i))]
  exact hA σ

/-- Helper: factor out two distinct indices `i₁ ≠ i₂` from a product over `Fin n`. -/
private lemma prod_split_two {R : Type*} [CommRing R] {n : ℕ}
    (f : Fin n → R) {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂) :
    (∏ i : Fin n, f i) =
      f i₁ * f i₂ * ∏ i ∈ (Finset.univ.erase i₁).erase i₂, f i := by
  have h1 : (∏ i : Fin n, f i) = f i₁ * ∏ i ∈ Finset.univ.erase i₁, f i :=
    (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i₁)).symm
  have hmem2 : i₂ ∈ Finset.univ.erase i₁ :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩
  have h2 : (∏ i ∈ Finset.univ.erase i₁, f i) =
      f i₂ * ∏ i ∈ (Finset.univ.erase i₁).erase i₂, f i :=
    (Finset.mul_prod_erase (Finset.univ.erase i₁) f hmem2).symm
  rw [h1, h2, mul_assoc]

/-- Transposition-pair cancellation: for any two distinct rows `i₁ ≠ i₂` and any
    permutation `σ`, the sum over `k` of the `2 × 2` permanent times the
    complementary product vanishes. -/
theorem hadamardDet_swap_add {R : Type*} [CommRing R] {r n : ℕ}
    {A : Fin r → Fin n → Fin n → R} (hA : IsHadamardDet A)
    (σ : Equiv.Perm (Fin n)) {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂) :
    (∑ k : Fin r,
      (A k i₁ (σ i₁) * A k i₂ (σ i₂) + A k i₁ (σ i₂) * A k i₂ (σ i₁)) *
        ∏ i ∈ (Finset.univ.erase i₁).erase i₂, A k i (σ i)) = 0 := by
  set τ : Equiv.Perm (Fin n) := σ * Equiv.swap i₁ i₂
  have h1 := hA σ
  have h2 := hA τ
  have hsign : (((Equiv.Perm.sign τ : ℤ)) : R) = -(((Equiv.Perm.sign σ : ℤ)) : R) := by
    simp [τ, map_mul, Equiv.Perm.sign_swap hne]
  have hsum : (∑ k : Fin r, ((∏ i : Fin n, A k i (σ i)) + ∏ i : Fin n, A k i (τ i))) = 0 := by
    rw [Finset.sum_add_distrib, h1, h2, hsign, add_neg_cancel]
  rw [← hsum]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [prod_split_two (fun i => A k i (σ i)) hne, prod_split_two (fun i => A k i (τ i)) hne]
  have hτ1 : τ i₁ = σ i₂ := by simp [τ, Equiv.Perm.mul_apply]
  have hτ2 : τ i₂ = σ i₁ := by simp [τ, Equiv.Perm.mul_apply]
  have hrest :
      (∏ i ∈ (Finset.univ.erase i₁).erase i₂, A k i (τ i)) =
        ∏ i ∈ (Finset.univ.erase i₁).erase i₂, A k i (σ i) := by
    refine Finset.prod_congr rfl ?_
    intro i hi
    have hi2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
    have hi1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hi1 hi2]
  rw [hτ1, hτ2, hrest]
  ring

/-- Transposition-pair difference: for any two distinct rows `i₁ ≠ i₂` and any
    permutation `σ`, the sum over `k` of the `2 × 2` determinant times the
    complementary product equals `2 * sign σ`. -/
theorem hadamardDet_swap_sub {R : Type*} [CommRing R] {r n : ℕ}
    {A : Fin r → Fin n → Fin n → R} (hA : IsHadamardDet A)
    (σ : Equiv.Perm (Fin n)) {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂) :
    (∑ k : Fin r,
      (A k i₁ (σ i₁) * A k i₂ (σ i₂) - A k i₁ (σ i₂) * A k i₂ (σ i₁)) *
        ∏ i ∈ (Finset.univ.erase i₁).erase i₂, A k i (σ i)) =
      2 * (((Equiv.Perm.sign σ : ℤ)) : R) := by
  set τ : Equiv.Perm (Fin n) := σ * Equiv.swap i₁ i₂
  have h1 := hA σ
  have h2 := hA τ
  have hsign : (((Equiv.Perm.sign τ : ℤ)) : R) = -(((Equiv.Perm.sign σ : ℤ)) : R) := by
    simp [τ, map_mul, Equiv.Perm.sign_swap hne]
  have hdiff : (∑ k : Fin r, ((∏ i : Fin n, A k i (σ i)) - ∏ i : Fin n, A k i (τ i))) =
      2 * (((Equiv.Perm.sign σ : ℤ)) : R) := by
    rw [Finset.sum_sub_distrib, h1, h2, hsign]
    ring
  rw [← hdiff]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [prod_split_two (fun i => A k i (σ i)) hne, prod_split_two (fun i => A k i (τ i)) hne]
  have hτ1 : τ i₁ = σ i₂ := by simp [τ, Equiv.Perm.mul_apply]
  have hτ2 : τ i₂ = σ i₁ := by simp [τ, Equiv.Perm.mul_apply]
  have hrest :
      (∏ i ∈ (Finset.univ.erase i₁).erase i₂, A k i (τ i)) =
        ∏ i ∈ (Finset.univ.erase i₁).erase i₂, A k i (σ i) := by
    refine Finset.prod_congr rfl ?_
    intro i hi
    have hi2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
    have hi1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hi1 hi2]
  rw [hτ1, hτ2, hrest]
  ring

/-- Cross-ratio cocycle obstruction: over any domain with `2 ≠ 0`, no `2 × 3`
    matrix with all six entries nonzero can have all three `2 × 2` permanents vanish. -/
theorem no_three_vanishing_2x2_perms {R : Type*} [CommRing R] [IsDomain R]
    (h2 : (2 : R) ≠ 0) {a1 a2 a3 b1 b2 b3 : R}
    (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0) (ha3 : a3 ≠ 0)
    (hb1 : b1 ≠ 0) (hb2 : b2 ≠ 0) (hb3 : b3 ≠ 0)
    (h12 : a1 * b2 + a2 * b1 = 0)
    (h23 : a2 * b3 + a3 * b2 = 0)
    (h13 : a1 * b3 + a3 * b1 = 0) : False := by
  have e12 : a1 * b2 = -(a2 * b1) := eq_neg_of_add_eq_zero_left h12
  have e23 : a2 * b3 = -(a3 * b2) := eq_neg_of_add_eq_zero_left h23
  have e13 : a3 * b1 = -(a1 * b3) := eq_neg_of_add_eq_zero_right h13
  have hzero : 2 * (a1 * a2 * a3 * b1 * b2 * b3) = 0 := by
    have hprod : (a1 * b2) * (a2 * b3) * (a3 * b1) =
        (-(a2 * b1)) * (-(a3 * b2)) * (-(a1 * b3)) := by
      rw [e12, e23, e13]
    calc
      2 * (a1 * a2 * a3 * b1 * b2 * b3)
        = (a1 * b2) * (a2 * b3) * (a3 * b1) -
            ((-(a2 * b1)) * (-(a3 * b2)) * (-(a1 * b3))) := by ring
      _ = 0 := sub_eq_zero.mpr hprod
  have hne : 2 * (a1 * a2 * a3 * b1 * b2 * b3) ≠ 0 := by
    refine mul_ne_zero h2 ?_
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha1 ha2) ha3) hb1) hb2) hb3
  exact hne hzero

/-- Equivalence between `Fin (n + 1)` and nonzero elements of `Fin (n + 2)`. -/
private def succEquiv (n : ℕ) : Fin (n + 1) ≃ {x : Fin (n + 2) // x ≠ 0} where
  toFun i := ⟨i.succ, Fin.succ_ne_zero i⟩
  invFun x := x.1.pred x.2
  left_inv i := Fin.pred_succ i
  right_inv x := Subtype.ext (Fin.succ_pred x.1 x.2)

/-- Lift a permutation on `Fin (n + 1)` to `Fin (n + 2)` fixing `0`. -/
private def liftPerm0 {n : ℕ} (τ : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin (n + 2)) :=
  Equiv.Perm.extendDomain τ (succEquiv n)

private lemma liftPerm0_zero {n : ℕ} (τ : Equiv.Perm (Fin (n + 1))) :
    liftPerm0 τ 0 = 0 := by
  unfold liftPerm0
  exact Equiv.Perm.extendDomain_apply_not_subtype τ (succEquiv n) (by simp)

private lemma liftPerm0_succ {n : ℕ} (τ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    liftPerm0 τ i.succ = (τ i).succ := by
  unfold liftPerm0
  exact Equiv.Perm.extendDomain_apply_image τ (succEquiv n) i

private lemma liftPerm0_sign {n : ℕ} (τ : Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm.sign (liftPerm0 τ) = Equiv.Perm.sign τ := by
  unfold liftPerm0
  exact Equiv.Perm.sign_extendDomain τ (succEquiv n)

/-- Zero-entry rank descent at `(0, 0, 0)`: if `A 0 0 0 = 0` in an `(r+1)`-term
    identity of size `n+2`, then restricting to permutations fixing `0` produces
    an `r`-term identity of size `n+1`. -/
theorem zero_entry_reduces_rank {R : Type*} [CommRing R] {r n : ℕ}
    {A : Fin (r + 1) → Fin (n + 2) → Fin (n + 2) → R}
    (hA : IsHadamardDet A) (h0 : A 0 0 0 = 0) :
    IsHadamardDet (fun (k : Fin r) (i j : Fin (n + 1)) =>
      (if i = 0 then A k.succ 0 0 else 1) * A k.succ i.succ j.succ) := by
  intro τ
  have hlift := hA (liftPerm0 τ)
  rw [liftPerm0_sign] at hlift
  rw [Fin.sum_univ_succ] at hlift
  have hterm0 : (∏ i : Fin (n + 2), A 0 i (liftPerm0 τ i)) = 0 := by
    rw [Fin.prod_univ_succ, liftPerm0_zero, h0, zero_mul]
  rw [hterm0, zero_add] at hlift
  rw [← hlift]
  refine Finset.sum_congr rfl ?_
  intro k _
  symm
  rw [Fin.prod_univ_succ, liftPerm0_zero]
  symm
  rw [Finset.prod_mul_distrib]
  have hs : (∏ i : Fin (n + 1), (if i = 0 then A k.succ 0 0 else 1)) = A k.succ 0 0 := by simp
  rw [hs]
  simp_rw [liftPerm0_succ]

/-- Zero-entry rank descent at ANY entry `(k₀, p, q)`: if `A k₀ p q = 0` in an
    `(r+1)`-term identity of size `n+2`, there exists an `r`-term identity of
    size `n+1`. -/
theorem zero_entry_any_reduces_rank {R : Type*} [CommRing R] {r n : ℕ}
    {A : Fin (r + 1) → Fin (n + 2) → Fin (n + 2) → R}
    (hA : IsHadamardDet A) (k₀ : Fin (r + 1)) (p q : Fin (n + 2))
    (hz : A k₀ p q = 0) :
    ∃ B : Fin r → Fin (n + 1) → Fin (n + 1) → R, IsHadamardDet B := by
  let A1 := fun k => A (Equiv.swap 0 k₀ k)
  have hA1 : IsHadamardDet A1 := hA.permTerms (Equiv.swap 0 k₀)
  let A2 := fun k i j =>
    (if i = 0 then ((Equiv.Perm.sign (Equiv.swap 0 p) : ℤ) : R) else 1) *
      A1 k (Equiv.swap 0 p i) j
  have hA2 : IsHadamardDet A2 := hA1.permRows (Equiv.swap 0 p) 0
  let A3 := fun k i j =>
    (if i = 0 then ((Equiv.Perm.sign (Equiv.swap 0 q) : ℤ) : R) else 1) *
      A2 k i (Equiv.swap 0 q j)
  have hA3 : IsHadamardDet A3 := hA2.permCols (Equiv.swap 0 q) 0
  have hA3_zero : A3 0 0 0 = 0 := by
    simp [A3, A2, A1, hz]
  exact ⟨_, zero_entry_reduces_rank hA3 hA3_zero⟩

/-- Helper: in any domain, `((sign σ : ℤ) : R) ≠ 0`. -/
private lemma sign_cast_ne_zero {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) : (((Equiv.Perm.sign σ : ℤ)) : R) ≠ 0 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simp [h]
  · simp [h]

/-- In any 1-term Hadamard-determinant identity over a domain, every entry is nonzero. -/
theorem one_term_entry_ne_zero {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    {A : Fin 1 → Fin n → Fin n → R} (hA : IsHadamardDet A) (i j : Fin n) :
    A 0 i j ≠ 0 := by
  intro hz
  have h := hA (Equiv.swap i j)
  rw [Fin.sum_univ_one] at h
  have hprod : (∏ m : Fin n, A 0 m (Equiv.swap i j m)) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [hz]
  rw [hprod] at h
  exact sign_cast_ne_zero (R := R) (Equiv.swap i j) h.symm

/-- Unconditional base bound: over any domain with `2 ≠ 0`, no 1-term
    Hadamard-determinant identity exists at size `n + 3`. -/
theorem no_one_term_hadamardDet {R : Type*} [CommRing R] [IsDomain R]
    (h2 : (2 : R) ≠ 0) (n : ℕ) :
    ¬ ∃ A : Fin 1 → Fin (n + 3) → Fin (n + 3) → R, IsHadamardDet A := by
  rintro ⟨A, hA⟩
  let i0 : Fin (n + 3) := ⟨0, by omega⟩
  let i1 : Fin (n + 3) := ⟨1, by omega⟩
  let i2 : Fin (n + 3) := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have hv := congrArg Fin.val h; simp [i0, i1] at hv
  have h02 : i0 ≠ i2 := by intro h; have hv := congrArg Fin.val h; simp [i0, i2] at hv
  have h12 : i1 ≠ i2 := by intro h; have hv := congrArg Fin.val h; simp [i1, i2] at hv
  have hnz : ∀ i j : Fin (n + 3), A 0 i j ≠ 0 := one_term_entry_ne_zero hA
  have hperm_zero : ∀ (σ : Equiv.Perm (Fin (n + 3))),
      A 0 i0 (σ i0) * A 0 i1 (σ i1) + A 0 i0 (σ i1) * A 0 i1 (σ i0) = 0 := by
    intro σ
    have hsw := hadamardDet_swap_add hA σ h01
    rw [Fin.sum_univ_one] at hsw
    have hrest : (∏ i ∈ (Finset.univ.erase i0).erase i1, A 0 i (σ i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => hnz i (σ i))
    exact (mul_eq_zero.mp hsw).resolve_right hrest
  -- Pair (i0, i1) via σ = 1
  have p01 : A 0 i0 i0 * A 0 i1 i1 + A 0 i0 i1 * A 0 i1 i0 = 0 := by
    simpa using hperm_zero 1
  -- Pair (i1, i2) via σ = swap i0 i1 * swap i1 i2 (sends i0 ↦ i1, i1 ↦ i2)
  have p12 : A 0 i0 i1 * A 0 i1 i2 + A 0 i0 i2 * A 0 i1 i1 = 0 := by
    have h' := hperm_zero (Equiv.swap i0 i1 * Equiv.swap i1 i2)
    have h'0 : (Equiv.swap i0 i1 * Equiv.swap i1 i2) i0 = i1 := by
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h01 h02]
    have h'1 : (Equiv.swap i0 i1 * Equiv.swap i1 i2) i1 = i2 := by
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
    simpa [h'0, h'1] using h'
  -- Pair (i0, i2) via σ = swap i1 i2 (sends i0 ↦ i0, i1 ↦ i2)
  have p02 : A 0 i0 i0 * A 0 i1 i2 + A 0 i0 i2 * A 0 i1 i0 = 0 := by
    have h' := hperm_zero (Equiv.swap i1 i2)
    have h'0 : Equiv.swap i1 i2 i0 = i0 :=
      Equiv.swap_apply_of_ne_of_ne h01 h02
    have h'1 : Equiv.swap i1 i2 i1 = i2 := Equiv.swap_apply_left i1 i2
    simpa [h'0, h'1] using h'
  exact no_three_vanishing_2x2_perms h2
    (hnz i0 i0) (hnz i0 i1) (hnz i0 i2)
    (hnz i1 i0) (hnz i1 i1) (hnz i1 i2)
    p01 p12 p02

/-- Full-support forced at `r = 2, n ≥ 4`: over any domain with `2 ≠ 0`,
    every entry of a 2-term Hadamard-determinant identity of size `n + 4` is nonzero. -/
theorem two_term_full_support {R : Type*} [CommRing R] [IsDomain R]
    (h2 : (2 : R) ≠ 0) {n : ℕ}
    {A : Fin 2 → Fin (n + 4) → Fin (n + 4) → R} (hA : IsHadamardDet A)
    (k : Fin 2) (p q : Fin (n + 4)) : A k p q ≠ 0 := by
  intro hz
  exact no_one_term_hadamardDet h2 n (zero_entry_any_reduces_rank hA k p q hz)

/-- Concrete `ZMod 5` specialization: `(2 : ZMod 5) ≠ 0`. -/
lemma two_ne_zero_zmod5 : (2 : ZMod 5) ≠ 0 := by decide

/-- Concrete `ZMod 5` base bound: no 1-term identity at size `n + 3`. -/
theorem no_one_term_zmod5 (n : ℕ) :
    ¬ ∃ A : Fin 1 → Fin (n + 3) → Fin (n + 3) → ZMod 5, IsHadamardDet A := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact no_one_term_hadamardDet two_ne_zero_zmod5 n

/-- Concrete `ℚ` base bound: no 1-term identity at size `n + 3`. -/
theorem no_one_term_rat (n : ℕ) :
    ¬ ∃ A : Fin 1 → Fin (n + 3) → Fin (n + 3) → ℚ, IsHadamardDet A :=
  no_one_term_hadamardDet (by norm_num) n

/-- Concrete `ZMod 5` full-support theorem at `r = 2, n + 4`. -/
theorem two_term_full_support_zmod5 {n : ℕ}
    {A : Fin 2 → Fin (n + 4) → Fin (n + 4) → ZMod 5} (hA : IsHadamardDet A)
    (k : Fin 2) (p q : Fin (n + 4)) : A k p q ≠ 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact two_term_full_support two_ne_zero_zmod5 hA k p q

/-- Concrete `ℚ` full-support theorem at `r = 2, n + 4`. -/
theorem two_term_full_support_rat {n : ℕ}
    {A : Fin 2 → Fin (n + 4) → Fin (n + 4) → ℚ} (hA : IsHadamardDet A)
    (k : Fin 2) (p q : Fin (n + 4)) : A k p q ≠ 0 :=
  two_term_full_support (by norm_num) hA k p q

/-- Exact `ZMod 5` size-5 zero-entry descent matching hub row `5f6bfddee3bb`:
    any 4-term identity on `Fin 5` with `A 0 0 0 = 0` yields a 3-term identity
    on `Fin 4` over `ZMod 5`. -/
theorem zmod5_zero_entry_5_to_4
    {A : Fin 4 → Fin 5 → Fin 5 → ZMod 5}
    (hA : ∀ σ : Equiv.Perm (Fin 5),
      (∑ k : Fin 4, ∏ i : Fin 5, A k i (σ i)) = (((Equiv.Perm.sign σ : ℤ)) : ZMod 5))
    (h0 : A 0 0 0 = 0) :
    ∃ B : Fin 3 → Fin 4 → Fin 4 → ZMod 5, IsHadamardDet B :=
  ⟨_, zero_entry_reduces_rank hA h0⟩

end KBL.PermDetHadamardObs
