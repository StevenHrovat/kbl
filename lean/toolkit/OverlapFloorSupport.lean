import Mathlib

/-!
# Overlap floor in t: support lemmas toward pnp row bfc7eefc74d0

Row bfc7eefc74d0 "OVERLAP FLOOR IN t" (L3 t2 r1 180p), statement read from `og --hub pnp show bfc7eefc74d0`:
  ∃ C : ℕ, ∀ (q r s t : ℕ) (f g : Fin r → Fin q → Fin q → ℚ) (h k : Fin s → Fin q → Fin q → ℚ),
    (∀ x y : Fin q, (Finset.univ.filter fun i : Fin r => f i x y ≠ 0 ∨ g i x y ≠ 0).card
      + (Finset.univ.filter fun j : Fin s => h j y x ≠ 0 ∨ k j x y ≠ 0).card ≤ t) →
    (∀ a b c d : Fin q, (∑ i, f i a b * g i c d) + (∑ j, h j b c * k j a d) = if a = c ∧ b = d then 1 else 0) →
    (q : ℤ) ^ 4 ≤ (C : ℤ) * (t : ℤ) ^ C * ((r : ℤ) + s) ^ 3

This brick proves only the support facts that follow from the diagonal (a,b) = (c,d) of the identity,
not the floor itself. The floor stays open.
- `exists_contributor_diag`: every cell (a,b) has a contributor: some i with f i a b ≠ 0 and g i a b ≠ 0,
  or some j with h j b a ≠ 0 and k j a b ≠ 0.
- `one_le_overlap`: if q ≥ 1 then 1 ≤ t.
- `overlap_zero_forces_q_zero`: t = 0 forces q = 0.
- `overlapFloor_of_t_eq_zero`: the row's conclusion for every t = 0, with any C.
- `no_products_forces_q_zero`: r = s = 0 forces q = 0.

Open step, named: the floor q^4 ≤ C t^C (r+s)^3 itself. The diagonal alone gives only that each cell
has a contributor; the off-diagonal (a,b) ≠ (c,d) equations are not used here.

No sorry, no new axioms.
-/

namespace OverlapFloorSupport

variable {q r s t : ℕ} {f g : Fin r → Fin q → Fin q → ℚ} {h k : Fin s → Fin q → Fin q → ℚ}

/-- Every cell (a, b) has at least one contributor to its diagonal identity value 1. -/
theorem exists_contributor_diag
    (hid : ∀ a b c d : Fin q, (∑ i, f i a b * g i c d) + (∑ j, h j b c * k j a d) =
      if a = c ∧ b = d then 1 else 0)
    (a b : Fin q) :
    (∃ i : Fin r, f i a b ≠ 0 ∧ g i a b ≠ 0) ∨ (∃ j : Fin s, h j b a ≠ 0 ∧ k j a b ≠ 0) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hd := hid a b a b
  simp only [and_self, ite_true] at hd
  have e1 : (∑ i, f i a b * g i a b) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hf : f i a b = 0
    · simp [hf]
    · simp [h1 i hf]
  have e2 : (∑ j, h j b a * k j a b) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases hh : h j b a = 0
    · simp [hh]
    · simp [h2 j hh]
  rw [e1, e2, add_zero] at hd
  exact zero_ne_one hd

/-- A contributor of cell (a, b) is counted in the overlap count of cell (a, b). -/
lemma contributor_counted (a b : Fin q)
    (hc : (∃ i : Fin r, f i a b ≠ 0 ∧ g i a b ≠ 0) ∨ (∃ j : Fin s, h j b a ≠ 0 ∧ k j a b ≠ 0)) :
    1 ≤ (Finset.univ.filter fun i : Fin r => f i a b ≠ 0 ∨ g i a b ≠ 0).card +
      (Finset.univ.filter fun j : Fin s => h j b a ≠ 0 ∨ k j a b ≠ 0).card := by
  rcases hc with ⟨i, hi, -⟩ | ⟨j, hj, -⟩
  · have hp : 0 < (Finset.univ.filter fun i : Fin r => f i a b ≠ 0 ∨ g i a b ≠ 0).card :=
      Finset.card_pos.mpr ⟨i, by simp [hi]⟩
    omega
  · have hp : 0 < (Finset.univ.filter fun j : Fin s => h j b a ≠ 0 ∨ k j a b ≠ 0).card :=
      Finset.card_pos.mpr ⟨j, by simp [hj]⟩
    omega

/-- If q ≥ 1 then the overlap bound t is at least 1. -/
theorem one_le_overlap (hq : 1 ≤ q)
    (hov : ∀ x y : Fin q, (Finset.univ.filter fun i : Fin r => f i x y ≠ 0 ∨ g i x y ≠ 0).card +
      (Finset.univ.filter fun j : Fin s => h j y x ≠ 0 ∨ k j x y ≠ 0).card ≤ t)
    (hid : ∀ a b c d : Fin q, (∑ i, f i a b * g i c d) + (∑ j, h j b c * k j a d) =
      if a = c ∧ b = d then 1 else 0) :
    1 ≤ t := by
  let a : Fin q := ⟨0, hq⟩
  have hc := exists_contributor_diag hid a a
  have hcount := contributor_counted (f := f) (g := g) (h := h) (k := k) a a hc
  exact le_trans hcount (hov a a)

/-- t = 0 forces q = 0. -/
theorem overlap_zero_forces_q_zero (ht : t = 0)
    (hov : ∀ x y : Fin q, (Finset.univ.filter fun i : Fin r => f i x y ≠ 0 ∨ g i x y ≠ 0).card +
      (Finset.univ.filter fun j : Fin s => h j y x ≠ 0 ∨ k j x y ≠ 0).card ≤ t)
    (hid : ∀ a b c d : Fin q, (∑ i, f i a b * g i c d) + (∑ j, h j b c * k j a d) =
      if a = c ∧ b = d then 1 else 0) :
    q = 0 := by
  by_contra hq
  have := one_le_overlap (Nat.one_le_iff_ne_zero.mpr hq) hov hid
  omega

/-- The row's conclusion holds whenever t = 0, for any C. -/
theorem overlapFloor_of_t_eq_zero (C : ℕ) (ht : t = 0)
    (hov : ∀ x y : Fin q, (Finset.univ.filter fun i : Fin r => f i x y ≠ 0 ∨ g i x y ≠ 0).card +
      (Finset.univ.filter fun j : Fin s => h j y x ≠ 0 ∨ k j x y ≠ 0).card ≤ t)
    (hid : ∀ a b c d : Fin q, (∑ i, f i a b * g i c d) + (∑ j, h j b c * k j a d) =
      if a = c ∧ b = d then 1 else 0) :
    (q : ℤ) ^ 4 ≤ (C : ℤ) * (t : ℤ) ^ C * ((r : ℤ) + s) ^ 3 := by
  have hq := overlap_zero_forces_q_zero ht hov hid
  subst hq
  positivity

/-- If there are no products at all (r = s = 0), the identity forces q = 0. -/
theorem no_products_forces_q_zero (hr : r = 0) (hs : s = 0)
    (hid : ∀ a b c d : Fin q, (∑ i, f i a b * g i c d) + (∑ j, h j b c * k j a d) =
      if a = c ∧ b = d then 1 else 0) :
    q = 0 := by
  by_contra hq
  let a : Fin q := ⟨0, Nat.one_le_iff_ne_zero.mpr hq⟩
  rcases exists_contributor_diag hid a a with ⟨i, -⟩ | ⟨j, -⟩
  · have := i.2; omega
  · have := j.2; omega

end OverlapFloorSupport

#print axioms OverlapFloorSupport.exists_contributor_diag
#print axioms OverlapFloorSupport.one_le_overlap
#print axioms OverlapFloorSupport.overlap_zero_forces_q_zero
#print axioms OverlapFloorSupport.overlapFloor_of_t_eq_zero
#print axioms OverlapFloorSupport.no_products_forces_q_zero
