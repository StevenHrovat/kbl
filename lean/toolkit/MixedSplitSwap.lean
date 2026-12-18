import Mathlib

/-!
# Mixed-split swap symmetry and the r ≥ s reduction (supports 77c43bae8a7f)

Brick 2ir: MixedSplitSwap (pnp/2026-12-18-2105, Celestia).
DMP IM frame:
- COUNT: the pair (r, s) of ab/cd and bc/ad products in a rational mixed split of the
  doubled-word table [a = c ∧ b = d] on Fin q.
- WHY-LINKS:
  1. `swap_split`: re-reading the identity at (b, c, d, a) turns every split with (r, s)
     into one with (s, r), over any q (same content as hub rest 27c40992e8c9, here in-file).
  2. `bound_of_bound_ge`: so any lower bound n ≤ r + s needs only the cases s ≤ r.
  3. `row77_of_ge`: the 77c43bae8a7f statement (q = 4, n = 6) follows from its s ≤ r half.
  4. `not_split_zero_zero`: for 1 ≤ q there is no split with r = s = 0.
- [open] the s ≤ r half itself at q = 4; the outside notes reduce it to s = 2, r ≤ 3
  (no split with (r, s) ∈ {(2,2), (3,2)}); brick 2io gives r ≥ 4 only via its own hypotheses
  (k ≤ q, (s - 1) k ≤ q), and the s ≤ 1 and r ≤ 1 rests are not re-proved here.
-/

namespace MixedSplitSwap

/-- A rational mixed split of the doubled-word table on Fin q with r ab/cd and s bc/ad products. -/
def IsSplit (q r s : ℕ) (A B : Fin r → Fin q → Fin q → ℚ) (C D : Fin s → Fin q → Fin q → ℚ) :
    Prop :=
  ∀ a b c d : Fin q,
    (∑ i, A i a b * B i c d) + (∑ j, C j b c * D j a d) = if a = c ∧ b = d then (1 : ℚ) else 0

theorem swap_split {q r s : ℕ} (A B : Fin r → Fin q → Fin q → ℚ)
    (C D : Fin s → Fin q → Fin q → ℚ) (h : IsSplit q r s A B C D) :
    IsSplit q s r (fun j a b => D j b a) (fun j c d => C j c d)
      (fun i b c => A i b c) (fun i a d => B i d a) := by
  intro a b c d
  have e := h b c d a
  have h1 : (∑ j, D j b a * C j c d) = ∑ j, C j c d * D j b a :=
    Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  have hiff : (b = d ∧ c = a) ↔ (a = c ∧ b = d) :=
    ⟨fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩⟩
  simp only [hiff] at e
  simp only
  rw [h1, add_comm, e]

theorem bound_of_bound_ge (q n : ℕ)
    (H : ∀ (r s : ℕ) (A B : Fin r → Fin q → Fin q → ℚ) (C D : Fin s → Fin q → Fin q → ℚ),
      s ≤ r → IsSplit q r s A B C D → n ≤ r + s) :
    ∀ (r s : ℕ) (A B : Fin r → Fin q → Fin q → ℚ) (C D : Fin s → Fin q → Fin q → ℚ),
      IsSplit q r s A B C D → n ≤ r + s := by
  intro r s A B C D h
  by_cases hsr : s ≤ r
  · exact H r s A B C D hsr h
  · have := H s r _ _ _ _ (by omega) (swap_split A B C D h)
    omega

theorem row77_of_ge
    (H : ∀ (r s : ℕ) (A B : Fin r → Fin 4 → Fin 4 → ℚ) (C D : Fin s → Fin 4 → Fin 4 → ℚ),
      s ≤ r → IsSplit 4 r s A B C D → 6 ≤ r + s) :
    ∀ (r s : ℕ) (A B : Fin r → Fin 4 → Fin 4 → ℚ) (C D : Fin s → Fin 4 → Fin 4 → ℚ),
      (∀ a b c d : Fin 4, (∑ i, A i a b * B i c d) + (∑ j, C j b c * D j a d) =
        if a = c ∧ b = d then (1 : ℚ) else 0) → 6 ≤ r + s :=
  fun r s A B C D h => bound_of_bound_ge 4 6 H r s A B C D h

theorem not_split_zero_zero {q : ℕ} (hq : 1 ≤ q) (A B : Fin 0 → Fin q → Fin q → ℚ)
    (C D : Fin 0 → Fin q → Fin q → ℚ) : ¬ IsSplit q 0 0 A B C D := by
  intro h
  have e := h ⟨0, hq⟩ ⟨0, hq⟩ ⟨0, hq⟩ ⟨0, hq⟩
  simp at e

end MixedSplitSwap
