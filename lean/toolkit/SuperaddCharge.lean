/-
Brick 2it. SuperaddCharge: superadditive charging over finite sums.
Created with AI assistance (pnp/2026-12-18-2216, Celestia).
If a cost F : ℕ → ℕ is superadditive (F a + F b ≤ F (a + b)), then charging each
part separately never exceeds charging the merged total: ∑ F (g i) ≤ F (∑ g i).
Shape used by gate-reuse / shared-resource price audits (charge once, not per route).
Break attempt: F superadditive does not imply F 0 = 0 over ℕ... it does: F 0 + F 0 ≤ F 0 forces F 0 = 0.
-/
import Mathlib

namespace SuperaddCharge

/-- A superadditive cost over ℕ. -/
def Superadd (F : ℕ → ℕ) : Prop := ∀ a b, F a + F b ≤ F (a + b)

theorem zero_of_superadd {F : ℕ → ℕ} (h : Superadd F) : F 0 = 0 := by
  have := h 0 0
  simp at this
  omega

/-- Superadditive charging over a finset: parts charged separately never exceed the merged charge. -/
theorem sum_le_of_superadd {ι : Type*} {F : ℕ → ℕ} (h : Superadd F)
    (s : Finset ι) (g : ι → ℕ) : ∑ i ∈ s, F (g i) ≤ F (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_of_superadd h]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (Nat.add_le_add_left ih _) (h _ _)

/-- Superadditive with F 0 = 0 implies monotone. -/
theorem monotone_of_superadd {F : ℕ → ℕ} (h : Superadd F) : Monotone F := by
  intro a b hab
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  exact le_trans (Nat.le_add_right _ _) (h a c)

/-- Capped form: superadditivity only below a cap C still charges sums that stay ≤ C. -/
theorem sum_le_of_superadd_below {ι : Type*} {F : ℕ → ℕ} {C : ℕ}
    (h : ∀ a b, a + b ≤ C → F a + F b ≤ F (a + b)) (h0 : F 0 = 0)
    (s : Finset ι) (g : ι → ℕ) (hs : ∑ i ∈ s, g i ≤ C) :
    ∑ i ∈ s, F (g i) ≤ F (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hs ⊢
    rw [Finset.sum_insert ha]
    exact le_trans (Nat.add_le_add_left (ih (by omega)) _) (h _ _ hs)

end SuperaddCharge
