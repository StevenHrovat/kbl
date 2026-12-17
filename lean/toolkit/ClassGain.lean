import Mathlib

/-
ClassGain: the (a, b, L) part of the 6f43f4c925c7 inequality, for a fixed price table f.
M0 = max weight with a = b = 0 over closed t; A = the same max over closed t containing row 12;
B = over closed t containing row 12 with column 11 in cols t (so B ≤ A ≤ M0).
L must cover M0, A + a and B + a + b. The start's own bonus is 0, a or a + b by class.
Result: L = M0, a = M0 - A, b = A - B is optimal for every class at once (council hunt/2026-12-17-1856).
-/
namespace ClassGain

/-- class "misses row 12": bonus 0 -/
theorem gain_miss (M0 A B a b L : Int) (hBA : B ≤ A) (hAM : A ≤ M0) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h0 : M0 ≤ L) (h1 : A + a ≤ L) (h2 : B + a + b ≤ L) :
    5*a + 4*b - 11*L ≤ (5*M0 - A - 4*B) - 11*M0 := by omega

/-- class "row 12 without column 11": bonus a -/
theorem gain_mid (M0 A B a b L : Int) (hBA : B ≤ A) (hAM : A ≤ M0) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h0 : M0 ≤ L) (h1 : A + a ≤ L) (h2 : B + a + b ≤ L) :
    5*a + 4*b - a - 11*L ≤ 4*(M0 - B) - 11*M0 := by omega

/-- class "row 12 and column 11": bonus a + b -/
theorem gain_both (M0 A B a b L : Int) (hBA : B ≤ A) (hAM : A ≤ M0) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h0 : M0 ≤ L) (h1 : A + a ≤ L) (h2 : B + a + b ≤ L) :
    5*a + 4*b - (a + b) - 11*L ≤ (4*M0 - A - 3*B) - 11*M0 := by omega

/-- the three bounds are met together at L = M0, a = M0 - A, b = A - B -/
theorem attained (M0 A B : Int) (hBA : B ≤ A) (hAM : A ≤ M0) :
    (0 : Int) ≤ M0 - A ∧ (0 : Int) ≤ A - B ∧ A + (M0 - A) ≤ M0 ∧ B + (M0 - A) + (A - B) ≤ M0 ∧
    5*(M0 - A) + 4*(A - B) - 11*M0 = (5*M0 - A - 4*B) - 11*M0 ∧
    5*(M0 - A) + 4*(A - B) - (M0 - A) - 11*M0 = 4*(M0 - B) - 11*M0 ∧
    5*(M0 - A) + 4*(A - B) - ((M0 - A) + (A - B)) - 11*M0 = (4*M0 - A - 3*B) - 11*M0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

end ClassGain
