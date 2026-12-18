import Mathlib

namespace MRRWCD

open Finset

variable {R : ℕ}

abbrev V (R : ℕ) := Fin R → ZMod 2

/-- the ±1 character sign of a ZMod 2 element -/
def sgn (b : ZMod 2) : ℤ := if b = 0 then 1 else -1

/-- dot product over ZMod 2 -/
def dot (a x : V R) : ZMod 2 := ∑ i, a i * x i

/-- the character χ_a(x) = (-1)^{⟨a,x⟩} -/
def chi (a x : V R) : ℤ := sgn (dot a x)

/-- Hamming weight -/
def wt (x : V R) : ℕ := (univ.filter (fun i => x i ≠ 0)).card

lemma sgn_add (b c : ZMod 2) : sgn (b + c) = sgn b * sgn c := by revert b c; decide
lemma sgn_mul_self (b : ZMod 2) : sgn b * sgn b = 1 := by revert b; decide
lemma sgn_zero : sgn (0 : ZMod 2) = 1 := by decide

lemma dot_add_right (a x y : V R) : dot a (x + y) = dot a x + dot a y := by
  simp [dot, mul_add, Finset.sum_add_distrib]

lemma dot_comm (a x : V R) : dot a x = dot x a := by
  simp [dot, mul_comm]

lemma dot_add_left (a b x : V R) : dot (a + b) x = dot a x + dot b x := by
  simp [dot, add_mul, Finset.sum_add_distrib]

lemma chi_add_right (a x y : V R) : chi a (x + y) = chi a x * chi a y := by
  simp [chi, dot_add_right, sgn_add]

lemma chi_add_left (a b x : V R) : chi (a + b) x = chi a x * chi b x := by
  simp [chi, dot_add_left, sgn_add]

lemma chi_comm (a x : V R) : chi a x = chi x a := by
  simp [chi, dot_comm]

lemma chi_mul_self (a x : V R) : chi a x * chi a x = 1 := sgn_mul_self _

lemma chi_zero_left (x : V R) : chi 0 x = 1 := by
  simp [chi, dot, sgn_zero]

lemma chi_zero_right (a : V R) : chi a 0 = 1 := by
  rw [chi_comm, chi_zero_left]

/-- translation invariance of the sum over the group -/
lemma sum_shift (f : V R → ℤ) (y : V R) : ∑ x, f (x + y) = ∑ x, f x :=
  Fintype.sum_equiv (Equiv.addRight y) _ _ (fun _ => rfl)

/-- coordinate decomposition of the character -/
lemma chi_prod (a x : V R) : chi a x = ∏ i, sgn (a i * x i) := by
  simp only [chi, dot]
  induction (univ : Finset (Fin R)) using Finset.induction_on with
  | empty => simp [sgn_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, sgn_add, ih]

/-- single coordinate sum -/
lemma sum_sgn_mul (b : ZMod 2) : ∑ c : ZMod 2, sgn (b * c) = if b = 0 then 2 else 0 := by
  revert b; decide

lemma sum_chi (a : V R) : ∑ x : V R, chi a x = if a = 0 then 2 ^ R else 0 := by
  simp only [chi_prod]
  rw [← Fintype.prod_sum (fun i (c : ZMod 2) => sgn (a i * c))]
  simp only [sum_sgn_mul]
  by_cases ha : a = 0
  · subst ha; simp
  · rw [if_neg ha]
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra h
      push_neg at h
      exact ha (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

lemma sum_chi_add (a b : V R) : ∑ x : V R, chi a x * chi b x = if a = b then 2 ^ R else 0 := by
  have h : ∀ x, chi a x * chi b x = chi (a + b) x := fun x => (chi_add_left a b x).symm
  simp only [h, sum_chi]
  have : a + b = 0 ↔ a = b := by
    constructor
    · intro hab
      have := congrArg (· + b) hab
      simp only [add_assoc, zero_add] at this
      rw [← this]
      have hb : b + b = 0 := by
        funext i; exact (by decide : ∀ z : ZMod 2, z + z = 0) _
      rw [hb, add_zero]
    · intro hab; subst hab
      funext i; exact (by decide : ∀ z : ZMod 2, z + z = 0) _
  simp [this]


/-- the sphere of radius k -/
def sph (R k : ℕ) : Finset (V R) := univ.filter (fun a => wt a = k)

/-- Krawtchouk value as a character sum over a sphere -/
def K (R k : ℕ) (x : V R) : ℤ := ∑ a ∈ sph R k, chi a x

open Polynomial

lemma genfun (x : V R) :
    ∑ a : V R, C (chi a x) * (X : ℤ[X]) ^ (wt a) =
      (1 - X) ^ (wt x) * (1 + X) ^ (R - wt x) := by
  have h1 : ∀ a : V R, C (chi a x) * (X : ℤ[X]) ^ (wt a) =
      ∏ i, (if a i ≠ 0 then C (sgn (x i)) * X else 1) := by
    intro a
    rw [chi_prod, Finset.prod_congr rfl (fun i _ => by rw [mul_comm (a i) (x i)] : ∀ i ∈ univ,
      sgn (a i * x i) = sgn (x i * a i))]
    rw [map_prod, wt, ← Finset.prod_const, Finset.prod_filter, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : a i ≠ 0
    · have h1 : a i = 1 := ((by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ h)
      simp [h, h1]
    · have h1 : a i = 0 := not_not.mp h
      simp [h1, sgn_zero]
  simp only [h1]
  rw [← Fintype.prod_sum (fun (i : Fin R) (b : ZMod 2) => if b ≠ 0 then C (sgn (x i)) * X else 1)]
  have h2 : ∀ i : Fin R, (∑ b : ZMod 2, if b ≠ 0 then C (sgn (x i)) * X else 1) =
      if x i ≠ 0 then 1 - X else 1 + X := by
    intro i
    rw [show (univ : Finset (ZMod 2)) = {0, 1} from by decide]
    rw [Finset.sum_pair (by decide)]
    by_cases h : x i ≠ 0
    · have : x i = 1 := ((by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ h)
      simp [this, sgn]; ring
    · have : x i = 0 := not_not.mp h
      simp [this, sgn]
  simp only [h2]
  rw [Finset.prod_ite]
  simp only [Finset.prod_const]
  have hc : (univ.filter (fun i : Fin R => ¬ x i ≠ 0)).card = R - wt x := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin R))) (fun i => x i ≠ 0)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    rw [wt]; omega
  rw [hc]
  rfl

lemma one_sub_X_pow (n : ℕ) :
    (1 - X : ℤ[X]) ^ n = ∑ j ∈ range (n + 1), C (((-1 : ℤ) ^ j) * (Nat.choose n j : ℤ)) * X ^ j := by
  rw [sub_eq_add_neg, add_comm, add_pow]
  apply Finset.sum_congr rfl
  intro j _
  have hneg : (-X : ℤ[X]) ^ j = C ((-1 : ℤ) ^ j) * X ^ j := by
    rw [neg_pow, map_pow]; simp
  rw [hneg, one_pow, map_mul, map_natCast]
  simp only [mul_one]
  ring

lemma one_add_X_pow (n : ℕ) :
    (1 + X : ℤ[X]) ^ n = ∑ j ∈ range (n + 1), C ((Nat.choose n j : ℤ)) * X ^ j := by
  rw [add_comm, add_pow]
  apply Finset.sum_congr rfl
  intro j _
  rw [one_pow, map_natCast]
  simp only [mul_one]
  ring

lemma coeff_rhs (x : V R) (k : ℕ) :
    ((1 - X) ^ (wt x) * (1 + X) ^ (R - wt x) : ℤ[X]).coeff k =
      ∑ j ∈ range (k + 1), ((-1 : ℤ) ^ j) * (Nat.choose (wt x) j : ℤ) *
        (Nat.choose (R - wt x) (k - j) : ℤ) := by
  rw [one_sub_X_pow, one_add_X_pow, Finset.sum_mul_sum, finsetSum_coeff]
  -- coefficient of the product = antidiagonal sum
  have hterm : ∀ a b : ℕ,
      (C (((-1 : ℤ) ^ a) * (Nat.choose (wt x) a : ℤ)) * X ^ a *
        (C ((Nat.choose (R - wt x) b : ℤ)) * X ^ b)).coeff k =
      if a + b = k then ((-1 : ℤ) ^ a) * (Nat.choose (wt x) a : ℤ) *
        (Nat.choose (R - wt x) b : ℤ) else 0 := by
    intro a b
    rw [mul_mul_mul_comm, ← pow_add, ← map_mul, coeff_C_mul_X_pow]
    by_cases h : a + b = k
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (Ne.symm h), if_neg h]
  simp_rw [finsetSum_coeff, hterm]
  have hpairs : ∀ a b : ℕ, (if a + b = k then ((-1 : ℤ) ^ a) * (Nat.choose (wt x) a : ℤ) *
        (Nat.choose (R - wt x) b : ℤ) else 0) =
      if b = k - a then (if a ≤ k then ((-1 : ℤ) ^ a) * (Nat.choose (wt x) a : ℤ) *
        (Nat.choose (R - wt x) b : ℤ) else 0) else 0 := by
    intro a b
    by_cases h : a ≤ k
    · by_cases h2 : b = k - a
      · subst h2; simp [h]
      · have : a + b ≠ k := by omega
        simp [h, h2, this]
    · have : a + b ≠ k := by omega
      have : b ≠ k - a ∨ True := Or.inr trivial
      simp [h, ‹a + b ≠ k›]
  simp_rw [hpairs]
  have hinner : ∀ a : ℕ, (∑ b ∈ range (R - wt x + 1),
      if b = k - a then (if a ≤ k then ((-1 : ℤ) ^ a) * (Nat.choose (wt x) a : ℤ) *
        (Nat.choose (R - wt x) b : ℤ) else 0) else 0) =
      if a ≤ k then ((-1 : ℤ) ^ a) * (Nat.choose (wt x) a : ℤ) *
        (Nat.choose (R - wt x) (k - a) : ℤ) else 0 := by
    intro a
    rw [Finset.sum_ite_eq']
    by_cases h : a ≤ k
    · by_cases hr : k - a ∈ range (R - wt x + 1)
      · simp [h, hr]
      · simp only [Finset.mem_range, not_lt] at hr
        have hc : Nat.choose (R - wt x) (k - a) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [h, hc]
    · simp [h]
  simp_rw [hinner]
  symm
  rcases le_or_gt (wt x) k with hwk | hkw
  · have hs : range (wt x + 1) ⊆ range (k + 1) := Finset.range_mono (by omega)
    rw [← Finset.sum_subset hs]
    · apply Finset.sum_congr rfl
      intro j hj
      simp only [Finset.mem_range] at hj
      rw [if_pos (by omega)]
    · intro j hj hnj
      simp only [Finset.mem_range] at hj
      simp only [Finset.mem_range, not_lt] at hnj
      have hc : Nat.choose (wt x) j = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hc]
  · have hs : range (k + 1) ⊆ range (wt x + 1) := Finset.range_mono (by omega)
    rw [← Finset.sum_subset hs]
    · apply Finset.sum_congr rfl
      intro j hj
      simp only [Finset.mem_range] at hj
      rw [if_pos (by omega)]
    · intro j hj hnj
      simp only [Finset.mem_range, not_lt] at hnj
      rw [if_neg (by omega)]

/-- Krawtchouk coefficient formula: the sphere character sum is the binomial Krawtchouk value. -/
lemma K_eq (R k : ℕ) (x : V R) :
    K R k x = ∑ j ∈ range (k + 1), ((-1 : ℤ) ^ j) * (Nat.choose (wt x) j : ℤ) *
      (Nat.choose (R - wt x) (k - j) : ℤ) := by
  rw [← coeff_rhs, ← genfun]
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  rw [K, sph, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : wt a = k
  · simp [h]
  · simp [h, Ne.symm h]

end MRRWCD
