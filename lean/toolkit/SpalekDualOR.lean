import Mathlib

/-!
# SpalekDualOR (KBL toolkit brick 2kf)

General finite-difference orthogonality for symmetric dual polynomials on `{±1}^n`
and the key exact algebraic lemmas of Robert Špalek, "A Dual Polynomial for OR"
(arXiv:0803.4516, 2008), motivated by OpenGoat `pnp` tier-1 compute task `5bd51cecac37`.

Main results:
1. `finite_diff_poly_zero`: For any `n : ℕ` and `p : ℚ[X]` with `p = 0 ∨ p.natDegree < n`,
   `∑ w ∈ Finset.range (n + 1), (-1 : ℚ)^w * (Nat.choose n w : ℚ) * p.eval (w : ℚ) = 0`.
2. `dual_poly_orthogonal`: Multiplying a symmetric polynomial `P` of degree `≤ n - d - 1`
   by parity `(-1)^w` yields a dual polynomial `Q(w) = (-1)^w P(w)` orthogonal to every
   polynomial `f` of degree `≤ d` (i.e. pure high degree `≥ d + 1`).
3. `dual_poly_or_inner`: When `P.natDegree < n` (`n ≥ 1`), the inner product of
   `Q(w) = (-1)^w P(w)` with `OR` (`OR(0) = 1`, `OR(w) = -1` for `w ≥ 1`) equals `2 * P.eval 0`.
4. `spalek_lemma4`: Špalek Lemma 4: `m!^2 ≤ (m + k)! * (m - k)!` for `k ≤ m`.
5. `spalek_sq_sub_two_lower`: `k^2 ≤ 2 * |k^2 - 2|` for all integers `k ≥ 1`.
6. `spalek_support_has_odd_squares`: Witnessing that Špalek's support `S = {i^2 : i ≤ 32} ∪ {2}`
   at `n = 1024` contains odd layers `1, 9, 25, 961`.
-/

namespace SpalekDualOR

open Polynomial BigOperators

/-- Forward difference operator on `ℚ[X]`: `(Δ p)(X) = p(X + 1) - p(X)`. -/
noncomputable def fwdDiff (p : ℚ[X]) : ℚ[X] :=
  p.comp (X + 1) - p

lemma fwdDiff_eval (p : ℚ[X]) (x : ℚ) :
    (fwdDiff p).eval x = p.eval (x + 1) - p.eval x := by
  simp [fwdDiff]

lemma fwdDiff_zero : fwdDiff 0 = 0 := by
  simp [fwdDiff]

lemma fwdDiff_C (c : ℚ) : fwdDiff (C c) = 0 := by
  simp [fwdDiff]

lemma fwdDiff_natDegree_lt {p : ℚ[X]} (hp : 0 < p.natDegree) :
    (fwdDiff p).natDegree < p.natDegree := by
  have hne : p ≠ 0 := by
    intro h; subst h; simp at hp
  set d := p.natDegree
  have hd_pos : 0 < d := hp
  have hX1 : (X + 1 : ℚ[X]) = X + C 1 := by simp
  have hX1_deg : (X + 1 : ℚ[X]).natDegree = 1 := by
    rw [hX1, natDegree_X_add_C]
  have hX1_lc : (X + 1 : ℚ[X]).leadingCoeff = 1 := by
    rw [hX1, leadingCoeff_X_add_C]
  have hcomp_deg : (p.comp (X + 1)).natDegree = d := by
    rw [natDegree_comp, hX1_deg, mul_one]
  have hcomp_lc : (p.comp (X + 1)).leadingCoeff = p.leadingCoeff := by
    rw [leadingCoeff_comp (by rw [hX1_deg]; omega), hX1_lc, one_pow, mul_one]
  have hcoeff_d : (fwdDiff p).coeff d = 0 := by
    rw [fwdDiff, coeff_sub]
    have h1 : (p.comp (X + 1)).coeff d = p.leadingCoeff := by
      rw [← hcomp_deg, coeff_natDegree, hcomp_lc]
    have h2 : p.coeff d = p.leadingCoeff := coeff_natDegree
    rw [h1, h2, sub_self]
  have hle : (fwdDiff p).natDegree ≤ d := by
    rw [fwdDiff]
    exact le_trans (natDegree_sub_le _ _) (max_le hcomp_deg.le le_rfl)
  by_cases hfd : fwdDiff p = 0
  · rw [hfd, natDegree_zero]; exact hd_pos
  · exact lt_of_le_of_ne hle (fun heq => by
      have hlc : (fwdDiff p).coeff d ≠ 0 := by
        rw [← heq, coeff_natDegree]
        exact leadingCoeff_ne_zero.mpr hfd
      exact hlc hcoeff_d)

/-- Iterated forward difference vanishes on polynomials of degree `< n`. -/
lemma fwdDiff_iterate_eq_zero :
    ∀ (n : ℕ) (p : ℚ[X]), (p = 0 ∨ p.natDegree < n) → fwdDiff^[n] p = 0
  | 0, p, h => by
    rcases h with rfl | h
    · rfl
    · exact absurd h (Nat.not_lt_zero _)
  | n + 1, p, h => by
    rw [Function.iterate_succ_apply]
    apply fwdDiff_iterate_eq_zero n (fwdDiff p)
    rcases h with rfl | hlt
    · left; exact fwdDiff_zero
    · by_cases h0 : p.natDegree = 0
      · left
        rw [eq_C_of_natDegree_eq_zero h0]
        exact fwdDiff_C _
      · right
        have hpos : 0 < p.natDegree := Nat.pos_of_ne_zero h0
        have := fwdDiff_natDegree_lt hpos
        omega

/-- Explicit binomial formula for the `n`-th forward difference evaluated at `x`. -/
lemma fwdDiff_iterate_eval (n : ℕ) :
    ∀ (p : ℚ[X]) (x : ℚ),
      (fwdDiff^[n] p).eval x =
        ∑ w ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ (n - w) * (Nat.choose n w : ℚ) * p.eval (x + (w : ℚ)) := by
  induction n with
  | zero =>
    intro p x
    simp
  | succ n ih =>
    intro p x
    rw [Function.iterate_succ_apply', fwdDiff_eval, ih p (x + 1), ih p x]
    rw [Finset.sum_range_succ' _ (n + 1)]
    have hsplit1 :
        ∑ w ∈ Finset.range (n + 1),
            (-1 : ℚ) ^ (n - w) * (Nat.choose n w : ℚ) * p.eval (x + 1 + (w : ℚ)) =
          ∑ w ∈ Finset.range n,
            (-1 : ℚ) ^ (n - w) * (Nat.choose n w : ℚ) * p.eval (x + ((w + 1 : ℕ) : ℚ)) +
          (-1 : ℚ) ^ 0 * (Nat.choose n n : ℚ) * p.eval (x + ((n + 1 : ℕ) : ℚ)) := by
      rw [Finset.sum_range_succ]
      congr 1
      · apply Finset.sum_congr rfl
        intro w _
        push_cast
        ring_nf
      · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
        push_cast
        ring_nf
    have hsplit2 :
        ∑ w ∈ Finset.range (n + 1),
            (-1 : ℚ) ^ (n - w) * (Nat.choose n w : ℚ) * p.eval (x + (w : ℚ)) =
          ∑ w ∈ Finset.range n,
            (-1 : ℚ) ^ (n - (w + 1)) * (Nat.choose n (w + 1) : ℚ) * p.eval (x + ((w + 1 : ℕ) : ℚ)) +
          (-1 : ℚ) ^ n * (Nat.choose n 0 : ℚ) * p.eval (x + (0 : ℚ)) := by
      rw [Finset.sum_range_succ']
      simp
    rw [hsplit1, hsplit2]
    have hcomb :
        ∑ k ∈ Finset.range (n + 1),
            (-1 : ℚ) ^ (n + 1 - (k + 1)) * (Nat.choose (n + 1) (k + 1) : ℚ) *
              p.eval (x + ((k + 1 : ℕ) : ℚ)) =
          ∑ k ∈ Finset.range n,
            (-1 : ℚ) ^ (n - k) * ((Nat.choose n k : ℚ) + (Nat.choose n (k + 1) : ℚ)) *
              p.eval (x + ((k + 1 : ℕ) : ℚ)) +
          p.eval (x + ((n + 1 : ℕ) : ℚ)) := by
      rw [Finset.sum_range_succ]
      congr 1
      · apply Finset.sum_congr rfl
        intro k _
        simp only [Nat.add_sub_add_right, Nat.choose_succ_succ, Nat.cast_add]
      · simp
    rw [hcomb]
    have hsub_sum :
        (∑ w ∈ Finset.range n,
            (-1 : ℚ) ^ (n - w) * (Nat.choose n w : ℚ) * p.eval (x + ((w + 1 : ℕ) : ℚ))) -
        (∑ w ∈ Finset.range n,
            (-1 : ℚ) ^ (n - (w + 1)) * (Nat.choose n (w + 1) : ℚ) * p.eval (x + ((w + 1 : ℕ) : ℚ))) =
        ∑ k ∈ Finset.range n,
            (-1 : ℚ) ^ (n - k) * ((Nat.choose n k : ℚ) + (Nat.choose n (k + 1) : ℚ)) *
              p.eval (x + ((k + 1 : ℕ) : ℚ)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      have hkn : k < n := Finset.mem_range.mp hk
      have hpow : (-1 : ℚ) ^ (n - k) = -((-1 : ℚ) ^ (n - (k + 1))) := by
        have h1 : n - k = (n - (k + 1)) + 1 := by omega
        rw [h1, pow_succ]
        ring
      rw [hpow]
      ring
    have h0 : (-1 : ℚ) ^ (n + 1 - 0) * (Nat.choose (n + 1) 0 : ℚ) * p.eval (x + ((0 : ℕ) : ℚ)) =
        -((-1 : ℚ) ^ n * (Nat.choose n 0 : ℚ) * p.eval (x + (0 : ℚ))) := by
      simp [pow_succ]
    rw [h0, ← hsub_sum]
    simp only [pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
    ring

/-- Alternating binomial sum of any polynomial of degree `< n` vanishes. -/
theorem finite_diff_poly_zero (n : ℕ) (p : ℚ[X]) (hp : p = 0 ∨ p.natDegree < n) :
    ∑ w ∈ Finset.range (n + 1),
      (-1 : ℚ) ^ w * (Nat.choose n w : ℚ) * p.eval (w : ℚ) = 0 := by
  have h0 := fwdDiff_iterate_eval n p 0
  rw [fwdDiff_iterate_eq_zero n p hp, eval_zero] at h0
  have hmul :
      ∑ w ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ w * (Nat.choose n w : ℚ) * p.eval (w : ℚ) =
        (-1 : ℚ) ^ n *
          ∑ w ∈ Finset.range (n + 1),
            (-1 : ℚ) ^ (n - w) * (Nat.choose n w : ℚ) * p.eval (0 + (w : ℚ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w hw
    have hwn : w ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
    have hpow : (-1 : ℚ) ^ n * (-1 : ℚ) ^ (n - w) = (-1 : ℚ) ^ w := by
      rw [← pow_add]
      have h2 : n + (n - w) = w + 2 * (n - w) := by omega
      rw [h2, pow_add, pow_mul]
      norm_num
    simp only [zero_add]
    calc (-1 : ℚ) ^ w * (Nat.choose n w : ℚ) * p.eval (w : ℚ)
        = ((-1 : ℚ) ^ n * (-1 : ℚ) ^ (n - w)) * (Nat.choose n w : ℚ) * p.eval (w : ℚ) := by
          rw [hpow]
      _ = (-1 : ℚ) ^ n * ((-1 : ℚ) ^ (n - w) * (Nat.choose n w : ℚ) * p.eval (w : ℚ)) := by
          ring
  rw [hmul, ← h0, mul_zero]

/-- Pure-high-degree orthogonality: if `P.natDegree + f.natDegree < n`, then
    `Q(w) = (-1)^w P(w)` is orthogonal to `f` under the symmetric `{±1}^n` inner product. -/
theorem dual_poly_orthogonal (n : ℕ) (P f : ℚ[X])
    (hdeg : P.natDegree + f.natDegree < n) :
    ∑ w ∈ Finset.range (n + 1),
      (-1 : ℚ) ^ w * (Nat.choose n w : ℚ) * P.eval (w : ℚ) * f.eval (w : ℚ) = 0 := by
  have hpf : P * f = 0 ∨ (P * f).natDegree < n := by
    right
    exact lt_of_le_of_lt (natDegree_mul_le) hdeg
  have h := finite_diff_poly_zero n (P * f) hpf
  convert h using 2 with w
  simp only [eval_mul]
  ring

/-- Inner product of `Q(w) = (-1)^w P(w)` with `OR` (`OR(0) = 1`, `OR(w) = -1` for `w ≥ 1`)
    equals `2 * P(0)` whenever `P.natDegree < n` and `1 ≤ n`. -/
theorem dual_poly_or_inner (n : ℕ) (hn : 1 ≤ n) (P : ℚ[X]) (hdeg : P.natDegree < n) :
    ∑ w ∈ Finset.range (n + 1),
      (-1 : ℚ) ^ w * (Nat.choose n w : ℚ) * P.eval (w : ℚ) * (if w = 0 then (1 : ℚ) else -1) =
    2 * P.eval 0 := by
  have hsum0 :
      ∑ w ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ w * (Nat.choose n w : ℚ) * P.eval (w : ℚ) = 0 :=
    finite_diff_poly_zero n P (Or.inr hdeg)
  have hdecomp :
      ∑ w ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ w * (Nat.choose n w : ℚ) * P.eval (w : ℚ) * (if w = 0 then (1 : ℚ) else -1) =
      (∑ w ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ w * (Nat.choose n w : ℚ) * P.eval (w : ℚ) * (if w = 0 then (2 : ℚ) else 0)) -
      (∑ w ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ w * (Nat.choose n w : ℚ) * P.eval (w : ℚ)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro w _
    split_ifs <;> ring
  rw [hdecomp, hsum0, sub_zero]
  have hmem : (0 : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single 0]
  · simp [mul_comm]
  · intro b _ hb
    simp [hb]
  · intro hnot
    exact absurd hmem hnot

/-- Špalek (2008) Lemma 4 (natural-number form): `m!^2 ≤ (m + k)! * (m - k)!` for `k ≤ m`. -/
theorem spalek_lemma4 (m : ℕ) :
    ∀ k : ℕ, k ≤ m → m.factorial ^ 2 ≤ (m + k).factorial * (m - k).factorial := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [sq]
  | succ k ih =>
    intro hkm
    have hkm' : k ≤ m := Nat.le_of_succ_le hkm
    have hstep := ih hkm'
    have hsub : m - k = (m - (k + 1)) + 1 := by omega
    have hfac1 : (m + (k + 1)).factorial = (m + k + 1) * (m + k).factorial := by
      rw [← Nat.add_assoc, Nat.factorial_succ]
    have hfac2 : (m - k).factorial = (m - (k + 1) + 1) * (m - (k + 1)).factorial := by
      rw [hsub, Nat.factorial_succ]
    have hcmp : m - (k + 1) + 1 ≤ m + k + 1 := by omega
    have hmul :
        (m + k).factorial * (m - k).factorial ≤
          (m + (k + 1)).factorial * (m - (k + 1)).factorial := by
      rw [hfac1, hfac2]
      calc (m + k).factorial * ((m - (k + 1) + 1) * (m - (k + 1)).factorial)
          = (m - (k + 1) + 1) * ((m + k).factorial * (m - (k + 1)).factorial) := by ring
        _ ≤ (m + k + 1) * ((m + k).factorial * (m - (k + 1)).factorial) :=
          Nat.mul_le_mul_right _ hcmp
        _ = (m + k + 1) * (m + k).factorial * (m - (k + 1)).factorial := by ring
    exact le_trans hstep hmul

/-- Špalek (2008) Lemma 4 (rational ratio form): `(m!)^2 / ((m + k)! (m - k)!) ≤ 1`. -/
theorem spalek_lemma4_rat (m k : ℕ) (hkm : k ≤ m) :
    ((m.factorial : ℚ) ^ 2) / (((m + k).factorial * (m - k).factorial : ℕ) : ℚ) ≤ 1 := by
  have hpos : (0 : ℚ) < (((m + k).factorial * (m - k).factorial : ℕ) : ℚ) := by
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  rw [div_le_one hpos]
  exact_mod_cast spalek_lemma4 m k hkm

/-- Špalek (2008) Lemma 5 auxiliary inequality: `k^2 ≤ 2 * |k^2 - 2|` for all `k ≥ 1`. -/
theorem spalek_sq_sub_two_lower (k : ℕ) (hk : 1 ≤ k) :
    ((k : ℤ) ^ 2) ≤ 2 * |((k : ℤ) ^ 2 - 2)| := by
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · norm_num
  · have h4 : (4 : ℤ) ≤ (k : ℤ) ^ 2 := by
      have hk2' : (2 : ℤ) ≤ (k : ℤ) := by omega
      nlinarith
    have hnn : 0 ≤ (k : ℤ) ^ 2 - 2 := by linarith
    rw [abs_of_nonneg hnn]
    linarith

/-- Špalek's support set `S(m) = {i^2 : i ∈ [m]} ∪ {2}`. -/
def spalekSupport (m : ℕ) : Finset ℕ :=
  ((Finset.range (m + 1)).image (fun i => i * i)) ∪ {2}

/-- At `n = 1024` (`m = 32`), Špalek's support contains odd layers `1, 9, 25, 961`
    (so `Q(w) = (-1)^w P(w)` does not vanish on odd layers). -/
theorem spalek_support_has_odd_squares :
    1 ∈ spalekSupport 32 ∧ 9 ∈ spalekSupport 32 ∧
    25 ∈ spalekSupport 32 ∧ 961 ∈ spalekSupport 32 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), by norm_num⟩)
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨3, Finset.mem_range.mpr (by omega), by norm_num⟩)
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨5, Finset.mem_range.mpr (by omega), by norm_num⟩)
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨31, Finset.mem_range.mpr (by omega), by norm_num⟩)

end SpalekDualOR

#print axioms SpalekDualOR.finite_diff_poly_zero
#print axioms SpalekDualOR.dual_poly_orthogonal
#print axioms SpalekDualOR.dual_poly_or_inner
#print axioms SpalekDualOR.spalek_lemma4
#print axioms SpalekDualOR.spalek_lemma4_rat
#print axioms SpalekDualOR.spalek_sq_sub_two_lower
#print axioms SpalekDualOR.spalek_support_has_odd_squares
