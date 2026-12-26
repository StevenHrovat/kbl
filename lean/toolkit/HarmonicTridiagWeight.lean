import Mathlib

/-!
# HarmonicTridiagWeight (KBL toolkit brick 2my)

Formalizes the exact post-q weight-crossing transitions for nowhere-zero subdiagonal
tridiagonal perturbations of the mod-q harmonic chain (OpenGoat pnp row 14e5d2874958,
120p tier-2): for q = 5, 7, 11, the first odd d > q admitting a nontrivial chain of
binomial support weight strictly below 2^((d + q) / 2 - 1) is D = 69, 101, 167
respectively.

Main components:
- x_zero_ne_zero: x 0 = 0 propagates upward via g k != 0 to x = 0 on Finset.range m.
- no_adj_zeros_below_q: for odd prime q, two adjacent zeros (x k = 0 and x (k+1) = 0)
  with k < q propagate downward (since ((2 * j : Nat) : ZMod q) != 0 for 0 < j < q)
  to x 0 = 0, contradiction.
- x_one_ne_zero_of_not_dvd: when not (q | d), k = 0 forces x 1 != 0.
- chooseFast_eq_choose: O(k) multiplicative binomial evaluator proved equal to
  Nat.choose, enabling fast kernel verification of the 151 pair bounds and 3 witnesses.
- hub_14e5d2874958: exact OpenGoat pnp statement for 14e5d2874958.
- break_below_q, break_drop_nonzero_g: break tests for q < d and g k != 0.
-/

namespace KBL.HarmonicTridiagWeight

/-- The hub chain existence predicate C q d. -/
def C (q d : ℕ) : Prop :=
  let m := (d + 1) / 2
  ∃ (x g : ℕ → ZMod q),
    x m = 0 ∧
    (∃ k, k < m ∧ x k ≠ 0) ∧
    (∀ k, k < m → g k ≠ 0 ∧
      ((2 * k : ℕ) : ZMod q) * x (k - 1) + ((d - 2 * k : ℕ) : ZMod q) * x k + g k * x (k + 1) = 0) ∧
    (∑ k ∈ Finset.range m, if x k = 0 then 0 else Nat.choose d (2 * k + 1)) < 2 ^ ((d + q) / 2 - 1)

/-- The hub first-crossing predicate F q D. -/
def F (q D : ℕ) : Prop :=
  q < D ∧ D % 2 = 1 ∧ C q D ∧ ∀ d, q < d → d % 2 = 1 → d < D → ¬ C q d

/-- Fast multiplicative binomial evaluator: chooseFast n k = Nat.choose n k. -/
def chooseFast (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => chooseFast n k * (n - k) / (k + 1)

lemma chooseFast_eq_choose (n k : ℕ) : chooseFast n k = Nat.choose n k := by
  induction k with
  | zero => simp [chooseFast]
  | succ k ih =>
    simp only [chooseFast, ih]
    have hmul : Nat.choose n (k + 1) * (k + 1) = Nat.choose n k * (n - k) :=
      Nat.choose_succ_right_eq n k
    rw [← hmul, Nat.mul_div_cancel _ (Nat.succ_pos k)]

lemma x_zero_ne_zero {q d : ℕ} [Fact (Nat.Prime q)] {x g : ℕ → ZMod q}
    (hne : ∃ k, k < (d + 1) / 2 ∧ x k ≠ 0)
    (hrec : ∀ k, k < (d + 1) / 2 → g k ≠ 0 ∧
      ((2 * k : ℕ) : ZMod q) * x (k - 1) + ((d - 2 * k : ℕ) : ZMod q) * x k + g k * x (k + 1) = 0) :
    x 0 ≠ 0 := by
  intro hx0
  have hall : ∀ k, k < (d + 1) / 2 → x k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkm
      cases k with
      | zero => exact hx0
      | succ j =>
        have hjm : j < (d + 1) / 2 := Nat.lt_of_succ_lt hkm
        have ⟨hgj, heq⟩ := hrec j hjm
        have hxj : x j = 0 := ih j (Nat.lt_succ_self j) hjm
        have hxjm1 : ((2 * j : ℕ) : ZMod q) * x (j - 1) = 0 := by
          cases j with
          | zero => simp
          | succ r =>
            have hr : x r = 0 := ih r (by omega) (by omega)
            simp [hr]
        rw [hxjm1, hxj, mul_zero, add_zero, zero_add] at heq
        exact (mul_eq_zero.mp heq).resolve_left hgj
  rcases hne with ⟨k, hkm, hxk⟩
  exact hxk (hall k hkm)

lemma two_mul_ne_zero_zmod {q j : ℕ} [Fact (Nat.Prime q)] (hq : q % 2 = 1)
    (hj0 : 0 < j) (hjq : j < q) : ((2 * j : ℕ) : ZMod q) ≠ 0 := by
  intro h
  have hdvd : q ∣ 2 * j := (ZMod.natCast_eq_zero_iff (2 * j) q).mp h
  have hprime : Nat.Prime q := Fact.out
  rcases hprime.dvd_mul.mp hdvd with h2 | hj
  · have := Nat.le_of_dvd (by decide) h2
    omega
  · exact Nat.not_lt_of_ge (Nat.le_of_dvd hj0 hj) hjq

lemma no_adj_zeros_below_q {q d : ℕ} [Fact (Nat.Prime q)] (hq : q % 2 = 1) {x g : ℕ → ZMod q}
    (hne : ∃ k, k < (d + 1) / 2 ∧ x k ≠ 0)
    (hrec : ∀ k, k < (d + 1) / 2 → g k ≠ 0 ∧
      ((2 * k : ℕ) : ZMod q) * x (k - 1) + ((d - 2 * k : ℕ) : ZMod q) * x k + g k * x (k + 1) = 0)
    {k : ℕ} (hkq : k < q) (hkm : k < (d + 1) / 2) :
    x k ≠ 0 ∨ x (k + 1) ≠ 0 := by
  by_contra h
  push Not at h
  have hdown : ∀ j, j ≤ k → x j = 0 ∧ x (j + 1) = 0 := by
    intro j hjk
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hjk
    induction t generalizing j with
    | zero =>
      have : j = k := by omega
      subst this
      exact h
    | succ t ih =>
      have hj1 : j + 1 ≤ k := by omega
      have ⟨hxj1, hxj2⟩ := ih (j + 1) hj1 (by omega)
      refine ⟨?_, hxj1⟩
      have hj1q : j + 1 < q := by omega
      have hj1m : j + 1 < (d + 1) / 2 := by omega
      have ⟨_, heq⟩ := hrec (j + 1) hj1m
      simp only [Nat.add_sub_cancel, hxj1, hxj2, mul_zero, add_zero] at heq
      have hcoef := two_mul_ne_zero_zmod (q := q) hq (Nat.succ_pos j) hj1q
      exact (mul_eq_zero.mp heq).resolve_left hcoef
  have ⟨hx0, _⟩ := hdown 0 (Nat.zero_le k)
  exact x_zero_ne_zero hne hrec hx0

lemma x_one_ne_zero_of_not_dvd {q d : ℕ} [Fact (Nat.Prime q)] {x g : ℕ → ZMod q}
    (hm : 0 < (d + 1) / 2) (hd : ¬ q ∣ d)
    (hne : ∃ k, k < (d + 1) / 2 ∧ x k ≠ 0)
    (hrec : ∀ k, k < (d + 1) / 2 → g k ≠ 0 ∧
      ((2 * k : ℕ) : ZMod q) * x (k - 1) + ((d - 2 * k : ℕ) : ZMod q) * x k + g k * x (k + 1) = 0) :
    x 1 ≠ 0 := by
  intro hx1
  have ⟨_, heq⟩ := hrec 0 hm
  simp only [mul_zero, Nat.sub_zero, Nat.cast_zero, zero_mul, zero_add, hx1, add_zero] at heq
  have hdne : ((d : ℕ) : ZMod q) ≠ 0 := by
    intro h0
    exact hd ((ZMod.natCast_eq_zero_iff d q).mp h0)
  exact x_zero_ne_zero hne hrec ((mul_eq_zero.mp heq).resolve_left hdne)

lemma single_term_le_sum {q d m : ℕ} (x : ℕ → ZMod q) {k : ℕ} (hk : k < m) (hxk : x k ≠ 0) :
    Nat.choose d (2 * k + 1) ≤
      ∑ j ∈ Finset.range m, if x j = 0 then 0 else Nat.choose d (2 * j + 1) := by
  have hmem : k ∈ Finset.range m := Finset.mem_range.mpr hk
  calc Nat.choose d (2 * k + 1)
      = (if x k = 0 then 0 else Nat.choose d (2 * k + 1)) := by simp [hxk]
    _ ≤ ∑ j ∈ Finset.range m, if x j = 0 then 0 else Nat.choose d (2 * j + 1) :=
        Finset.single_le_sum (f := fun j => if x j = 0 then 0 else Nat.choose d (2 * j + 1))
          (fun _ _ => Nat.zero_le _) hmem

lemma not_C_of_pair {q d k : ℕ} [Fact (Nat.Prime q)] (hq : q % 2 = 1)
    (hkq : k < q) (hkm : k + 1 < (d + 1) / 2)
    (h1 : 2 ^ ((d + q) / 2 - 1) ≤ Nat.choose d (2 * k + 1))
    (h2 : 2 ^ ((d + q) / 2 - 1) ≤ Nat.choose d (2 * k + 3)) :
    ¬ C q d := by
  rintro ⟨x, g, _, hne, hrec, hsum⟩
  rcases no_adj_zeros_below_q hq hne hrec hkq (Nat.lt_of_succ_lt hkm) with hxk | hxk1
  · have hle := single_term_le_sum (d := d) x (Nat.lt_of_succ_lt hkm) hxk
    omega
  · have hle := single_term_le_sum (d := d) x hkm hxk1
    have h2' : 2 ^ ((d + q) / 2 - 1) ≤ Nat.choose d (2 * (k + 1) + 1) := by
      simpa [Nat.mul_add] using h2
    omega

/-- Decidable fast check for all odd d in [q + 4, D - 2] via k = min (q - 1) ((d - 3) / 4). -/
def checkPairRange (q D : ℕ) : Bool :=
  let count := (D - (q + 4)) / 2
  (List.range count).all fun i =>
    let d := q + 4 + 2 * i
    let k := min (q - 1) ((d - 3) / 4)
    let b := 2 ^ ((d + q) / 2 - 1)
    decide (k < q ∧ k + 1 < (d + 1) / 2 ∧ b ≤ chooseFast d (2 * k + 1) ∧ b ≤ chooseFast d (2 * k + 3))

lemma not_C_of_checkPairRange {q D : ℕ} [Fact (Nat.Prime q)] (hq : q % 2 = 1)
    (hD : D % 2 = 1) (hcheck : checkPairRange q D = true)
    {d : ℕ} (hd_lo : q + 4 ≤ d) (hd_odd : d % 2 = 1) (hd_hi : d < D) :
    ¬ C q d := by
  have hi_lt : (d - (q + 4)) / 2 < (D - (q + 4)) / 2 := by omega
  have hmem : (d - (q + 4)) / 2 ∈ List.range ((D - (q + 4)) / 2) := List.mem_range.mpr hi_lt
  have hall := List.all_eq_true.mp hcheck ((d - (q + 4)) / 2) hmem
  have hd_eq : q + 4 + 2 * ((d - (q + 4)) / 2) = d := by omega
  simp only [hd_eq, decide_eq_true_eq] at hall
  rcases hall with ⟨hkq, hkm, h1, h2⟩
  rw [chooseFast_eq_choose] at h1 h2
  exact not_C_of_pair hq hkq hkm h1 h2

/-! ### Base cases d = q + 2 for q = 5, 7, 11 -/

lemma not_C_5_7 : ¬ C 5 7 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rintro ⟨x, g, _, hne, hrec, hsum⟩
  have hx1 : x 1 ≠ 0 := x_one_ne_zero_of_not_dvd (q := 5) (d := 7) (by decide) (by decide) hne hrec
  have hle := single_term_le_sum (q := 5) (d := 7) (m := (7 + 1) / 2) x (by decide) hx1
  have hc : Nat.choose 7 (2 * 1 + 1) = 35 := by decide
  have hb : (2 : ℕ) ^ ((7 + 5) / 2 - 1) = 32 := by decide
  omega

lemma subset_sum_le {q d m : ℕ} (x : ℕ → ZMod q) (S : Finset ℕ) (hS : S ⊆ Finset.range m) :
    (∑ k ∈ S, if x k = 0 then 0 else Nat.choose d (2 * k + 1)) ≤
      ∑ k ∈ Finset.range m, if x k = 0 then 0 else Nat.choose d (2 * k + 1) :=
  Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => Nat.zero_le _)

lemma not_C_7_9 : ¬ C 7 9 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rintro ⟨x, g, _, hne, hrec, hsum⟩
  have hx0 : x 0 ≠ 0 := x_zero_ne_zero hne hrec
  have hx1 : x 1 ≠ 0 := x_one_ne_zero_of_not_dvd (q := 7) (d := 9) (by decide) (by decide) hne hrec
  have hx23 : x 2 ≠ 0 ∨ x 3 ≠ 0 :=
    no_adj_zeros_below_q (q := 7) (d := 9) (by decide) hne hrec (k := 2) (by decide) (by decide)
  rcases hx23 with hx2 | hx3
  · have hle := subset_sum_le (d := 9) (m := (9 + 1) / 2) x {0, 1, 2} (by decide)
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.zero_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, hx0, hx1, hx2,
      ↓reduceIte] at hle
    have hval : Nat.choose 9 (2 * 0 + 1) + (Nat.choose 9 (2 * 1 + 1) + Nat.choose 9 (2 * 2 + 1)) = 219 := by decide
    have hb : (2 : ℕ) ^ ((9 + 7) / 2 - 1) = 128 := by decide
    omega
  · have hle := subset_sum_le (d := 9) (m := (9 + 1) / 2) x {0, 1, 3} (by decide)
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.zero_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, hx0, hx1, hx3,
      ↓reduceIte] at hle
    have hval : Nat.choose 9 (2 * 0 + 1) + (Nat.choose 9 (2 * 1 + 1) + Nat.choose 9 (2 * 3 + 1)) = 129 := by decide
    have hb : (2 : ℕ) ^ ((9 + 7) / 2 - 1) = 128 := by decide
    omega

lemma not_C_11_13 : ¬ C 11 13 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  rintro ⟨x, g, hxm, hne, hrec, hsum⟩
  have hx0 : x 0 ≠ 0 := x_zero_ne_zero hne hrec
  have hx1 : x 1 ≠ 0 := x_one_ne_zero_of_not_dvd (q := 11) (d := 13) (by decide) (by decide) hne hrec
  have hx6 : x 6 ≠ 0 := by
    rcases no_adj_zeros_below_q (q := 11) (d := 13) (by decide) hne hrec (k := 6) (by decide) (by decide) with h | h
    · exact h
    · exact absurd hxm h
  have hx5 : x 5 ≠ 0 := by
    intro h5
    have ⟨_, heq⟩ := hrec 6 (by decide)
    simp only [show 6 - 1 = 5 by rfl, h5, mul_zero, zero_add, hxm, add_zero] at heq
    have h1 : ((13 - 2 * 6 : ℕ) : ZMod 11) = 1 := rfl
    rw [h1, one_mul] at heq
    exact hx6 heq
  by_cases hx3 : x 3 = 0
  · have hx2 : x 2 ≠ 0 :=
      (no_adj_zeros_below_q (q := 11) (d := 13) (by decide) hne hrec (k := 2) (by decide) (by decide)).resolve_right
        (not_not.mpr hx3)
    have hx4 : x 4 ≠ 0 :=
      (no_adj_zeros_below_q (q := 11) (d := 13) (by decide) hne hrec (k := 3) (by decide) (by decide)).resolve_left
        (not_not.mpr hx3)
    have hle := subset_sum_le (d := 13) (m := (13 + 1) / 2) x {1, 2, 4} (by decide)
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Nat.reduceEqDiff, or_self, not_false_eq_true, hx1, hx2, hx4, ↓reduceIte] at hle
    have hval : Nat.choose 13 (2 * 1 + 1) + (Nat.choose 13 (2 * 2 + 1) + Nat.choose 13 (2 * 4 + 1)) = 2288 := by decide
    have hb : (2 : ℕ) ^ ((13 + 11) / 2 - 1) = 2048 := by decide
    omega
  · have hle := subset_sum_le (d := 13) (m := (13 + 1) / 2) x {0, 1, 3, 5} (by decide)
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.zero_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, hx0, hx1, hx3, hx5,
      ↓reduceIte] at hle
    have hval : Nat.choose 13 (2 * 0 + 1) + (Nat.choose 13 (2 * 1 + 1) + (Nat.choose 13 (2 * 3 + 1) + Nat.choose 13 (2 * 5 + 1))) = 2093 := by decide
    have hb : (2 : ℕ) ^ ((13 + 11) / 2 - 1) = 2048 := by decide
    omega

/-! ### Terminal q-row witnesses at (5, 69), (7, 101), (11, 167) -/

lemma C_of_terminal_witness {q D : ℕ} (hqgt1 : 1 < q) (hqm : q ≤ (D + 1) / 2)
    (xv gv : List (ZMod q))
    (hxlen : xv.length = q)
    (hx0 : xv.getD 0 0 ≠ 0)
    (hgne : ∀ k : Fin q, gv.getD k.val 1 ≠ 0)
    (hrec_q : ∀ k : Fin q,
      ((2 * k.val : ℕ) : ZMod q) * xv.getD (k.val - 1) 0 +
      ((D - 2 * k.val : ℕ) : ZMod q) * xv.getD k.val 0 +
      gv.getD k.val 1 * xv.getD (k.val + 1) 0 = 0)
    (hweight : (∑ k ∈ Finset.range q, chooseFast D (2 * k + 1)) < 2 ^ ((D + q) / 2 - 1)) :
    C q D := by
  let x : ℕ → ZMod q := fun k => xv.getD k 0
  let g : ℕ → ZMod q := fun k => if k < q then gv.getD k 1 else 1
  have hx_ge : ∀ k, q ≤ k → x k = 0 := by
    intro k hk
    simp only [x, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : xv.length ≤ k), Option.getD_none]
  refine ⟨x, g, hx_ge _ hqm, ⟨0, by omega, hx0⟩, ?_, ?_⟩
  · intro k hkm
    by_cases hkq : k < q
    · refine ⟨by simpa [g, hkq] using hgne ⟨k, hkq⟩, ?_⟩
      simpa [x, g, hkq] using hrec_q ⟨k, hkq⟩
    · have hkq' : q ≤ k := Nat.le_of_not_lt hkq
      have hxk : x k = 0 := hx_ge k hkq'
      have hxk1 : x (k + 1) = 0 := hx_ge (k + 1) (by omega)
      have hterm0 : ((2 * k : ℕ) : ZMod q) * x (k - 1) = 0 := by
        by_cases hk_eq : k = q
        · rw [hk_eq]
          have h2q : ((2 * q : ℕ) : ZMod q) = 0 := by
            rw [ZMod.natCast_eq_zero_iff]; exact dvd_mul_left q 2
          rw [h2q, zero_mul]
        · rw [hx_ge (k - 1) (by omega), mul_zero]
      refine ⟨?_, ?_⟩
      · simp only [g, hkq, ↓reduceIte]
        intro h1
        have hdvd : q ∣ 1 := (ZMod.natCast_eq_zero_iff 1 q).mp (by simpa using h1)
        have hle := Nat.le_of_dvd (by decide) hdvd
        omega
      · rw [hterm0, hxk, hxk1, mul_zero, mul_zero, add_zero, add_zero]
  · calc (∑ k ∈ Finset.range ((D + 1) / 2), if x k = 0 then 0 else Nat.choose D (2 * k + 1))
        = ∑ k ∈ Finset.range q, if x k = 0 then 0 else Nat.choose D (2 * k + 1) := by
            symm
            apply Finset.sum_subset (Finset.range_mono hqm)
            intro k _ hk
            have hqle : q ≤ k := Nat.le_of_not_lt (Finset.mem_range.not.mp hk)
            simp [hx_ge k hqle]
      _ ≤ ∑ k ∈ Finset.range q, Nat.choose D (2 * k + 1) := by
            apply Finset.sum_le_sum
            intro k _
            split_ifs <;> omega
      _ = ∑ k ∈ Finset.range q, chooseFast D (2 * k + 1) := by
            refine Finset.sum_congr rfl (fun k _ => (chooseFast_eq_choose D (2 * k + 1)).symm)
      _ < 2 ^ ((D + q) / 2 - 1) := hweight

lemma C_5_69 : C 5 69 :=
  C_of_terminal_witness (q := 5) (D := 69) (by decide) (by decide)
    [1, 1, 2, 3, 1] [1, 3, 2, 4, 1]
    (by decide) (by decide) (by decide) (by decide) (by decide)

lemma C_7_101 : C 7 101 :=
  C_of_terminal_witness (q := 7) (D := 101) (by decide) (by decide)
    [1, 1, 1, 1, 1, 6, 1] [4, 4, 4, 4, 3, 4, 1]
    (by decide) (by decide) (by decide) (by decide) (by decide)

lemma C_11_167 : C 11 167 :=
  C_of_terminal_witness (q := 11) (D := 167) (by decide) (by decide)
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1] [9, 9, 9, 9, 9, 9, 9, 9, 10, 3, 1]
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ### Complete threshold theorems F 5 69, F 7 101, F 11 167 -/

lemma checkPairRange_5_69 : checkPairRange 5 69 = true := by decide
lemma checkPairRange_7_101 : checkPairRange 7 101 = true := by decide
lemma checkPairRange_11_167 : checkPairRange 11 167 = true := by decide

lemma F_5_69 : F 5 69 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨by decide, by decide, C_5_69, ?_⟩
  intro d hgt hodd hlt
  by_cases h7 : d = 7
  · subst h7; exact not_C_5_7
  · exact not_C_of_checkPairRange (q := 5) (D := 69) (by decide) (by decide)
      checkPairRange_5_69 (by omega) hodd hlt

lemma F_7_101 : F 7 101 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine ⟨by decide, by decide, C_7_101, ?_⟩
  intro d hgt hodd hlt
  by_cases h9 : d = 9
  · subst h9; exact not_C_7_9
  · exact not_C_of_checkPairRange (q := 7) (D := 101) (by decide) (by decide)
      checkPairRange_7_101 (by omega) hodd hlt

lemma F_11_167 : F 11 167 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  refine ⟨by decide, by decide, C_11_167, ?_⟩
  intro d hgt hodd hlt
  by_cases h13 : d = 13
  · subst h13; exact not_C_11_13
  · exact not_C_of_checkPairRange (q := 11) (D := 167) (by decide) (by decide)
      checkPairRange_11_167 (by omega) hodd hlt

/-- Exact OpenGoat pnp statement for 120p tier-2 row 14e5d2874958. -/
theorem hub_14e5d2874958 :
    let C : ℕ → ℕ → Prop := fun q d => let m := (d + 1) / 2; ∃ (x g : ℕ → ZMod q), x m = 0 ∧ (∃ k, k < m ∧ x k ≠ 0) ∧ (∀ k, k < m → g k ≠ 0 ∧ ((2 * k : ℕ) : ZMod q) * x (k - 1) + ((d - 2 * k : ℕ) : ZMod q) * x k + g k * x (k + 1) = 0) ∧ (∑ k ∈ Finset.range m, if x k = 0 then 0 else Nat.choose d (2 * k + 1)) < 2 ^ ((d + q) / 2 - 1); let F : ℕ → ℕ → Prop := fun q D => q < D ∧ D % 2 = 1 ∧ C q D ∧ ∀ d, q < d → d % 2 = 1 → d < D → ¬ C q d; F 5 69 ∧ F 7 101 ∧ F 11 167 :=
  ⟨F_5_69, F_7_101, F_11_167⟩

/-! ### Break tests -/

/-- Break test 1: excluding d < q is necessary; at q = 5, d = 3, C 5 3 holds with weight 4 < 8. -/
theorem break_below_q : C 5 3 := by
  refine ⟨fun k => if k = 0 then 1 else if k = 1 then 3 else 0,
    fun k => if k = 0 then 4 else 1, by decide, ⟨0, by decide, by decide⟩, ?_, ?_⟩
  · intro k hkm
    have hk : k = 0 ∨ k = 1 := by omega
    rcases hk with rfl | rfl <;> decide
  · decide

/-- Break test 2: g k != 0 is necessary; allowing g 2 = 0 at (5, 9) gives weight 37 < 64. -/
theorem break_drop_nonzero_g :
    let q := 5
    let d := 9
    let m := (d + 1) / 2
    ∃ (x g : ℕ → ZMod q),
      x m = 0 ∧ (∃ k, k < m ∧ x k ≠ 0) ∧
      (∀ k, k < m → ((2 * k : ℕ) : ZMod q) * x (k - 1) + ((d - 2 * k : ℕ) : ZMod q) * x k + g k * x (k + 1) = 0) ∧
      (∑ k ∈ Finset.range m, if x k = 0 then 0 else Nat.choose d (2 * k + 1)) < 2 ^ ((d + q) / 2 - 1) := by
  refine ⟨fun k => if k = 3 then 1 else if k = 4 then 2 else 0,
    fun k => if k = 2 then 0 else 1, by decide,
    ⟨3, by decide, by decide⟩, ?_, ?_⟩
  · intro k hkm
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide
  · decide

end KBL.HarmonicTridiagWeight
