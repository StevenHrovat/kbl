import Mathlib

/-!
# Uniform all-r shift-descent rigidity (exponential m < 4^r_0 bound for all k ≥ 2r_0 - 1) for d3cc2a9dd8f7

Toolkit brick 2jq extending brick 2jp (BalancedPolyStepR4.lean) for row d3cc2a9dd8f7
(piece 4 of 4 of certified cut 584ac8c5435e, L2 t0 30p, defs none).

## Overview

Brick 2jp noted that pure single-level Q = 0 arithmetic + S_zero covering breaks at r = 7
(witness d = 2, P = 8, b_x = [1, 1, 1, 1, 1, 3, 4, 4]), limiting single-level Q = 0 exclusion
to r ≤ 6.

This brick shatters the r = 7 ceiling uniformly for **ALL r ≥ 2** via a 15-line pure-integer
shift-descent theorem:

1. **Exact all-r Q = 0 shift-jump theorem** (`r_step_pos_Q_zero_forces_shift_jump`):
   using the exact integer identity `2^k * (2^b - 1) = 2^b * (2^k - 2^(k - b))`, for ALL
   r ≥ 1, ALL m ≥ 1, ALL k ≥ 2, on any (m + r)-subset S in the positive branch q = m + r + d
   (d ≥ 1) with S_neg = ∅ and |S_pos| ≥ r (from `zero_cover_of_card_nonzeros_lt`), there exists
   x ∈ S with p x ≥ (m + r - 1) + (d + 2). (Equality b_x = d + 1 for all x ∈ S_pos is killed
   directly by |S_pos| ≥ r since |S_pos| * (2^(d+1) - 1) = r * (2^(d+1) - 2) < r * (2^(d+1) - 1).)
   This is sharp: the r = 7 witness has d = 2 and max b_x = 4 = d + 2.
2. **All-r strict shift descent** (`shift_strict_descent_step`):
   combining (1) with `r_step_pos_Q_pos_forces_card_ge`, for ALL r ≥ 2 with
   `2 * (m + r) < 2 * 4^r + r + 1`, every positive (m + r)-subset S (shift d ≥ 1) contains an
   (m + r - 1)-subset S.erase x of shift ≥ d + 2.
3. **Iterated multi-level shift descent** (`shift_bound_by_descent`,
   `no_pos_at_k_minus_one_of_shift_descent`):
   iterating from r_0 up to k - 1 forces `q + 2 * (t + 1) ≤ m + r_0 + t + k - 1` at level
   r_0 + t. At t = k - 1 - r_0, this contradicts q ≥ m + k whenever `k ≥ 2 * r_0 - 1`, proving
   that NO (m + k - 1)-subset S ⊆ A lies in the positive branch.
4. **Uniform exponential-m all-k layer vanishing** (`uv_eq_zero_of_exp_bound`,
   `all_layers_ge_two_r0_minus_one_zero`):
   feeding (3) into `r_step_arith_no_pos_of_no_pos_sub` and `r_step_arith_no_neg_of_no_pos_sub`
   at r = k (S = A, |S| = a = m + k) proves `u T = 0 ∧ v T = 0` for **EVERY r_0 ≥ 2**,
   **EVERY 1 ≤ m with 2 * (m + r_0) < 2 * 4^r_0 + r_0 + 1**, and **EVERY k ≥ 2 * r_0 - 1**
   (i.e. m ≤ 15 for k ≥ 3, m ≤ 62 for k ≥ 5, m ≤ 254 for k ≥ 7, m ≤ 1021 for k ≥ 9,
   m ≤ 4093 for k ≥ 11, ..., m < 4^((k+1)/2) exponentially in k for ALL k to ∞).
   Consequently, for ANY a ≥ 3 and ANY r_0 ≥ 2 with `2 * a < 2 * 4^r_0 + r_0 + 1`,
   every layer `2 * r_0 - 1 ≤ k < a` vanishes uniformly once layers `k < 2 * r_0 - 1` vanish,
   reducing d3cc2a9dd8f7 to the logarithmic strip `3 ≤ k ≤ 2 * r_0 - 2 = O(log a)`.

Created with AI assistance.
-/

namespace BalancedPolyShiftDescent

def F (a : ℕ) (A : Finset (Fin (2 * a))) (u : Finset (Fin (2 * a)) → ℤ)
    (X : Finset (Fin (2 * a))) : ℤ :=
  (2 : ℤ) ^ (X ∩ A).card + ∑ R ∈ X.powersetCard a, u R

def G (a : ℕ) (A : Finset (Fin (2 * a))) (v : Finset (Fin (2 * a)) → ℤ)
    (X : Finset (Fin (2 * a))) : ℤ :=
  (2 : ℤ) ^ (X ∩ Aᶜ).card + ∑ R ∈ X.powersetCard a, v R

def Valid (a : ℕ) (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ) : Prop :=
  ∀ X : Finset (Fin (2 * a)),
    0 < F a A u X ∧ 0 < G a A v X ∧ F a A u X * G a A v X = (2 : ℤ) ^ X.card ∧
    (F a A u X = 1 ↔ X ⊆ Aᶜ) ∧ (G a A v X = 1 ↔ X ⊆ A)

/-! ### Basic set and power-of-two helpers -/

lemma card_Ac (a : ℕ) (A : Finset (Fin (2 * a))) (hA : A.card = a) : Aᶜ.card = a := by
  have h := Finset.card_compl A
  simp only [Fintype.card_fin] at h
  omega

lemma card_inter_add_compl (a : ℕ) (A X : Finset (Fin (2 * a))) :
    (X ∩ A).card + (X ∩ Aᶜ).card = X.card := by
  have hdisj : Disjoint (X ∩ A) (X ∩ Aᶜ) :=
    Finset.disjoint_left.mpr fun z hz1 hz2 =>
      (Finset.mem_compl.mp (Finset.mem_inter.mp hz2).2) (Finset.mem_inter.mp hz1).2
  have hunion : (X ∩ A) ∪ (X ∩ Aᶜ) = X := by
    ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
    tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

lemma valid_symm (a : ℕ) (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ)
    (hV : Valid a A u v) : Valid a Aᶜ v u := by
  intro X
  obtain ⟨hF, hG, hmul, hF1, hG1⟩ := hV X
  have hF' : F a Aᶜ v X = G a A v X := rfl
  have hG' : G a Aᶜ u X = F a A u X := by unfold G F; rw [compl_compl]
  rw [hF', hG']
  exact ⟨hG, hF, by linarith, by rw [compl_compl]; exact hG1, hF1⟩

lemma nat_pow_two_of_mul_eq_pow_two {x y n : ℕ} (h : x * y = 2 ^ n) :
    ∃ p ≤ n, x = 2 ^ p ∧ y = 2 ^ (n - p) := by
  have hxdvd : x ∣ 2 ^ n := ⟨y, h.symm⟩
  obtain ⟨p, hp_le, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hxdvd
  refine ⟨p, hp_le, rfl, ?_⟩
  have hpos : 0 < 2 ^ p := by positivity
  have hmul : 2 ^ p * y = 2 ^ p * 2 ^ (n - p) := by
    rw [h, ← pow_add, Nat.add_sub_of_le hp_le]
  exact Nat.eq_of_mul_eq_mul_left hpos hmul

lemma int_pow_two_of_mul_eq_pow_two {x y : ℤ} {n : ℕ}
    (hx : 0 < x) (hy : 0 < y) (h : x * y = (2 : ℤ) ^ n) :
    ∃ p ≤ n, x = (2 : ℤ) ^ p ∧ y = (2 : ℤ) ^ (n - p) := by
  have hnat : x.toNat * y.toNat = 2 ^ n := by
    have hx' : (x.toNat : ℤ) = x := Int.toNat_of_nonneg (le_of_lt hx)
    have hy' : (y.toNat : ℤ) = y := Int.toNat_of_nonneg (le_of_lt hy)
    zify; rw [hx', hy']; exact h
  obtain ⟨p, hp, hxp, hyp⟩ := nat_pow_two_of_mul_eq_pow_two hnat
  refine ⟨p, hp, ?_, ?_⟩
  · have hx' : (x.toNat : ℤ) = x := Int.toNat_of_nonneg (le_of_lt hx)
    rw [← hx', hxp]; push_cast; rfl
  · have hy' : (y.toNat : ℤ) = y := Int.toNat_of_nonneg (le_of_lt hy)
    rw [← hy', hyp]; push_cast; rfl

lemma pow_two_int_pos (n : ℕ) : (0 : ℤ) < (2 : ℤ) ^ n := by positivity

lemma single_uv_nonneg {a m k : ℕ} (hmk : m + k = a) (A : Finset (Fin (2 * a)))
    (u v : Finset (Fin (2 * a)) → ℤ) (hV : Valid a A u v)
    (T : Finset (Fin (2 * a))) (hT : T.card = a) (hTm : (T ∩ A).card = m) :
    0 ≤ (2 : ℤ) ^ k * u T + (2 : ℤ) ^ m * v T ∧
    ((2 : ℤ) ^ k * u T + (2 : ℤ) ^ m * v T = 0 ↔ u T = 0 ∧ v T = 0) := by
  have hTk : (T ∩ Aᶜ).card = k := by
    have h := card_inter_add_compl a A T; omega
  have hps : T.powersetCard a = {T} := by
    have : T.powersetCard a = T.powersetCard T.card := congrArg (fun n => T.powersetCard n) hT.symm
    rw [this, Finset.powersetCard_self]
  have hFT : F a A u T = (2 : ℤ) ^ m + u T := by
    unfold F; rw [hTm, hps, Finset.sum_singleton]
  have hGT : G a A v T = (2 : ℤ) ^ k + v T := by
    unfold G; rw [hTk, hps, Finset.sum_singleton]
  obtain ⟨hFp, hGp, hmul, _, _⟩ := hV T
  rw [hT, hFT, hGT] at hmul
  have huv_eq : (2 : ℤ) ^ k * u T + (2 : ℤ) ^ m * v T = -(u T * v T) := by
    have h2 : (2 : ℤ) ^ m * (2 : ℤ) ^ k = (2 : ℤ) ^ a := by rw [← pow_add, hmk]
    linarith
  have hnn : 0 ≤ (2 : ℤ) ^ k * u T + (2 : ℤ) ^ m * v T := by
    rw [hFT] at hFp; rw [hGT] at hGp
    have h2 : (2 : ℤ) ^ m * (2 : ℤ) ^ k = (2 : ℤ) ^ a := by rw [← pow_add, hmk]
    by_cases hu : 0 ≤ u T
    · have hv : v T ≤ 0 := by nlinarith [pow_two_int_pos m, pow_two_int_pos k]
      nlinarith
    · have hv : 0 ≤ v T := by nlinarith [pow_two_int_pos m, pow_two_int_pos k]
      nlinarith
  refine ⟨hnn, ?_⟩
  constructor
  · intro h0
    have huv0 : u T * v T = 0 := by linarith
    rcases mul_eq_zero.mp huv0 with hu0 | hv0
    · rw [hu0, mul_zero, zero_add] at h0
      exact ⟨hu0, by nlinarith [pow_two_int_pos m]⟩
    · rw [hv0, mul_zero, add_zero] at h0
      exact ⟨by nlinarith [pow_two_int_pos k], hv0⟩
  · rintro ⟨hu0, hv0⟩; rw [hu0, hv0]; ring

lemma middle_pow_lt {m k r p : ℕ} (h1 : m < p) (h2 : p < m + r) :
    (2 : ℤ) ^ (k + p) + (2 : ℤ) ^ (2 * m + k + r - p) <
      ((2 : ℤ) ^ r + 1) * (2 : ℤ) ^ (m + k) := by
  set d := p - m with hd_def
  have hd1 : 1 ≤ d := by omega
  have hdr : d < r := by omega
  have hkp : k + p = d + (m + k) := by omega
  have h2m : 2 * m + k + r - p = (r - d) + (m + k) := by omega
  rw [hkp, h2m, pow_add (2 : ℤ) d (m + k), pow_add (2 : ℤ) (r - d) (m + k), ← add_mul]
  have hpos : (0 : ℤ) < (2 : ℤ) ^ (m + k) := pow_two_int_pos _
  suffices hlt : (2 : ℤ) ^ d + (2 : ℤ) ^ (r - d) < (2 : ℤ) ^ r + 1 by nlinarith
  have hprod : ((2 : ℤ) ^ d - 1) * ((2 : ℤ) ^ (r - d) - 1) > 0 := by
    have ha : (1 : ℤ) < (2 : ℤ) ^ d := by
      have : (2 : ℤ) ^ 1 ≤ (2 : ℤ) ^ d := pow_le_pow_right₀ (by norm_num) hd1
      linarith
    have hb : (1 : ℤ) < (2 : ℤ) ^ (r - d) := by
      have : (2 : ℤ) ^ 1 ≤ (2 : ℤ) ^ (r - d) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    nlinarith
  have hmul : (2 : ℤ) ^ d * (2 : ℤ) ^ (r - d) = (2 : ℤ) ^ r := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hdr)]
  linarith

/-! ### Geometric wrapper: general r-step subcube dichotomy, double counting, and S_zero covering -/

lemma sum_powerset_eq_sum_m {a m k : ℕ} (hmk : m + k = a)
    (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ)
    (hprev : ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card < k → u R = 0 ∧ v R = 0)
    (B S' : Finset (Fin (2 * a))) (hBsub : B ⊆ Aᶜ) (hBcard : B.card = k) (hS'sub : S' ⊆ A) :
    (∑ R ∈ (S' ∪ B).powersetCard a, u R = ∑ T ∈ S'.powersetCard m, u (T ∪ B)) ∧
    (∑ R ∈ (S' ∪ B).powersetCard a, v R = ∑ T ∈ S'.powersetCard m, v (T ∪ B)) := by
  have hdisj : Disjoint S' B := Finset.disjoint_left.mpr fun z hz1 hz2 =>
    (Finset.mem_compl.mp (hBsub hz2)) (hS'sub hz1)
  have hbiject : ∀ (w : Finset (Fin (2 * a)) → ℤ),
      (∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card < k → w R = 0) →
      ∑ R ∈ (S' ∪ B).powersetCard a, w R = ∑ T ∈ S'.powersetCard m, w (T ∪ B) := by
    intro w hw
    let P := ((S' ∪ B).powersetCard a).filter (fun R => B ⊆ R)
    have hsub : ∑ R ∈ (S' ∪ B).powersetCard a, w R = ∑ R ∈ P, w R := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro R hR hnot
      have hR' := Finset.mem_powersetCard.mp hR
      have hnotB : ¬ B ⊆ R := fun hB => hnot (Finset.mem_filter.mpr ⟨hR, hB⟩)
      have hRAc_sub : R ∩ Aᶜ ⊆ B := by
        intro z hz
        rw [Finset.mem_inter] at hz
        rcases Finset.mem_union.mp (hR'.1 hz.1) with hzS | hzB
        · exact absurd (hS'sub hzS) (Finset.mem_compl.mp hz.2)
        · exact hzB
      have hRAc_ssub : R ∩ Aᶜ ⊂ B := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hRAc_sub, ?_⟩
        intro heq
        apply hnotB
        rw [← heq]
        exact Finset.inter_subset_left
      have hlt : (R ∩ Aᶜ).card < k := by
        rw [← hBcard]; exact Finset.card_lt_card hRAc_ssub
      exact hw R hR'.2 hlt
    rw [hsub]
    symm
    apply Finset.sum_nbij' (fun T => T ∪ B) (fun R => R ∩ A)
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.union_subset_union_left hT.1, ?_⟩,
        Finset.subset_union_right⟩
      rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left hT.1 hdisj), hT.2, hBcard, hmk]
    · intro R hR
      simp only [P, Finset.mem_filter, Finset.mem_powersetCard] at hR
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro z hz
        rw [Finset.mem_inter] at hz
        rcases Finset.mem_union.mp (hR.1.1 hz.1) with hzS | hzB
        · exact hzS
        · exact absurd hz.2 (Finset.mem_compl.mp (hBsub hzB))
      · have hRAc : R ∩ Aᶜ = B := by
          ext z; simp only [Finset.mem_inter]
          constructor
          · rintro ⟨hzR, hzAc⟩
            rcases Finset.mem_union.mp (hR.1.1 hzR) with hzS | hzB
            · exact absurd (hS'sub hzS) (Finset.mem_compl.mp hzAc)
            · exact hzB
          · intro hzB; exact ⟨hR.2 hzB, hBsub hzB⟩
        have hsum := card_inter_add_compl a A R
        rw [hRAc, hBcard, hR.1.2] at hsum
        omega
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      ext z; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hzT | hzB, hzA⟩
        · exact hzT
        · exact absurd hzA (Finset.mem_compl.mp (hBsub hzB))
      · intro hzT; exact ⟨Or.inl hzT, hS'sub (hT.1 hzT)⟩
    · intro R hR
      simp only [P, Finset.mem_filter, Finset.mem_powersetCard] at hR
      ext z; simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨hzR, _⟩ | hzB)
        · exact hzR
        · exact hR.2 hzB
      · intro hzR
        rcases Finset.mem_union.mp (hR.1.1 hzR) with hzS | hzB
        · exact Or.inl ⟨hzR, hS'sub hzS⟩
        · exact Or.inr hzB
    · intro _ _; rfl
  exact ⟨hbiject u (fun R hR hlt => (hprev R hR hlt).1),
         hbiject v (fun R hR hlt => (hprev R hR hlt).2)⟩

lemma subcube_exp_dichotomy {a m k r : ℕ} (hmk : m + k = a) (hm : 1 ≤ m) (hk : 1 ≤ k) (hr : 1 ≤ r)
    (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ) (hV : Valid a A u v)
    (hprev : ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card < k → u R = 0 ∧ v R = 0)
    (B S' : Finset (Fin (2 * a))) (hBsub : B ⊆ Aᶜ) (hBcard : B.card = k)
    (hS'sub : S' ⊆ A) (hS'card : S'.card = m + r) :
    ∃ p : ℕ,
      ((1 ≤ p ∧ p ≤ m - 1) ∨ p = m + r ∨ (m + r + 1 ≤ p ∧ p ≤ m + k + r - 1)) ∧
      F a A u (S' ∪ B) = (2 : ℤ) ^ p ∧
      G a A v (S' ∪ B) = (2 : ℤ) ^ (m + k + r - p) ∧
      (p = m + r → ∀ T ∈ S'.powersetCard m, u (T ∪ B) = 0 ∧ v (T ∪ B) = 0) := by
  have hdisj : Disjoint S' B := Finset.disjoint_left.mpr fun z hz1 hz2 =>
    (Finset.mem_compl.mp (hBsub hz2)) (hS'sub hz1)
  have hcardX : (S' ∪ B).card = m + k + r := by
    rw [Finset.card_union_of_disjoint hdisj, hS'card, hBcard]; omega
  have hXA : (S' ∪ B) ∩ A = S' := by
    ext z; simp only [Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨h, hzA⟩ => h.elim id (fun hzB => absurd hzA (Finset.mem_compl.mp (hBsub hzB))),
      fun hzS => ⟨Or.inl hzS, hS'sub hzS⟩⟩
  have hXAc : (S' ∪ B) ∩ Aᶜ = B := by
    ext z; simp only [Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨h, hzAc⟩ => h.elim (fun hzS => absurd (hS'sub hzS) (Finset.mem_compl.mp hzAc)) id,
      fun hzB => ⟨Or.inr hzB, hBsub hzB⟩⟩
  obtain ⟨hFp, hGp, hmul, hF1, hG1⟩ := hV (S' ∪ B)
  rw [hcardX] at hmul
  obtain ⟨p, hp_le, hF2, hG2⟩ := int_pow_two_of_mul_eq_pow_two hFp hGp hmul
  have hFne1 : F a A u (S' ∪ B) ≠ 1 := by
    intro h1
    have hsubAc : S' ∪ B ⊆ Aᶜ := hF1.mp h1
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < S'.card)
    exact (Finset.mem_compl.mp (hsubAc (Finset.mem_union_left B hz))) (hS'sub hz)
  have hGne1 : G a A v (S' ∪ B) ≠ 1 := by
    intro h1
    have hsubA : S' ∪ B ⊆ A := hG1.mp h1
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    exact (Finset.mem_compl.mp (hBsub hz)) (hsubA (Finset.mem_union_right S' hz))
  have hp1 : 1 ≤ p := by
    by_contra h0
    have hp0 : p = 0 := by omega
    rw [hp0, pow_zero] at hF2; exact hFne1 hF2
  have hp_lt : p ≤ m + k + r - 1 := by
    by_contra hge
    have hpeq : p = m + k + r := by omega
    rw [hpeq, Nat.sub_self, pow_zero] at hG2; exact hGne1 hG2
  obtain ⟨hsu, hsv⟩ := sum_powerset_eq_sum_m hmk A u v hprev B S' hBsub hBcard hS'sub
  have hF_expr : F a A u (S' ∪ B) = (2 : ℤ) ^ (m + r) + ∑ T ∈ S'.powersetCard m, u (T ∪ B) := by
    unfold F; rw [hXA, hS'card, hsu]
  have hG_expr : G a A v (S' ∪ B) = (2 : ℤ) ^ k + ∑ T ∈ S'.powersetCard m, v (T ∪ B) := by
    unfold G; rw [hXAc, hBcard, hsv]
  have hterm_nn : ∀ T ∈ S'.powersetCard m,
      0 ≤ (2 : ℤ) ^ k * u (T ∪ B) + (2 : ℤ) ^ m * v (T ∪ B) ∧
      ((2 : ℤ) ^ k * u (T ∪ B) + (2 : ℤ) ^ m * v (T ∪ B) = 0 ↔ u (T ∪ B) = 0 ∧ v (T ∪ B) = 0) := by
    intro T hT
    rw [Finset.mem_powersetCard] at hT
    have hTBcard : (T ∪ B).card = a := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left hT.1 hdisj), hT.2, hBcard, hmk]
    have hTBA : (T ∪ B) ∩ A = T := by
      ext z; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨h, hzA⟩ => h.elim id (fun hzB => absurd hzA (Finset.mem_compl.mp (hBsub hzB))),
        fun hzT => ⟨Or.inl hzT, hS'sub (hT.1 hzT)⟩⟩
    exact single_uv_nonneg hmk A u v hV (T ∪ B) hTBcard (by rw [hTBA, hT.2])
  have hcomb_eq : ∑ T ∈ S'.powersetCard m, ((2 : ℤ) ^ k * u (T ∪ B) + (2 : ℤ) ^ m * v (T ∪ B)) =
      (2 : ℤ) ^ (k + p) + (2 : ℤ) ^ (2 * m + k + r - p) - ((2 : ℤ) ^ r + 1) * (2 : ℤ) ^ (m + k) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsu' : ∑ T ∈ S'.powersetCard m, u (T ∪ B) = (2 : ℤ) ^ p - (2 : ℤ) ^ (m + r) := by linarith
    have hsv' : ∑ T ∈ S'.powersetCard m, v (T ∪ B) = (2 : ℤ) ^ (m + k + r - p) - (2 : ℤ) ^ k := by linarith
    rw [hsu', hsv', mul_sub, mul_sub, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    have e1 : k + (m + r) = r + (m + k) := by omega
    have e2 : m + (m + k + r - p) = 2 * m + k + r - p := by omega
    rw [e1, e2, pow_add]; ring
  have hcomb_nn : 0 ≤ ∑ T ∈ S'.powersetCard m, ((2 : ℤ) ^ k * u (T ∪ B) + (2 : ℤ) ^ m * v (T ∪ B)) :=
    Finset.sum_nonneg fun T hT => (hterm_nn T hT).1
  have hnot_mid : ¬ (m < p ∧ p < m + r) := by
    rintro ⟨h1, h2⟩
    have hlt := middle_pow_lt (k := k) h1 h2
    linarith
  have hnot_m : p ≠ m := by
    intro hpm
    have h0 : ∑ T ∈ S'.powersetCard m, ((2 : ℤ) ^ k * u (T ∪ B) + (2 : ℤ) ^ m * v (T ∪ B)) = 0 := by
      rw [hcomb_eq, hpm]
      have e1 : k + m = m + k := by omega
      have e2 : 2 * m + k + r - m = r + (m + k) := by omega
      rw [e1, e2, pow_add]; ring
    have hall : ∀ T ∈ S'.powersetCard m, u (T ∪ B) = 0 ∧ v (T ∪ B) = 0 := by
      intro T hT
      have hT0 : (2 : ℤ) ^ k * u (T ∪ B) + (2 : ℤ) ^ m * v (T ∪ B) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun T' hT' => (hterm_nn T' hT').1)).mp h0 T hT
      exact (hterm_nn T hT).2.mp hT0
    have hsu0 : ∑ T ∈ S'.powersetCard m, u (T ∪ B) = 0 :=
      Finset.sum_eq_zero fun T hT => (hall T hT).1
    have h2eq : (2 : ℤ) ^ m = (2 : ℤ) ^ (m + r) := by rw [hpm] at hF2; linarith [hF_expr, hF2, hsu0]
    have hlt : (2 : ℤ) ^ m < (2 : ℤ) ^ (m + r) :=
      pow_lt_pow_right₀ (by norm_num) (by omega)
    linarith
  refine ⟨p, ?_, hF2, hG2, ?_⟩
  · by_cases hlt : p ≤ m - 1
    · exact Or.inl ⟨hp1, hlt⟩
    · by_cases heq : p = m + r
      · exact Or.inr (Or.inl heq)
      · exact Or.inr (Or.inr ⟨by omega, hp_lt⟩)
  · intro hpmr T hT
    have h0 : ∑ T' ∈ S'.powersetCard m, ((2 : ℤ) ^ k * u (T' ∪ B) + (2 : ℤ) ^ m * v (T' ∪ B)) = 0 := by
      rw [hcomb_eq, hpmr]
      have e1 : k + (m + r) = r + (m + k) := by omega
      have e2 : 2 * m + k + r - (m + r) = m + k := by omega
      rw [e1, e2, pow_add]; ring
    have hT0 : (2 : ℤ) ^ k * u (T ∪ B) + (2 : ℤ) ^ m * v (T ∪ B) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun T' hT' => (hterm_nn T' hT').1)).mp h0 T hT
    exact (hterm_nn T hT).2.mp hT0

lemma double_count_m_in_mr_minus_one {α : Type*} [DecidableEq α] {m r : ℕ}
    (S : Finset α) (hS : S.card = m + r) (f : Finset α → ℤ) :
    ∑ x ∈ S, ∑ T ∈ (S.erase x).powersetCard m, f T = (r : ℤ) * ∑ T ∈ S.powersetCard m, f T := by
  have h1 : ∀ x ∈ S, ∑ T ∈ (S.erase x).powersetCard m, f T =
      ∑ T ∈ S.powersetCard m, if x ∉ T then f T else 0 := by
    intro x hx
    rw [← Finset.sum_filter]
    congr 1
    ext T
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_erase]
    tauto
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T hT
  rw [Finset.mem_powersetCard] at hT
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hfilt : S.filter (fun x => x ∉ T) = S \ T := by
    ext x; simp
  rw [hfilt, Finset.card_sdiff, Finset.inter_eq_left.mpr hT.1, hS, hT.2]
  norm_cast
  omega

/-- General r-step S_zero covering lemma: on any (m + r)-subset S ⊆ A (r ≥ 1),
    if fewer than r of the (m + r - 1)-subsets S.erase x have nonzero exponent (p x ≠ m + r - 1),
    then every m-subset T ⊆ S misses at least one y ∈ S_zero and hence has u(T ∪ B) = v(T ∪ B) = 0. -/
theorem zero_cover_of_card_nonzeros_lt {a m r : ℕ} (hr : 1 ≤ r)
    (u v : Finset (Fin (2 * a)) → ℤ) (B S : Finset (Fin (2 * a)))
    (hScard : S.card = m + r) (p : Fin (2 * a) → ℕ)
    (hzero : ∀ x ∈ S, p x = m + r - 1 → ∀ T ∈ (S.erase x).powersetCard m, u (T ∪ B) = 0 ∧ v (T ∪ B) = 0)
    (hsmall : (S.filter (fun x => p x ≠ m + r - 1)).card < r) :
    ∀ T ∈ S.powersetCard m, u (T ∪ B) = 0 ∧ v (T ∪ B) = 0 := by
  intro T hT
  have hT' := Finset.mem_powersetCard.mp hT
  have hsdiff_card : (S \ T).card = r := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT'.1, hScard, hT'.2]; omega
  set S_nz := S.filter (fun x => p x ≠ m + r - 1)
  have hnot_sub : ¬ (S \ T ⊆ S_nz) := by
    intro hsub
    have := Finset.card_le_card hsub
    omega
  rw [Finset.not_subset] at hnot_sub
  obtain ⟨y, hy_sdiff, hy_not_nz⟩ := hnot_sub
  have hyS : y ∈ S := (Finset.mem_sdiff.mp hy_sdiff).1
  have hyT : y ∉ T := (Finset.mem_sdiff.mp hy_sdiff).2
  have hpy : p y = m + r - 1 := by
    by_contra hne
    exact hy_not_nz (Finset.mem_filter.mpr ⟨hyS, hne⟩)
  have hT_in : T ∈ (S.erase y).powersetCard m :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_erase.mpr ⟨hT'.1, hyT⟩, hT'.2⟩
  exact hzero y hyS hpy T hT_in

lemma r_step_setup {a m k r : ℕ} (hmk : m + k = a) (hm : 1 ≤ m) (hk : 1 ≤ k) (hr : 2 ≤ r)
    (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ) (hV : Valid a A u v)
    (hprev : ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card < k → u R = 0 ∧ v R = 0)
    (B S : Finset (Fin (2 * a))) (hBsub : B ⊆ Aᶜ) (hBcard : B.card = k)
    (hSsub : S ⊆ A) (hScard : S.card = m + r) :
    ∃ (q : ℕ) (p : Fin (2 * a) → ℕ),
      ((1 ≤ q ∧ q ≤ m - 1) ∨ q = m + r ∨ (m + r + 1 ≤ q ∧ q ≤ m + k + r - 1)) ∧
      (∀ x ∈ S, ((1 ≤ p x ∧ p x ≤ m - 1) ∨ p x = m + r - 1 ∨
        (m + r ≤ p x ∧ p x ≤ m + k + r - 2)) ∧ F a A u ((S.erase x) ∪ B) = (2 : ℤ) ^ (p x)) ∧
      (∑ x ∈ S, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + r - 1)) =
        (r : ℤ) * ((2 : ℤ) ^ q - (2 : ℤ) ^ (m + r))) ∧
      (∑ x ∈ S, ((2 : ℤ) ^ (m + k + r - 1 - p x) - (2 : ℤ) ^ k) =
        (r : ℤ) * ((2 : ℤ) ^ (m + k + r - q) - (2 : ℤ) ^ k)) ∧
      F a A u (S ∪ B) = (2 : ℤ) ^ q ∧
      G a A v (S ∪ B) = (2 : ℤ) ^ (m + k + r - q) ∧
      (q = m + r → ∀ T ∈ S.powersetCard m, u (T ∪ B) = 0 ∧ v (T ∪ B) = 0) ∧
      ((S.filter (fun x => p x ≠ m + r - 1)).card < r → q = m + r) := by
  obtain ⟨q, hq_dich, hFq, hGq, hq_zero⟩ :=
    subcube_exp_dichotomy hmk hm hk (by omega : 1 ≤ r) A u v hV hprev B S hBsub hBcard hSsub hScard
  have hex : ∀ x : Fin (2 * a), ∃ px : ℕ,
      x ∈ S →
        ((1 ≤ px ∧ px ≤ m - 1) ∨ px = m + r - 1 ∨ (m + r ≤ px ∧ px ≤ m + k + r - 2)) ∧
        F a A u ((S.erase x) ∪ B) = (2 : ℤ) ^ px ∧
        G a A v ((S.erase x) ∪ B) = (2 : ℤ) ^ (m + k + r - 1 - px) ∧
        (px = m + r - 1 → ∀ T ∈ (S.erase x).powersetCard m, u (T ∪ B) = 0 ∧ v (T ∪ B) = 0) := by
    intro x
    by_cases hx : x ∈ S
    · have hcard : (S.erase x).card = m + (r - 1) := by
        rw [Finset.card_erase_of_mem hx, hScard]; omega
      obtain ⟨px, hpx_dich, hFpx, hGpx, hpx_zero⟩ :=
        subcube_exp_dichotomy hmk hm hk (by omega : 1 ≤ r - 1) A u v hV hprev B (S.erase x)
          hBsub hBcard (Finset.erase_subset x S |>.trans hSsub) hcard
      refine ⟨px, fun _ => ?_⟩
      have e1 : m + (r - 1) = m + r - 1 := by omega
      have e4 : m + k + (r - 1) - px = m + k + r - 1 - px := by omega
      have hpx_dich' : (1 ≤ px ∧ px ≤ m - 1) ∨ px = m + r - 1 ∨ (m + r ≤ px ∧ px ≤ m + k + r - 2) := by omega
      rw [e4] at hGpx
      rw [e1] at hpx_zero
      exact ⟨hpx_dich', hFpx, hGpx, hpx_zero⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose p hp using hex
  have hS_sums : ∑ T ∈ S.powersetCard m, u (T ∪ B) = (2 : ℤ) ^ q - (2 : ℤ) ^ (m + r) ∧
      ∑ T ∈ S.powersetCard m, v (T ∪ B) = (2 : ℤ) ^ (m + k + r - q) - (2 : ℤ) ^ k := by
    obtain ⟨hsu, hsv⟩ := sum_powerset_eq_sum_m hmk A u v hprev B S hBsub hBcard hSsub
    have hXA : (S ∪ B) ∩ A = S := by
      ext z; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨h, hzA⟩ => h.elim id (fun hzB => absurd hzA (Finset.mem_compl.mp (hBsub hzB))),
        fun hzS => ⟨Or.inl hzS, hSsub hzS⟩⟩
    have hXAc : (S ∪ B) ∩ Aᶜ = B := by
      ext z; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨h, hzAc⟩ => h.elim (fun hzS => absurd (hSsub hzS) (Finset.mem_compl.mp hzAc)) id,
        fun hzB => ⟨Or.inr hzB, hBsub hzB⟩⟩
    have hF_expr : F a A u (S ∪ B) = (2 : ℤ) ^ (m + r) + ∑ T ∈ S.powersetCard m, u (T ∪ B) := by
      unfold F; rw [hXA, hScard, hsu]
    have hG_expr : G a A v (S ∪ B) = (2 : ℤ) ^ k + ∑ T ∈ S.powersetCard m, v (T ∪ B) := by
      unfold G; rw [hXAc, hBcard, hsv]
    exact ⟨by linarith, by linarith⟩
  have hx_sums : ∀ x ∈ S,
      ∑ T ∈ (S.erase x).powersetCard m, u (T ∪ B) = (2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + r - 1) ∧
      ∑ T ∈ (S.erase x).powersetCard m, v (T ∪ B) = (2 : ℤ) ^ (m + k + r - 1 - p x) - (2 : ℤ) ^ k := by
    intro x hx
    obtain ⟨_, hFpx, hGpx, _⟩ := hp x hx
    have hsub : S.erase x ⊆ A := (Finset.erase_subset x S).trans hSsub
    have hcard : (S.erase x).card = m + r - 1 := by
      rw [Finset.card_erase_of_mem hx, hScard]
    obtain ⟨hsu, hsv⟩ := sum_powerset_eq_sum_m hmk A u v hprev B (S.erase x) hBsub hBcard hsub
    have hXA : ((S.erase x) ∪ B) ∩ A = S.erase x := by
      ext z; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨h, hzA⟩ => h.elim id (fun hzB => absurd hzA (Finset.mem_compl.mp (hBsub hzB))),
        fun hzS => ⟨Or.inl hzS, hsub hzS⟩⟩
    have hXAc : ((S.erase x) ∪ B) ∩ Aᶜ = B := by
      ext z; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨h, hzAc⟩ => h.elim (fun hzS => absurd (hsub hzS) (Finset.mem_compl.mp hzAc)) id,
        fun hzB => ⟨Or.inr hzB, hBsub hzB⟩⟩
    have hF_expr : F a A u ((S.erase x) ∪ B) =
        (2 : ℤ) ^ (m + r - 1) + ∑ T ∈ (S.erase x).powersetCard m, u (T ∪ B) := by
      unfold F; rw [hXA, hcard, hsu]
    have hG_expr : G a A v ((S.erase x) ∪ B) =
        (2 : ℤ) ^ k + ∑ T ∈ (S.erase x).powersetCard m, v (T ∪ B) := by
      unfold G; rw [hXAc, hBcard, hsv]
    exact ⟨by linarith, by linarith⟩
  have hF_eq : ∑ x ∈ S, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + r - 1)) =
      (r : ℤ) * ((2 : ℤ) ^ q - (2 : ℤ) ^ (m + r)) := by
    rw [← hS_sums.1, ← double_count_m_in_mr_minus_one S hScard (fun T => u (T ∪ B))]
    exact Finset.sum_congr rfl fun x hx => (hx_sums x hx).1.symm
  have hG_eq : ∑ x ∈ S, ((2 : ℤ) ^ (m + k + r - 1 - p x) - (2 : ℤ) ^ k) =
      (r : ℤ) * ((2 : ℤ) ^ (m + k + r - q) - (2 : ℤ) ^ k) := by
    rw [← hS_sums.2, ← double_count_m_in_mr_minus_one S hScard (fun T => v (T ∪ B))]
    exact Finset.sum_congr rfl fun x hx => (hx_sums x hx).2.symm
  refine ⟨q, p, hq_dich, fun x hx => ⟨(hp x hx).1, (hp x hx).2.1⟩, hF_eq, hG_eq, hFq, hGq, hq_zero, ?_⟩
  intro hsmall
  have hall := zero_cover_of_card_nonzeros_lt (by omega : 1 ≤ r) u v B S hScard p
    (fun x hx hpx => (hp x hx).2.2.2 hpx) hsmall
  have hsu0 : ∑ T ∈ S.powersetCard m, u (T ∪ B) = 0 :=
    Finset.sum_eq_zero fun T hT => (hall T hT).1
  have h2eq : (2 : ℤ) ^ q = (2 : ℤ) ^ (m + r) := by linarith [hS_sums.1]
  have h2eqN : (2 : ℕ) ^ q = (2 : ℕ) ^ (m + r) := by exact_mod_cast h2eq
  exact Nat.pow_right_injective (by norm_num : 1 < 2) h2eqN

/-! ### Uniform ALL-r ≥ 3 S_pos = ∅ rigidity -/

lemma two_pow_gt_two_mul_add_one {r : ℕ} (hr : 3 ≤ r) : 2 * r + 1 < 2 ^ r := by
  induction r with
  | zero => omega
  | succ n ih =>
    by_cases hn : n < 3
    · have : n = 2 := by omega
      subst this; norm_num
    · have hih := ih (by omega)
      rw [pow_succ]
      omega

/-- Uniform ALL-r ≥ 2 positive-branch exclusion when S_pos = ∅:
    for ALL m ≥ 1, ALL k ≥ 1, ALL r ≥ 2, if every (m + r - 1)-subset has p x ≤ m + r - 1,
    then q ≥ m + r + 1 is impossible. -/
theorem r_step_arith_no_pos_of_no_pos_sub {α : Type*} [DecidableEq α] {m k r : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hr : 2 ≤ r)
    (S : Finset α) (q : ℕ) (p : α → ℕ)
    (hp : ∀ x ∈ S, (1 ≤ p x ∧ p x ≤ m - 1) ∨ p x = m + r - 1)
    (hq_lo : m + r + 1 ≤ q) (_hq_hi : q ≤ m + k + r - 1)
    (hG : ∑ x ∈ S, ((2 : ℤ) ^ (m + k + r - 1 - p x) - (2 : ℤ) ^ k) =
      (r : ℤ) * ((2 : ℤ) ^ (m + k + r - q) - (2 : ℤ) ^ k)) : False := by
  have hlhs_nn : 0 ≤ ∑ x ∈ S, ((2 : ℤ) ^ (m + k + r - 1 - p x) - (2 : ℤ) ^ k) := by
    apply Finset.sum_nonneg
    intro x hx
    have hple : p x ≤ m + r - 1 := by rcases hp x hx with h | h <;> omega
    have hge : (2 : ℤ) ^ k ≤ (2 : ℤ) ^ (m + k + r - 1 - p x) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hrhs_neg : (r : ℤ) * ((2 : ℤ) ^ (m + k + r - q) - (2 : ℤ) ^ k) < 0 := by
    have hlt : (2 : ℤ) ^ (m + k + r - q) < (2 : ℤ) ^ k :=
      pow_lt_pow_right₀ (by norm_num) (by omega)
    have hr_pos : (0 : ℤ) < (r : ℤ) := by positivity
    nlinarith
  linarith

/-- Uniform ALL-r ≥ 3 negative-branch exclusion when S_pos = ∅:
    for ALL m ≥ 1, ALL k ≥ 1, ALL r ≥ 3, if every (m + r - 1)-subset has p x ≤ m + r - 1,
    then 1 ≤ q ≤ m - 1 is impossible.
    Proof: F-sum bounds force |S_neg| = 2 * r; then G-sum gives 2 ^ r ∣ r * (2 ^ (m + r - q) + 1),
    contradicting Coprime (2 ^ r) (2 ^ (m + r - q) + 1) and r < 2 ^ r. -/
theorem r_step_arith_no_neg_of_no_pos_sub {α : Type*} [DecidableEq α] {m k r : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hr : 3 ≤ r)
    (S : Finset α) (q : ℕ) (p : α → ℕ)
    (hp : ∀ x ∈ S, (1 ≤ p x ∧ p x ≤ m - 1) ∨ p x = m + r - 1)
    (_hq_lo : 1 ≤ q) (hq_hi : q ≤ m - 1)
    (hF : ∑ x ∈ S, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + r - 1)) =
      (r : ℤ) * ((2 : ℤ) ^ q - (2 : ℤ) ^ (m + r)))
    (hG : ∑ x ∈ S, ((2 : ℤ) ^ (m + k + r - 1 - p x) - (2 : ℤ) ^ k) =
      (r : ℤ) * ((2 : ℤ) ^ (m + k + r - q) - (2 : ℤ) ^ k)) : False := by
  let S_neg := S.filter (fun x => p x ≤ m - 1)
  have hF_neg : ∑ x ∈ S_neg, ((2 : ℤ) ^ (m + r - 1) - (2 : ℤ) ^ (p x)) =
      (r : ℤ) * ((2 : ℤ) ^ (m + r) - (2 : ℤ) ^ q) := by
    have hsub : ∑ x ∈ S, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + r - 1)) =
        ∑ x ∈ S_neg, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + r - 1)) := by
      symm; apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x hx hnot
      have hpeq : p x = m + r - 1 := by
        rcases hp x hx with h | h
        · exact absurd (Finset.mem_filter.mpr ⟨hx, h.2⟩) hnot
        · exact h
      rw [hpeq, sub_self]
    have hneg : ∑ x ∈ S_neg, ((2 : ℤ) ^ (m + r - 1) - (2 : ℤ) ^ (p x)) =
        - ∑ x ∈ S_neg, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + r - 1)) := by
      rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro x _; ring
    linarith
  have hG_neg : ∑ x ∈ S_neg, ((2 : ℤ) ^ (m + k + r - 1 - p x) - (2 : ℤ) ^ k) =
      (r : ℤ) * ((2 : ℤ) ^ (m + k + r - q) - (2 : ℤ) ^ k) := by
    have hsub : ∑ x ∈ S, ((2 : ℤ) ^ (m + k + r - 1 - p x) - (2 : ℤ) ^ k) =
        ∑ x ∈ S_neg, ((2 : ℤ) ^ (m + k + r - 1 - p x) - (2 : ℤ) ^ k) := by
      symm; apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x hx hnot
      have hpeq : p x = m + r - 1 := by
        rcases hp x hx with h | h
        · exact absurd (Finset.mem_filter.mpr ⟨hx, h.2⟩) hnot
        · exact h
      have he : m + k + r - 1 - p x = k := by omega
      rw [he, sub_self]
    linarith
  have hterm_lo : ∀ x ∈ S_neg,
      ((2 : ℤ) ^ r - 1) * (2 : ℤ) ^ (m - 1) ≤ (2 : ℤ) ^ (m + r - 1) - (2 : ℤ) ^ (p x) := by
    intro x hx
    have hpx : p x ≤ m - 1 := (Finset.mem_filter.mp hx).2
    have hle : (2 : ℤ) ^ (p x) ≤ (2 : ℤ) ^ (m - 1) := pow_le_pow_right₀ (by norm_num) hpx
    have he : m + r - 1 = r + (m - 1) := by omega
    rw [he, pow_add]; linarith
  have hterm_hi : ∀ x ∈ S_neg,
      (2 : ℤ) ^ (m + r - 1) - (2 : ℤ) ^ (p x) < (2 : ℤ) ^ (m + r - 1) := by
    intro x _; linarith [pow_two_int_pos (p x)]
  have hpos_m1 : (0 : ℤ) < (2 : ℤ) ^ (m - 1) := pow_two_int_pos _
  have h2r_gt : (2 * (r : ℤ) + 1) < (2 : ℤ) ^ r := by exact_mod_cast two_pow_gt_two_mul_add_one hr
  have hmr1 : (2 : ℤ) ^ (m + r - 1) = (2 : ℤ) ^ r * (2 : ℤ) ^ (m - 1) := by
    have : m + r - 1 = r + (m - 1) := by omega
    rw [this, pow_add]
  have hmr : (2 : ℤ) ^ (m + r) = 2 * (2 : ℤ) ^ (m + r - 1) := by
    calc (2 : ℤ) ^ (m + r) = (2 : ℤ) ^ ((m + r - 1) + 1) := by congr 1; omega
      _ = 2 * (2 : ℤ) ^ (m + r - 1) := by rw [pow_succ]; ring
  have hq_le : (2 : ℤ) ^ q ≤ (2 : ℤ) ^ (m - 1) := pow_le_pow_right₀ (by norm_num) hq_hi
  have hq_pos : (0 : ℤ) < (2 : ℤ) ^ q := pow_two_int_pos q
  have hcard_ge : 2 * r ≤ S_neg.card := by
    by_contra hlt
    have hle : (S_neg.card : ℤ) ≤ 2 * (r : ℤ) - 1 := by omega
    have hsum_ub : ∑ x ∈ S_neg, ((2 : ℤ) ^ (m + r - 1) - (2 : ℤ) ^ (p x)) ≤
        (S_neg.card : ℤ) * (2 : ℤ) ^ (m + r - 1) := by
      calc ∑ x ∈ S_neg, ((2 : ℤ) ^ (m + r - 1) - (2 : ℤ) ^ (p x))
          ≤ ∑ _x ∈ S_neg, (2 : ℤ) ^ (m + r - 1) := Finset.sum_le_sum fun x hx => le_of_lt (hterm_hi x hx)
        _ = (S_neg.card : ℤ) * (2 : ℤ) ^ (m + r - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hbound : (S_neg.card : ℤ) * (2 : ℤ) ^ (m + r - 1) ≤
        (2 * (r : ℤ) - 1) * (2 : ℤ) ^ (m + r - 1) := by
      nlinarith [pow_two_int_pos (m + r - 1)]
    have hrhs_lb : (r : ℤ) * ((2 : ℤ) ^ (m + r) - (2 : ℤ) ^ (m - 1)) ≤
        (r : ℤ) * ((2 : ℤ) ^ (m + r) - (2 : ℤ) ^ q) := by
      have : (0 : ℤ) ≤ (r : ℤ) := by positivity
      nlinarith
    -- (2r - 1) * 2^r < 2r * 2^r - r since r < 2^r
    nlinarith
  have hcard_le : S_neg.card ≤ 2 * r := by
    by_contra hgt
    have hge : 2 * (r : ℤ) + 1 ≤ (S_neg.card : ℤ) := by omega
    have hsum_lb : (S_neg.card : ℤ) * (((2 : ℤ) ^ r - 1) * (2 : ℤ) ^ (m - 1)) ≤
        ∑ x ∈ S_neg, ((2 : ℤ) ^ (m + r - 1) - (2 : ℤ) ^ (p x)) := by
      calc (S_neg.card : ℤ) * (((2 : ℤ) ^ r - 1) * (2 : ℤ) ^ (m - 1))
          = ∑ _x ∈ S_neg, (((2 : ℤ) ^ r - 1) * (2 : ℤ) ^ (m - 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ S_neg, ((2 : ℤ) ^ (m + r - 1) - (2 : ℤ) ^ (p x)) := Finset.sum_le_sum hterm_lo
    have hpos_fac : (0 : ℤ) < ((2 : ℤ) ^ r - 1) * (2 : ℤ) ^ (m - 1) := by nlinarith
    have hbound : (2 * (r : ℤ) + 1) * (((2 : ℤ) ^ r - 1) * (2 : ℤ) ^ (m - 1)) ≤
        (S_neg.card : ℤ) * (((2 : ℤ) ^ r - 1) * (2 : ℤ) ^ (m - 1)) := by nlinarith
    have hrhs_ub : (r : ℤ) * ((2 : ℤ) ^ (m + r) - (2 : ℤ) ^ q) <
        (r : ℤ) * (2 : ℤ) ^ (m + r) := by
      have : (0 : ℤ) < (r : ℤ) := by positivity
      nlinarith
    -- (2r + 1)(2^r - 1) = 2r * 2^r + (2^r - 2r - 1) > 2r * 2^r
    nlinarith
  have hcard_eq : S_neg.card = 2 * r := by omega
  -- Plug |S_neg| = 2 * r into G-sum:
  -- ∑_{S_neg} 2^(m + k + r - 1 - p x) = r * 2^(m + k + r - q) + r * 2^k
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_eq] at hG_neg
  have hG_sum : ∑ x ∈ S_neg, (2 : ℤ) ^ (m + k + r - 1 - p x) =
      (r : ℤ) * (2 : ℤ) ^ (m + k + r - q) + (r : ℤ) * (2 : ℤ) ^ k := by
    push_cast at hG_neg; linarith
  -- Factor out 2^k on both sides
  have hG_fac : (2 : ℤ) ^ k * ∑ x ∈ S_neg, (2 : ℤ) ^ (m + r - 1 - p x) =
      (2 : ℤ) ^ k * ((r : ℤ) * ((2 : ℤ) ^ (m + r - q) + 1)) := by
    rw [Finset.mul_sum]
    have hlhs : ∑ x ∈ S_neg, (2 : ℤ) ^ k * (2 : ℤ) ^ (m + r - 1 - p x) =
        ∑ x ∈ S_neg, (2 : ℤ) ^ (m + k + r - 1 - p x) := by
      apply Finset.sum_congr rfl
      intro x hx
      have hpx : p x ≤ m - 1 := (Finset.mem_filter.mp hx).2
      rw [← pow_add]
      congr 1; omega
    rw [hlhs, hG_sum]
    have he : m + k + r - q = k + (m + r - q) := by omega
    rw [he, pow_add]; ring
  have hG_div : ∑ x ∈ S_neg, (2 : ℤ) ^ (m + r - 1 - p x) =
      (r : ℤ) * ((2 : ℤ) ^ (m + r - q) + 1) :=
    mul_left_cancel₀ (ne_of_gt (pow_two_int_pos k)) hG_fac
  -- 2^r divides every term on the LHS since m + r - 1 - p x ≥ r
  have h2r_dvd_lhs : ((2 : ℤ) ^ r) ∣ ∑ x ∈ S_neg, (2 : ℤ) ^ (m + r - 1 - p x) := by
    apply Finset.dvd_sum
    intro x hx
    have hpx : p x ≤ m - 1 := (Finset.mem_filter.mp hx).2
    refine ⟨(2 : ℤ) ^ (m - 1 - p x), ?_⟩
    rw [← pow_add]
    congr 1; omega
  rw [hG_div] at h2r_dvd_lhs
  have h2r_dvd_nat : 2 ^ r ∣ r * (2 ^ (m + r - q) + 1) := by
    have : ((2 ^ r : ℕ) : ℤ) ∣ ((r * (2 ^ (m + r - q) + 1) : ℕ) : ℤ) := by
      push_cast; exact h2r_dvd_lhs
    exact Int.ofNat_dvd.mp this
  have hodd : Nat.Coprime (2 ^ r) (2 ^ (m + r - q) + 1) := by
    apply Nat.Coprime.pow_left
    have h2 : 2 ∣ 2 ^ (m + r - q) := dvd_pow_self 2 (by omega : m + r - q ≠ 0)
    rw [Nat.prime_two.coprime_iff_not_dvd]
    intro hdvd
    have h1 : 2 ∣ 1 := (Nat.dvd_add_right h2).mp hdvd
    omega
  have h2r_dvd_r : 2 ^ r ∣ r := hodd.dvd_of_dvd_mul_right h2r_dvd_nat
  have hr_le : 2 ^ r ≤ r := Nat.le_of_dvd (by omega) h2r_dvd_r
  have hr_lt : r < 2 ^ r := Nat.lt_two_pow_self
  omega

/-! ### General ALL-r ≥ 2 exponential Q > 0 lower bound for positive branch -/

/-- For ALL r ≥ 2, ALL m ≥ 1, ALL k ≥ 1, in the positive branch (q ≥ m + r + 1),
    if S_neg is nonempty then 2 ^ r ≤ |S_neg| and 2 * |S_pos| ≥ 2 * (2 ^ r - 1) * |S_neg| + r + 1,
    forcing 4 ^ r + (r + 1) / 2 ≤ |S| (so for r = 3, |S_neg| ≥ 8, |S_pos| ≥ 58, |S| ≥ 66). -/
theorem r_step_pos_Q_pos_forces_card_ge {α : Type*} [DecidableEq α] {m k r : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hr : 2 ≤ r)
    (S : Finset α) (q : ℕ) (p : α → ℕ)
    (hp : ∀ x ∈ S, (1 ≤ p x ∧ p x ≤ m - 1) ∨ p x = m + r - 1 ∨
      (m + r ≤ p x ∧ p x ≤ m + k + r - 2))
    (hq_lo : m + r + 1 ≤ q) (_hq_hi : q ≤ m + k + r - 1)
    (hF : ∑ x ∈ S, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + r - 1)) =
      (r : ℤ) * ((2 : ℤ) ^ q - (2 : ℤ) ^ (m + r)))
    (hG : ∑ x ∈ S, ((2 : ℤ) ^ (m + k + r - 1 - p x) - (2 : ℤ) ^ k) =
      (r : ℤ) * ((2 : ℤ) ^ (m + k + r - q) - (2 : ℤ) ^ k))
    (hQpos : (S.filter (fun x => p x ≤ m - 1)).Nonempty) :
    2 ^ r ≤ (S.filter (fun x => p x ≤ m - 1)).card ∧
    2 * (2 ^ r - 1) * (S.filter (fun x => p x ≤ m - 1)).card + r + 1 ≤
      2 * (S.filter (fun x => m + r ≤ p x)).card := by
  let S_neg := S.filter (fun x => p x ≤ m - 1)
  let S_pos := S.filter (fun x => m + r ≤ p x)
  have hdisj : Disjoint S_neg S_pos := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (Finset.mem_filter.mp hx1).2
    have h2 := (Finset.mem_filter.mp hx2).2
    omega
  have hsplit : ∀ f : α → ℤ, (∀ x ∈ S, p x = m + r - 1 → f x = 0) →
      ∑ x ∈ S, f x = ∑ x ∈ S_neg, f x + ∑ x ∈ S_pos, f x := by
    intro f hf0
    rw [← Finset.sum_union hdisj]
    symm
    apply Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    intro x hx hnot
    apply hf0 x hx
    rcases hp x hx with h | h | h
    · exact absurd (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h.2⟩)) hnot
    · exact h
    · exact absurd (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h.1⟩)) hnot
  have hF_split := hsplit (fun x => (2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + r - 1)) (fun x _ h => by rw [h, sub_self])
  rw [hF] at hF_split
  have hG_split := hsplit (fun x => (2 : ℤ) ^ (m + k + r - 1 - p x) - (2 : ℤ) ^ k) (fun x _ h => by
    have : m + k + r - 1 - p x = k := by omega
    rw [this, sub_self])
  rw [hG] at hG_split
  -- Part 1: 2 ^ (m + r - 1) divides ∑_{S_neg} 2 ^ (p x)
  have h2_dvd_rhs : ((2 : ℤ) ^ (m + r - 1)) ∣ (r : ℤ) * ((2 : ℤ) ^ q - (2 : ℤ) ^ (m + r)) := by
    apply dvd_mul_of_dvd_right
    apply dvd_sub
    · exact pow_dvd_pow (2 : ℤ) (by omega)
    · exact pow_dvd_pow (2 : ℤ) (by omega)
  have h2_dvd_pos : ((2 : ℤ) ^ (m + r - 1)) ∣ ∑ x ∈ S_pos, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + r - 1)) := by
    apply Finset.dvd_sum
    intro x hx
    have hpx : m + r ≤ p x := (Finset.mem_filter.mp hx).2
    exact dvd_sub (pow_dvd_pow (2 : ℤ) (by omega)) (dvd_refl _)
  have h2_dvd_neg_sum : ((2 : ℤ) ^ (m + r - 1)) ∣ ∑ x ∈ S_neg, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + r - 1)) := by
    have heq : ∑ x ∈ S_neg, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + r - 1)) =
        (r : ℤ) * ((2 : ℤ) ^ q - (2 : ℤ) ^ (m + r)) -
        ∑ x ∈ S_pos, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + r - 1)) := by linarith
    rw [heq]; exact dvd_sub h2_dvd_rhs h2_dvd_pos
  have h2_dvd_T : ((2 : ℤ) ^ (m + r - 1)) ∣ ∑ x ∈ S_neg, (2 : ℤ) ^ (p x) := by
    have heq : ∑ x ∈ S_neg, (2 : ℤ) ^ (p x) =
        ∑ x ∈ S_neg, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + r - 1)) +
        (S_neg.card : ℤ) * (2 : ℤ) ^ (m + r - 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    rw [heq]; exact dvd_add h2_dvd_neg_sum (dvd_mul_left _ _)
  have hT_pos : 0 < ∑ x ∈ S_neg, (2 : ℤ) ^ (p x) :=
    Finset.sum_pos (fun x _ => pow_two_int_pos _) hQpos
  have hT_ge : (2 : ℤ) ^ (m + r - 1) ≤ ∑ x ∈ S_neg, (2 : ℤ) ^ (p x) :=
    Int.le_of_dvd hT_pos h2_dvd_T
  have hT_le : ∑ x ∈ S_neg, (2 : ℤ) ^ (p x) ≤ (S_neg.card : ℤ) * (2 : ℤ) ^ (m - 1) := by
    calc ∑ x ∈ S_neg, (2 : ℤ) ^ (p x)
        ≤ ∑ _x ∈ S_neg, (2 : ℤ) ^ (m - 1) := Finset.sum_le_sum fun x hx =>
          pow_le_pow_right₀ (by norm_num) (Finset.mem_filter.mp hx).2
      _ = (S_neg.card : ℤ) * (2 : ℤ) ^ (m - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hQ_ge : 2 ^ r ≤ S_neg.card := by
    have he : m + r - 1 = r + (m - 1) := by omega
    rw [he, pow_add] at hT_ge
    have hpos : (0 : ℤ) < (2 : ℤ) ^ (m - 1) := pow_two_int_pos _
    have hZ : ((2 ^ r : ℕ) : ℤ) ≤ (S_neg.card : ℤ) := by push_cast; nlinarith
    exact_mod_cast hZ
  -- Part 2: G-sum gives 2 * (2^r - 1) * |S_neg| + r + 1 ≤ 2 * |S_pos|
  have hG_rearr : ∑ x ∈ S_pos, ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + r - 1 - p x)) =
      ∑ x ∈ S_neg, ((2 : ℤ) ^ (m + k + r - 1 - p x) - (2 : ℤ) ^ k) +
      (r : ℤ) * ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + r - q)) := by
    have hneg : ∑ x ∈ S_pos, ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + r - 1 - p x)) =
        - ∑ x ∈ S_pos, ((2 : ℤ) ^ (m + k + r - 1 - p x) - (2 : ℤ) ^ k) := by
      rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro x _; ring
    linarith
  have hG_neg_lb : (S_neg.card : ℤ) * (((2 : ℤ) ^ r - 1) * (2 : ℤ) ^ k) ≤
      ∑ x ∈ S_neg, ((2 : ℤ) ^ (m + k + r - 1 - p x) - (2 : ℤ) ^ k) := by
    calc (S_neg.card : ℤ) * (((2 : ℤ) ^ r - 1) * (2 : ℤ) ^ k)
        = ∑ _x ∈ S_neg, (((2 : ℤ) ^ r - 1) * (2 : ℤ) ^ k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ S_neg, ((2 : ℤ) ^ (m + k + r - 1 - p x) - (2 : ℤ) ^ k) := by
          apply Finset.sum_le_sum
          intro x hx
          have hpx : p x ≤ m - 1 := (Finset.mem_filter.mp hx).2
          have hle : (2 : ℤ) ^ (r + k) ≤ (2 : ℤ) ^ (m + k + r - 1 - p x) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          rw [pow_add] at hle; linarith
  have hG_q_lb : (r : ℤ) * (2 : ℤ) ^ (k - 1) ≤
      (r : ℤ) * ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + r - q)) := by
    have hle : (2 : ℤ) ^ (m + k + r - q) ≤ (2 : ℤ) ^ (k - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h2k : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
      calc (2 : ℤ) ^ k = (2 : ℤ) ^ ((k - 1) + 1) := by congr 1; omega
        _ = 2 * (2 : ℤ) ^ (k - 1) := by rw [pow_succ]; ring
    have hr0 : (0 : ℤ) ≤ (r : ℤ) := by positivity
    nlinarith
  have hP_pos : S_pos.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : ∑ x ∈ S_pos, ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + r - 1 - p x)) = 0 := by
      rw [hemp, Finset.sum_empty]
    have hpos1 : 0 < (r : ℤ) * (2 : ℤ) ^ (k - 1) := by positivity
    have hnn2 : 0 ≤ (S_neg.card : ℤ) * (((2 : ℤ) ^ r - 1) * (2 : ℤ) ^ k) := by
      have : (1 : ℤ) ≤ (2 : ℤ) ^ r := by
        have : (2 : ℤ) ^ 0 ≤ (2 : ℤ) ^ r := pow_le_pow_right₀ (by norm_num) (by omega)
        simpa using this
      positivity
    linarith
  have hG_pos_ub : ∑ x ∈ S_pos, ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + r - 1 - p x)) <
      (S_pos.card : ℤ) * (2 : ℤ) ^ k := by
    calc ∑ x ∈ S_pos, ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + r - 1 - p x))
        < ∑ _x ∈ S_pos, (2 : ℤ) ^ k := Finset.sum_lt_sum_of_nonempty hP_pos fun x _ => by
          linarith [pow_two_int_pos (m + k + r - 1 - p x)]
      _ = (S_pos.card : ℤ) * (2 : ℤ) ^ k := by rw [Finset.sum_const, nsmul_eq_mul]
  have h2k : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
    calc (2 : ℤ) ^ k = (2 : ℤ) ^ ((k - 1) + 1) := by congr 1; omega
      _ = 2 * (2 : ℤ) ^ (k - 1) := by rw [pow_succ]; ring
  have hpos_k1 : (0 : ℤ) < (2 : ℤ) ^ (k - 1) := pow_two_int_pos _
  have hP_lt : 2 * ((2 : ℤ) ^ r - 1) * (S_neg.card : ℤ) + (r : ℤ) < 2 * (S_pos.card : ℤ) := by
    nlinarith
  have hP_ge : 2 * (2 ^ r - 1) * S_neg.card + r + 1 ≤ 2 * S_pos.card := by
    have h1 : (1 : ℕ) ≤ 2 ^ r := Nat.one_le_two_pow
    have hZ : ((2 * (2 ^ r - 1) * S_neg.card + r + 1 : ℕ) : ℤ) ≤ ((2 * S_pos.card : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub h1]
      omega
    exact_mod_cast hZ
  exact ⟨hQ_ge, hP_ge⟩

/-! ### Uniform r = 3 positive-branch exclusion for ALL 1 ≤ m ≤ 62, ALL k ≥ 3 -/

/-! ### All-r Q = 0 shift-jump theorem (shatters the r = 7 local-arithmetic ceiling) -/

/-- Exact all-r ≥ 1 Q = 0 shift-jump theorem: on any (m + r)-subset S in the positive branch
    q = m + r + d (d ≥ 1) with S_neg = ∅ and r ≤ |S_pos|, there exists x ∈ S with
    p x ≥ (m + r - 1) + (d + 2), i.e. shift b_x = p x - (m + r - 1) ≥ d + 2.
    Sharp at r = 7 (d = 2, max b_x = 4). -/
theorem r_step_pos_Q_zero_forces_shift_jump {α : Type*} [DecidableEq α] {m k r : ℕ}
    (hm : 1 ≤ m) (hk : 2 ≤ k) (hr : 1 ≤ r)
    (S : Finset α) (q : ℕ) (p : α → ℕ)
    (hp : ∀ x ∈ S, p x = m + r - 1 ∨ (m + r ≤ p x ∧ p x ≤ m + k + r - 2))
    (hq_lo : m + r + 1 ≤ q) (hq_hi : q ≤ m + k + r - 1)
    (hF : ∑ x ∈ S, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + r - 1)) =
      (r : ℤ) * ((2 : ℤ) ^ q - (2 : ℤ) ^ (m + r)))
    (hG : ∑ x ∈ S, ((2 : ℤ) ^ (m + k + r - 1 - p x) - (2 : ℤ) ^ k) =
      (r : ℤ) * ((2 : ℤ) ^ (m + k + r - q) - (2 : ℤ) ^ k))
    (hcov : r ≤ (S.filter (fun x => p x ≠ m + r - 1)).card) :
    ∃ x ∈ S, q + 1 ≤ p x := by
  by_contra hno
  push Not at hno
  -- Every x ∈ S has p x ≤ q
  let S_pos := S.filter (fun x => p x ≠ m + r - 1)
  have hSpos_prop : ∀ x ∈ S_pos, m + r ≤ p x ∧ p x ≤ q ∧ p x ≤ m + k + r - 2 := by
    intro x hx
    have hxS := (Finset.mem_filter.mp hx).1
    have hne := (Finset.mem_filter.mp hx).2
    rcases hp x hxS with h0 | hpos
    · exact absurd h0 hne
    · exact ⟨hpos.1, Nat.le_of_lt_succ (hno x hxS), hpos.2⟩
  -- Restrict F-sum and G-sum to S_pos
  have hF_pos : ∑ x ∈ S_pos, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + r - 1)) =
      (r : ℤ) * ((2 : ℤ) ^ q - (2 : ℤ) ^ (m + r)) := by
    rw [← hF]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x hxS hnot
    have h0 : p x = m + r - 1 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨hxS, hne⟩)
    rw [h0, sub_self]
  have hG_pos : ∑ x ∈ S_pos, ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + r - 1 - p x)) =
      (r : ℤ) * ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + r - q)) := by
    have hG_sub : ∑ x ∈ S_pos, ((2 : ℤ) ^ (m + k + r - 1 - p x) - (2 : ℤ) ^ k) =
        (r : ℤ) * ((2 : ℤ) ^ (m + k + r - q) - (2 : ℤ) ^ k) := by
      rw [← hG]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x hxS hnot
      have h0 : p x = m + r - 1 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨hxS, hne⟩)
      have he : m + k + r - 1 - p x = k := by omega
      rw [he, sub_self]
    have hneg : ∑ x ∈ S_pos, ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + r - 1 - p x)) =
        -(∑ x ∈ S_pos, ((2 : ℤ) ^ (m + k + r - 1 - p x) - (2 : ℤ) ^ k)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hneg, hG_sub]; ring
  -- Define d = q - (m + r) ≥ 1 and b x = p x - (m + r - 1) ∈ [1, d + 1]
  set d := q - (m + r)
  have hd1 : 1 ≤ d := by omega
  have hq_eq : q = m + r + d := by omega
  -- Divide F-sum by 2 ^ (m + r - 1)
  have hF_scaled : ∑ x ∈ S_pos, ((2 : ℤ) ^ (p x - (m + r - 1)) - 1) =
      (r : ℤ) * ((2 : ℤ) ^ (d + 1) - 2) := by
    have h2pos : (0 : ℤ) < (2 : ℤ) ^ (m + r - 1) := by positivity
    have hmul : (2 : ℤ) ^ (m + r - 1) * ∑ x ∈ S_pos, ((2 : ℤ) ^ (p x - (m + r - 1)) - 1) =
        (2 : ℤ) ^ (m + r - 1) * ((r : ℤ) * ((2 : ℤ) ^ (d + 1) - 2)) := by
      rw [Finset.mul_sum]
      have hlhs : ∑ x ∈ S_pos, (2 : ℤ) ^ (m + r - 1) * ((2 : ℤ) ^ (p x - (m + r - 1)) - 1) =
          ∑ x ∈ S_pos, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + r - 1)) := by
        apply Finset.sum_congr rfl
        intro x hx
        have hpx := (hSpos_prop x hx).1
        rw [mul_sub, mul_one, ← pow_add]
        congr 2; omega
      rw [hlhs, hF_pos]
      have hq1 : (2 : ℤ) ^ q = (2 : ℤ) ^ (m + r - 1) * (2 : ℤ) ^ (d + 1) := by
        rw [← pow_add]; congr 1; omega
      have hmr1 : (2 : ℤ) ^ (m + r) = (2 : ℤ) ^ (m + r - 1) * 2 := by
        conv_lhs => rw [show m + r = (m + r - 1) + 1 by omega]
        rw [pow_succ]
      rw [hq1, hmr1]; ring
    exact mul_left_cancel₀ (ne_of_gt h2pos) hmul
  -- Exact integer identity: 2^k * (2^b - 1) = 2^b * (2^k - 2^(k - b))
  have hterm_id : ∀ x ∈ S_pos,
      (2 : ℤ) ^ k * ((2 : ℤ) ^ (p x - (m + r - 1)) - 1) =
      (2 : ℤ) ^ (p x - (m + r - 1)) * ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + r - 1 - p x)) := by
    intro x hx
    have hpx := hSpos_prop x hx
    have hpow : (2 : ℤ) ^ (p x - (m + r - 1)) * (2 : ℤ) ^ (m + k + r - 1 - p x) = (2 : ℤ) ^ k := by
      rw [← pow_add]; congr 1; omega
    linarith [show (2 : ℤ) ^ (p x - (m + r - 1)) * ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + r - 1 - p x)) =
      (2 : ℤ) ^ k * (2 : ℤ) ^ (p x - (m + r - 1)) -
      (2 : ℤ) ^ (p x - (m + r - 1)) * (2 : ℤ) ^ (m + k + r - 1 - p x) by ring]
  -- Pointwise bound: term_LHS x ≤ term_RHS x
  have hterm_le : ∀ x ∈ S_pos,
      (2 : ℤ) ^ k * ((2 : ℤ) ^ (p x - (m + r - 1)) - 1) ≤
      (2 : ℤ) ^ (d + 1) * ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + r - 1 - p x)) := by
    intro x hx
    rw [hterm_id x hx]
    have hpx := hSpos_prop x hx
    have hdiff_nn : (0 : ℤ) ≤ (2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + r - 1 - p x) := by
      have hlt : (2 : ℤ) ^ (m + k + r - 1 - p x) ≤ (2 : ℤ) ^ k :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hble : (2 : ℤ) ^ (p x - (m + r - 1)) ≤ (2 : ℤ) ^ (d + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact mul_le_mul_of_nonneg_right hble hdiff_nn
  -- Sum of LHS equals sum of RHS
  have hsum_eq :
      ∑ x ∈ S_pos, (2 : ℤ) ^ k * ((2 : ℤ) ^ (p x - (m + r - 1)) - 1) =
      ∑ x ∈ S_pos, (2 : ℤ) ^ (d + 1) * ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + r - 1 - p x)) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, hF_scaled, hG_pos]
    have hpow : (2 : ℤ) ^ (d + 1) * (2 : ℤ) ^ (m + k + r - q) = (2 : ℤ) ^ k * 2 := by
      have : (2 : ℤ) ^ k * 2 = (2 : ℤ) ^ (k + 1) := by rw [pow_succ]
      rw [this, ← pow_add]; congr 1; omega
    have hpow2 : (2 : ℤ) ^ k * (2 : ℤ) ^ (d + 1) = (2 : ℤ) ^ (d + 1) * (2 : ℤ) ^ k := mul_comm _ _
    nlinarith
  -- Equality of sums + pointwise ≤ forces pointwise = for every x ∈ S_pos
  have hsum_diff_zero :
      ∑ x ∈ S_pos, ((2 : ℤ) ^ (d + 1) * ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + r - 1 - p x)) -
        (2 : ℤ) ^ k * ((2 : ℤ) ^ (p x - (m + r - 1)) - 1)) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
  have hall_eq : ∀ x ∈ S_pos, p x - (m + r - 1) = d + 1 := by
    intro x hx
    have hzero : (2 : ℤ) ^ (d + 1) * ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + r - 1 - p x)) -
        (2 : ℤ) ^ k * ((2 : ℤ) ^ (p x - (m + r - 1)) - 1) = 0 := by
      have h := Finset.sum_eq_zero_iff_of_nonneg (fun y hy => sub_nonneg.mpr (hterm_le y hy))
      exact (h.mp hsum_diff_zero) x hx
    rw [hterm_id x hx] at hzero
    have hpx := hSpos_prop x hx
    have hdiff_pos : (0 : ℤ) < (2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + r - 1 - p x) := by
      have hlt : (2 : ℤ) ^ (m + k + r - 1 - p x) < (2 : ℤ) ^ k :=
        pow_lt_pow_right₀ (by norm_num) (by omega)
      linarith
    have hfac : ((2 : ℤ) ^ (d + 1) - (2 : ℤ) ^ (p x - (m + r - 1))) *
        ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + r - 1 - p x)) = 0 := by linarith
    have h2eq : (2 : ℤ) ^ (p x - (m + r - 1)) = (2 : ℤ) ^ (d + 1) := by
      rcases mul_eq_zero.mp hfac with h1 | h2
      · linarith
      · linarith
    have h2eqN : (2 : ℕ) ^ (p x - (m + r - 1)) = (2 : ℕ) ^ (d + 1) := by exact_mod_cast h2eq
    exact Nat.pow_right_injective (by norm_num : 1 < 2) h2eqN
  -- Substitute b_x = d + 1 into hF_scaled: |S_pos| * (2^(d+1) - 1) = r * (2^(d+1) - 2)
  have hF_const : ∑ x ∈ S_pos, ((2 : ℤ) ^ (p x - (m + r - 1)) - 1) =
      (S_pos.card : ℤ) * ((2 : ℤ) ^ (d + 1) - 1) := by
    rw [Finset.sum_congr rfl (fun x hx => by rw [hall_eq x hx]), Finset.sum_const, nsmul_eq_mul]
  rw [hF_const] at hF_scaled
  have hcovZ : (r : ℤ) ≤ (S_pos.card : ℤ) := by exact_mod_cast hcov
  have h2d_pos : (0 : ℤ) < (2 : ℤ) ^ (d + 1) - 1 := by
    have : (1 : ℤ) < (2 : ℤ) ^ (d + 1) := one_lt_pow₀ (by norm_num) (by omega)
    linarith
  have hr_pos : (0 : ℤ) < (r : ℤ) := by positivity
  nlinarith

/-! ### All-r strict shift descent and uniform exponential-m layer vanishing -/

/-- Geometric strict shift descent step: for ALL r ≥ 2, ALL m ≥ 1, ALL k ≥ 2 with
    `2 * (m + r) < 2 * 4^r + r + 1`, any positive (m + r)-subset S ⊆ A (shift d = q - (m + r) ≥ 1)
    contains an (m + r - 1)-subset S.erase x whose exponent satisfies p x ≥ q + 1 (shift ≥ d + 2). -/
theorem shift_strict_descent_step {a m k r : ℕ} (hmk : m + k = a)
    (hm : 1 ≤ m) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (hsize : 2 * (m + r) < 2 * 4 ^ r + r + 1)
    (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ) (hV : Valid a A u v)
    (hprev : ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card < k → u R = 0 ∧ v R = 0)
    (B S : Finset (Fin (2 * a))) (hBsub : B ⊆ Aᶜ) (hBcard : B.card = k)
    (hSsub : S ⊆ A) (hScard : S.card = m + r)
    (q : ℕ) (hq_lo : m + r + 1 ≤ q) (hFq : F a A u (S ∪ B) = (2 : ℤ) ^ q) :
    ∃ x ∈ S, ∃ px : ℕ, q + 1 ≤ px ∧ F a A u ((S.erase x) ∪ B) = (2 : ℤ) ^ px := by
  obtain ⟨q', p, hq'_dich, hp_dich, hF_eq, hG_eq, hFq', _, _, hcover⟩ :=
    r_step_setup hmk hm (by omega) hr A u v hV hprev B S hBsub hBcard hSsub hScard
  have hqq' : q' = q := by
    have h2 : (2 : ℤ) ^ q' = (2 : ℤ) ^ q := by linarith
    have h2N : (2 : ℕ) ^ q' = (2 : ℕ) ^ q := by exact_mod_cast h2
    exact Nat.pow_right_injective (by norm_num : 1 < 2) h2N
  rw [hqq'] at hq'_dich hF_eq hG_eq hFq' hcover
  have hq_hi : q ≤ m + k + r - 1 := by
    rcases hq'_dich with h | h | h <;> omega
  -- S_neg must be empty by r_step_pos_Q_pos_forces_card_ge + hsize
  have hSneg_empty : ∀ x ∈ S, ¬ (p x ≤ m - 1) := by
    intro x hx hneg
    have hQne : (S.filter (fun y => p y ≤ m - 1)).Nonempty :=
      ⟨x, Finset.mem_filter.mpr ⟨hx, hneg⟩⟩
    obtain ⟨hneg_lb, hpos_lb⟩ :=
      r_step_pos_Q_pos_forces_card_ge hm (by omega) hr S q p
        (fun y hy => (hp_dich y hy).1) hq_lo hq_hi hF_eq hG_eq hQne
    have hdisj : Disjoint (S.filter (fun y => p y ≤ m - 1)) (S.filter (fun y => m + r ≤ p y)) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      have h1 := (Finset.mem_filter.mp hy1).2
      have h2 := (Finset.mem_filter.mp hy2).2
      omega
    have hcard_le : (S.filter (fun y => p y ≤ m - 1)).card +
        (S.filter (fun y => m + r ≤ p y)).card ≤ S.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    rw [hScard] at hcard_le
    set Q := (S.filter (fun y => p y ≤ m - 1)).card
    set P := (S.filter (fun y => m + r ≤ p y)).card
    have h2r_pos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
    have h4r : 2 ^ r * 2 ^ r = 4 ^ r := by
      rw [← mul_pow]; norm_num
    have h2Q : 2 * 4 ^ r ≤ 2 * 2 ^ r * Q := by
      have := Nat.mul_le_mul_left (2 * 2 ^ r) hneg_lb
      linarith [show 2 * 2 ^ r * 2 ^ r = 2 * 4 ^ r by linarith]
    have hsum2 : 2 * (2 ^ r - 1) * Q + 2 * Q = 2 * 2 ^ r * Q := by
      have : 2 * (2 ^ r - 1) + 2 = 2 * 2 ^ r := by omega
      calc 2 * (2 ^ r - 1) * Q + 2 * Q
          = (2 * (2 ^ r - 1) + 2) * Q := by ring
        _ = 2 * 2 ^ r * Q := by rw [this]
    omega
  have hp_noneg : ∀ x ∈ S, p x = m + r - 1 ∨ (m + r ≤ p x ∧ p x ≤ m + k + r - 2) := by
    intro x hx
    rcases (hp_dich x hx).1 with hneg | h0 | hpos
    · exact absurd hneg.2 (hSneg_empty x hx)
    · exact Or.inl h0
    · exact Or.inr hpos
  have hcov : r ≤ (S.filter (fun x => p x ≠ m + r - 1)).card := by
    by_contra hlt
    have hqeq : q = m + r := hcover (by omega)
    omega
  obtain ⟨x, hxS, hpx_ge⟩ :=
    r_step_pos_Q_zero_forces_shift_jump hm hk (by omega) S q p hp_noneg hq_lo hq_hi hF_eq hG_eq hcov
  exact ⟨x, hxS, p x, hpx_ge, (hp_dich x hxS).2⟩

/-- Helper: the size condition `2 * (m + r) < 2 * 4^r + r + 1` is preserved when r increases. -/
lemma size_bound_mono {m r0 t : ℕ} (hr0 : 2 ≤ r0)
    (h0 : 2 * (m + r0) < 2 * 4 ^ r0 + r0 + 1) :
    2 * (m + (r0 + t)) < 2 * 4 ^ (r0 + t) + (r0 + t) + 1 := by
  induction t with
  | zero => simpa using h0
  | succ n ih =>
    have h4ge : 16 ≤ 4 ^ (r0 + n) := by
      calc 16 = 4 ^ 2 := by norm_num
        _ ≤ 4 ^ (r0 + n) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpow : 4 ^ (r0 + (n + 1)) = 4 * 4 ^ (r0 + n) := by
      have : r0 + (n + 1) = (r0 + n) + 1 := by omega
      rw [this, pow_succ]; ring
    omega

/-- Iterated shift descent: for any r0 ≥ 2 with `2 * (m + r0) < 2 * 4^r0 + r0 + 1`,
    every positive (m + r0 + t)-subset S ⊆ A satisfies `q + 2 * (t + 1) ≤ m + r0 + t + k - 1`. -/
theorem shift_bound_by_descent {a m k r0 : ℕ} (hmk : m + k = a)
    (hm : 1 ≤ m) (hk : 2 ≤ k) (hr0 : 2 ≤ r0)
    (hsize0 : 2 * (m + r0) < 2 * 4 ^ r0 + r0 + 1)
    (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ) (hV : Valid a A u v)
    (hprev : ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card < k → u R = 0 ∧ v R = 0)
    (B : Finset (Fin (2 * a))) (hBsub : B ⊆ Aᶜ) (hBcard : B.card = k) :
    ∀ t : ℕ, r0 + t ≤ k →
      ∀ S : Finset (Fin (2 * a)), S ⊆ A → S.card = m + (r0 + t) →
      ∀ q : ℕ, m + (r0 + t) + 1 ≤ q → F a A u (S ∪ B) = (2 : ℤ) ^ q →
        q + 2 * (t + 1) ≤ m + (r0 + t) + k - 1 := by
  intro t
  induction t with
  | zero =>
    intro hle S hSsub hScard q hq_lo hFq
    have hScard' : S.card = m + r0 := by simpa using hScard
    have hq_lo' : m + r0 + 1 ≤ q := by simpa using hq_lo
    obtain ⟨x, hxS, px, hpx_ge, hFpx⟩ :=
      shift_strict_descent_step hmk hm hk hr0 hsize0 A u v hV hprev B S hBsub hBcard hSsub hScard' q hq_lo' hFq
    -- Upper bound on px from subcube_exp_dichotomy on S.erase x
    have hcard_er : (S.erase x).card = m + (r0 - 1) := by
      rw [Finset.card_erase_of_mem hxS, hScard']; omega
    obtain ⟨px', hpx'_dich, hFpx', _, _⟩ :=
      subcube_exp_dichotomy hmk hm (by omega) (by omega : 1 ≤ r0 - 1) A u v hV hprev B (S.erase x)
        hBsub hBcard ((Finset.erase_subset x S).trans hSsub) hcard_er
    have hpxeq : px = px' := by
      have h2 : (2 : ℤ) ^ px = (2 : ℤ) ^ px' := by linarith
      have h2N : (2 : ℕ) ^ px = (2 : ℕ) ^ px' := by exact_mod_cast h2
      exact Nat.pow_right_injective (by norm_num : 1 < 2) h2N
    subst hpxeq
    have hpx_hi : px ≤ m + k + (r0 - 1) - 1 := by
      rcases hpx'_dich with h | h | h <;> omega
    omega
  | succ n ih =>
    intro hle S hSsub hScard q hq_lo hFq
    have hsize_n : 2 * (m + (r0 + (n + 1))) < 2 * 4 ^ (r0 + (n + 1)) + (r0 + (n + 1)) + 1 :=
      size_bound_mono hr0 hsize0
    obtain ⟨x, hxS, px, hpx_ge, hFpx⟩ :=
      shift_strict_descent_step hmk hm hk (by omega) hsize_n A u v hV hprev B S hBsub hBcard hSsub hScard q hq_lo hFq
    have hcard_er : (S.erase x).card = m + (r0 + n) := by
      rw [Finset.card_erase_of_mem hxS, hScard]; omega
    have hpx_lo : m + (r0 + n) + 1 ≤ px := by omega
    have hih := ih (by omega) (S.erase x) ((Finset.erase_subset x S).trans hSsub) hcard_er px hpx_lo hFpx
    omega

/-- Consequence at level r = k - 1: whenever k ≥ 2 * r0 - 1 and `2 * (m + r0) < 2 * 4^r0 + r0 + 1`,
    NO (m + k - 1)-subset S ⊆ A lies in the positive branch. -/
theorem no_pos_at_k_minus_one_of_shift_descent {a m k r0 : ℕ} (hmk : m + k = a)
    (hm : 1 ≤ m) (hr0 : 2 ≤ r0) (hk : 2 * r0 - 1 ≤ k)
    (hsize0 : 2 * (m + r0) < 2 * 4 ^ r0 + r0 + 1)
    (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ) (hV : Valid a A u v)
    (hprev : ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card < k → u R = 0 ∧ v R = 0)
    (B S : Finset (Fin (2 * a))) (hBsub : B ⊆ Aᶜ) (hBcard : B.card = k)
    (hSsub : S ⊆ A) (hScard : S.card = m + (k - 1)) :
    ∃ q : ℕ, ((1 ≤ q ∧ q ≤ m - 1) ∨ q = m + (k - 1)) ∧
      F a A u (S ∪ B) = (2 : ℤ) ^ q := by
  obtain ⟨q, hq_dich, hFq, _, _⟩ :=
    subcube_exp_dichotomy hmk hm (by omega) (by omega : 1 ≤ k - 1) A u v hV hprev B S hBsub hBcard hSsub hScard
  have hnot_pos : ¬ (m + (k - 1) + 1 ≤ q) := by
    intro hq_lo
    set t := k - 1 - r0
    have hrt : r0 + t = k - 1 := by omega
    have hbound := shift_bound_by_descent hmk hm (by omega) hr0 hsize0 A u v hV hprev B hBsub hBcard
      t (by omega) S hSsub (by rwa [hrt]) q (by rwa [hrt]) hFq
    omega
  refine ⟨q, ?_, hFq⟩
  rcases hq_dich with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd h.1 hnot_pos

/-- Uniform exponential-m all-k layer vanishing: for EVERY r0 ≥ 2, EVERY 1 ≤ m with
    `2 * (m + r0) < 2 * 4^r0 + r0 + 1`, and EVERY k ≥ 2 * r0 - 1 (no upper bound on k or r0!),
    layer (m, k) vanishes completely: u T = 0 ∧ v T = 0. -/
theorem uv_eq_zero_of_exp_bound {a m k r0 : ℕ} (hmk : m + k = a)
    (hm : 1 ≤ m) (hr0 : 2 ≤ r0) (hk : 2 * r0 - 1 ≤ k)
    (hsize0 : 2 * (m + r0) < 2 * 4 ^ r0 + r0 + 1)
    (A : Finset (Fin (2 * a))) (hA : A.card = a)
    (u v : Finset (Fin (2 * a)) → ℤ) (hV : Valid a A u v)
    (hprev : ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card < k → u R = 0 ∧ v R = 0)
    (T : Finset (Fin (2 * a))) (hT : T.card = a) (hTk : (T ∩ Aᶜ).card = k) :
    u T = 0 ∧ v T = 0 := by
  set TA := T ∩ A
  set B := T ∩ Aᶜ
  have hTA_card : TA.card = m := by
    have h := card_inter_add_compl a A T
    change TA.card + B.card = T.card at h
    omega
  have hTA_sub : TA ⊆ A := Finset.inter_subset_right
  have hB_sub : B ⊆ Aᶜ := Finset.inter_subset_right
  have hT_eq : TA ∪ B = T := by
    ext z; simp only [TA, B, Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
  have hA_card : A.card = m + k := by omega
  obtain ⟨q, p, hq_dich, hp_dich, hF_eq, hG_eq, _, _, hq_zero, _⟩ :=
    r_step_setup hmk hm (by omega) (by omega : 2 ≤ k) A u v hV hprev B A hB_sub hTk (Finset.Subset.refl A) hA_card
  -- Every (m + k - 1)-subset A.erase x has no positive branch by no_pos_at_k_minus_one_of_shift_descent
  have hp_nopos : ∀ x ∈ A, (1 ≤ p x ∧ p x ≤ m - 1) ∨ p x = m + k - 1 := by
    intro x hx
    have hcard_er : (A.erase x).card = m + (k - 1) := by
      rw [Finset.card_erase_of_mem hx, hA_card]; omega
    obtain ⟨px', hpx'_dich, hFpx'⟩ :=
      no_pos_at_k_minus_one_of_shift_descent hmk hm hr0 hk hsize0 A u v hV hprev B (A.erase x)
        hB_sub hTk (Finset.erase_subset x A) hcard_er
    have hFpx : F a A u ((A.erase x) ∪ B) = (2 : ℤ) ^ (p x) := (hp_dich x hx).2
    have h2eq : (2 : ℤ) ^ (p x) = (2 : ℤ) ^ px' := by linarith
    have h2eqN : (2 : ℕ) ^ (p x) = (2 : ℕ) ^ px' := by exact_mod_cast h2eq
    have heq : p x = px' := Nat.pow_right_injective (by norm_num : 1 < 2) h2eqN
    rw [heq]
    rcases hpx'_dich with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  have hq_eq : q = m + k := by
    rcases hq_dich with hneg | hzero | hpos
    · exact absurd (r_step_arith_no_neg_of_no_pos_sub (k := k) hm (by omega) (by omega : 3 ≤ k)
        A q p (by simpa using hp_nopos) hneg.1 hneg.2 (by simpa using hF_eq) (by simpa using hG_eq)) False.elim
    · exact hzero
    · exact absurd (r_step_arith_no_pos_of_no_pos_sub (k := k) hm (by omega) (by omega : 2 ≤ k)
        A q p (by simpa using hp_nopos) hpos.1 hpos.2 (by simpa using hG_eq)) False.elim
  have hTA_mem : TA ∈ A.powersetCard m :=
    Finset.mem_powersetCard.mpr ⟨hTA_sub, hTA_card⟩
  have hres := hq_zero hq_eq TA hTA_mem
  rwa [hT_eq] at hres

/-- Multi-layer consequence for ANY a ≥ 3 and ANY r0 ≥ 2 with `2 * a < 2 * 4^r0 + r0 + 1`:
    given vanishing of the logarithmic strip `k < 2 * r0 - 1`, ALL remaining layers
    `2 * r0 - 1 ≤ k < a` vanish uniformly in one strong induction. -/
theorem all_layers_ge_two_r0_minus_one_zero {a r0 : ℕ} (hr0 : 2 ≤ r0)
    (ha_ub : 2 * a < 2 * 4 ^ r0 + r0 + 1)
    (A : Finset (Fin (2 * a))) (hA : A.card = a)
    (u v : Finset (Fin (2 * a)) → ℤ) (hV : Valid a A u v)
    (hsmall : ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card < 2 * r0 - 1 → u R = 0 ∧ v R = 0) :
    ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card < a → u R = 0 ∧ v R = 0 := by
  suffices h : ∀ k : ℕ, k < a →
      ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card = k → u R = 0 ∧ v R = 0 by
    intro R hR hlt
    exact h (R ∩ Aᶜ).card hlt R hR rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hka R hR hRk
    by_cases hlt : k < 2 * r0 - 1
    · exact hsmall R hR (by omega)
    · have hk_ge : 2 * r0 - 1 ≤ k := by omega
      have hprev : ∀ R' : Finset (Fin (2 * a)), R'.card = a → (R' ∩ Aᶜ).card < k →
          u R' = 0 ∧ v R' = 0 := fun R' hR' hlt' => ih (R' ∩ Aᶜ).card hlt' (by omega) R' hR' rfl
      have hsize : 2 * ((a - k) + r0) < 2 * 4 ^ r0 + r0 + 1 := by omega
      exact uv_eq_zero_of_exp_bound (m := a - k) (k := k) (r0 := r0)
        (by omega) (by omega) hr0 hk_ge hsize A hA u v hV hprev R hR hRk

end BalancedPolyShiftDescent
