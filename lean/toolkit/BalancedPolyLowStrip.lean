import Mathlib

/-!
# Unconditional m-free Q > 0 exclusion for k = 3, 4, 5, 6 (and 8, 10, 12) and complete 3 ≤ a ≤ 261 rigidity for d3cc2a9dd8f7

Toolkit brick 2jr extending brick 2jq (BalancedPolyShiftDescent.lean) for row d3cc2a9dd8f7
(piece 4 of 4 of certified cut 584ac8c5435e, L2 t0 30p, defs none).

## Overview

Brick 2jq proved uniform exponential-m layer vanishing `uv_eq_zero_of_exp_bound` for all
`k ≥ 2 * r_0 - 1` with `2 * (m + r_0) < 2 * 4^r_0 + r_0 + 1`, leaving the logarithmic small-k
strip `3 ≤ k ≤ 2 * r_0 - 2` (first open layer `m = 17, k = 3`; complete rigidity stopped at
`a ≤ 19` in brick 2jo).

This brick proves a 35-line pure-integer **m-independent** `Q > 0` exclusion theorem
(`r_step_pos_Q_pos_uncond_contra`):

1. **Exact pure-integer m-free Q > 0 exclusion** (`r_step_pos_Q_pos_uncond_contra`):
   for ALL `m ≥ 1, k ≥ 1, r ≥ 2`, on any positive `(m + r)`-subset `S` with shift
   `d = q - (m + r) ≥ 1`, every `x ∈ S_pos` satisfies the pure-integer inequality
   `2^(m+r-1) * (2^k - 2^(m+k+r-1-p x)) ≤ 2^(k-1) * (2^(p x) - 2^(m+r-1))` (since `p x ≥ m + r`).
   Combining this with the F-sum, G-sum, and `2^(m+r-1) ∣ ∑_{S_neg} 2^(p x)` (`|S_neg| ≥ 2^r * K`,
   `K ≥ 1`) forces
   `((2^r - 1) * (2^(r+1) - 1)) * K < 2 * r * (2^d - 1)`
   with **ZERO dependence on m**. Hence `S_neg = ∅` unconditionally whenever
   `2 * r * (2^d - 1) ≤ (2^r - 1) * (2^(r+1) - 1)`.
2. **Unconditional m-free shift descent** (`uv_eq_zero_of_uncond_descent`):
   for ANY `k ≥ 3` and `r_0 ≥ 2` with `2 * r_0 ≤ k + 1` and
   `∀ r ∈ [r_0, k - 1], 2 * r * (2^(k - 1) - 1) ≤ (2^r - 1) * (2^(r+1) - 1)`,
   layer `k` vanishes for **ALL `m ≥ 1`** (all `a` to `∞`) once layers `< k` vanish.
3. **Complete low-strip closure `k = 3, 4, 5, 6` for ALL `a`** (`all_zero_of_k_le_six`):
   - `k = 3` (`r_0 = 2`: `12 ≤ 21`),
   - `k = 4` (`r_0 = 3`: `42 ≤ 105`),
   - `k = 5` (`r_0 = 3`: `90 ≤ 105`),
   - `k = 6` (`r_0 = 4`: `248 ≤ 465`),
   plus conditional closure of `k = 8, 10, 12` (`r_0 = 5, 6, 7`: `1270 ≤ 1953`, `6132 ≤ 8001`,
   `28658 ≤ 32385`) for ALL `m ≥ 1`.
4. **Complete rigidity of d3cc2a9dd8f7 for ALL `3 ≤ a ≤ 261`** (`all_zero_of_a_le_261`,
   `no_neg_u_of_a_le_261`): combining `k = 0..6` (all `a`) with `uv_eq_zero_of_exp_bound`
   at `r_0 = 4` (`2 * (m + 4) < 517`, i.e. `m ≤ 254`, so `a = m + k ≤ 261` for `k ≥ 7`).
   First open layer jumps from `(m = 17, k = 3)` to `(m = 255, k = 7)` (with exact break-test
   single-level `Q > 0` witness at `r = 4, k = 7, d = 6, |S_neg| = 16, |S_pos| = 481, |S| = 497`).

Created with AI assistance.
-/

namespace BalancedPolyLowStrip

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


/-! ### Unconditional m-free Q > 0 exclusion and low-strip closure (k = 3, 4, 5, 6) -/

/-- Exact pure-integer m-independent Q > 0 exclusion:
    if `2 * r * (2 ^ (q - (m + r)) - 1) ≤ (2 ^ r - 1) * (2 ^ (r + 1) - 1)`,
    then `S_neg` cannot be nonempty, with ZERO upper bound on `m`. -/
theorem r_step_pos_Q_pos_uncond_contra {α : Type*} [DecidableEq α] {m k r : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hr : 2 ≤ r)
    (S : Finset α) (q : ℕ) (p : α → ℕ)
    (hp : ∀ x ∈ S, (1 ≤ p x ∧ p x ≤ m - 1) ∨ p x = m + r - 1 ∨
      (m + r ≤ p x ∧ p x ≤ m + k + r - 2))
    (hq_lo : m + r + 1 ≤ q) (_hq_hi : q ≤ m + k + r - 1)
    (hF : ∑ x ∈ S, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + r - 1)) =
      (r : ℤ) * ((2 : ℤ) ^ q - (2 : ℤ) ^ (m + r)))
    (hG : ∑ x ∈ S, ((2 : ℤ) ^ (m + k + r - 1 - p x) - (2 : ℤ) ^ k) =
      (r : ℤ) * ((2 : ℤ) ^ (m + k + r - q) - (2 : ℤ) ^ k))
    (hQ_ne : (S.filter (fun x => p x ≤ m - 1)).Nonempty)
    (hbound : 2 * r * (2 ^ (q - (m + r)) - 1) ≤ (2 ^ r - 1) * (2 ^ (r + 1) - 1)) : False := by
  let S_neg := S.filter (fun x => p x ≤ m - 1)
  let S_pos := S.filter (fun x => m + r ≤ p x)
  set d := q - (m + r)
  have hd1 : 1 ≤ d := by omega
  have hq_eq : q = m + r + d := by omega
  have hdisj : Disjoint S_neg S_pos := Finset.disjoint_left.mpr fun x h1 h2 => by
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  have hsub : S_neg ∪ S_pos ⊆ S := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hF_split : ∑ x ∈ S_neg, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + r - 1)) +
      ∑ x ∈ S_pos, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + r - 1)) =
      (r : ℤ) * ((2 : ℤ) ^ q - (2 : ℤ) ^ (m + r)) := by
    rw [← Finset.sum_union hdisj, ← hF]
    apply Finset.sum_subset hsub
    intro x hxS hnot
    have h1 : ¬ p x ≤ m - 1 := fun h => hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxS, h⟩))
    have h2 : ¬ m + r ≤ p x := fun h => hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxS, h⟩))
    rcases hp x hxS with hneg | h0 | hpos
    · exact absurd hneg.2 h1
    · rw [h0, sub_self]
    · exact absurd hpos.1 h2
  have hG_split : ∑ x ∈ S_neg, ((2 : ℤ) ^ (m + k + r - 1 - p x) - (2 : ℤ) ^ k) +
      ∑ x ∈ S_pos, ((2 : ℤ) ^ (m + k + r - 1 - p x) - (2 : ℤ) ^ k) =
      (r : ℤ) * ((2 : ℤ) ^ (m + k + r - q) - (2 : ℤ) ^ k) := by
    rw [← Finset.sum_union hdisj, ← hG]
    apply Finset.sum_subset hsub
    intro x hxS hnot
    have h1 : ¬ p x ≤ m - 1 := fun h => hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxS, h⟩))
    have h2 : ¬ m + r ≤ p x := fun h => hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxS, h⟩))
    rcases hp x hxS with hneg | h0 | hpos
    · exact absurd hneg.2 h1
    · have he : m + k + r - 1 - p x = k := by omega
      rw [he, sub_self]
    · exact absurd hpos.1 h2
  have hdvd_sum : (2 : ℤ) ^ (m + r - 1) ∣ ∑ x ∈ S_neg, (2 : ℤ) ^ (p x) := by
    have hdvd_pos : (2 : ℤ) ^ (m + r - 1) ∣ ∑ x ∈ S_pos, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + r - 1)) := by
      apply Finset.dvd_sum
      intro x hx
      have hpx := (Finset.mem_filter.mp hx).2
      exact dvd_sub (pow_dvd_pow (2 : ℤ) (by omega)) (dvd_refl _)
    have hdvd_rhs : (2 : ℤ) ^ (m + r - 1) ∣ (r : ℤ) * ((2 : ℤ) ^ q - (2 : ℤ) ^ (m + r)) :=
      dvd_mul_of_dvd_right (dvd_sub (pow_dvd_pow (2 : ℤ) (by omega)) (pow_dvd_pow (2 : ℤ) (by omega))) _
    have hdvd_neg : (2 : ℤ) ^ (m + r - 1) ∣ ∑ x ∈ S_neg, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + r - 1)) := by
      have heq : ∑ x ∈ S_neg, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + r - 1)) =
          (r : ℤ) * ((2 : ℤ) ^ q - (2 : ℤ) ^ (m + r)) -
          ∑ x ∈ S_pos, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + r - 1)) := by linarith only [hF_split]
      rw [heq]; exact dvd_sub hdvd_rhs hdvd_pos
    have hrewrite : ∑ x ∈ S_neg, (2 : ℤ) ^ (p x) =
        ∑ x ∈ S_neg, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + r - 1)) +
        (S_neg.card : ℤ) * (2 : ℤ) ^ (m + r - 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    rw [hrewrite]
    exact dvd_add hdvd_neg (dvd_mul_left _ _)
  obtain ⟨K, hK_eq⟩ := hdvd_sum
  have hK_pos : 1 ≤ K := by
    have hsum_pos : (0 : ℤ) < ∑ x ∈ S_neg, (2 : ℤ) ^ (p x) :=
      Finset.sum_pos (fun x _ => pow_two_int_pos (p x)) hQ_ne
    have h2pos : (0 : ℤ) < (2 : ℤ) ^ (m + r - 1) := pow_two_int_pos _
    nlinarith only [hsum_pos, h2pos, hK_eq]
  have hQ_ge_K : (2 : ℤ) ^ r * K ≤ (S_neg.card : ℤ) := by
    have hsum_ub : ∑ x ∈ S_neg, (2 : ℤ) ^ (p x) ≤ (S_neg.card : ℤ) * (2 : ℤ) ^ (m - 1) := by
      calc ∑ x ∈ S_neg, (2 : ℤ) ^ (p x)
          ≤ ∑ _x ∈ S_neg, (2 : ℤ) ^ (m - 1) := Finset.sum_le_sum fun x hx =>
            pow_le_pow_right₀ (by norm_num) (Finset.mem_filter.mp hx).2
        _ = (S_neg.card : ℤ) * (2 : ℤ) ^ (m - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hpow : (2 : ℤ) ^ (m + r - 1) = (2 : ℤ) ^ r * (2 : ℤ) ^ (m - 1) := by
      rw [← pow_add]; congr 1; omega
    have h2m1 : (0 : ℤ) < (2 : ℤ) ^ (m - 1) := pow_two_int_pos _
    have hle : (2 : ℤ) ^ r * K * (2 : ℤ) ^ (m - 1) ≤ (S_neg.card : ℤ) * (2 : ℤ) ^ (m - 1) := by
      rw [hK_eq, hpow] at hsum_ub; linarith only [hsum_ub]
    exact le_of_mul_le_mul_right hle h2m1
  have hpos_pt : ∀ x ∈ S_pos,
      (2 : ℤ) ^ (m + r - 1) * ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + r - 1 - p x)) ≤
      (2 : ℤ) ^ (k - 1) * ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + r - 1)) := by
    intro x hx
    have hxS := (Finset.mem_filter.mp hx).1
    have hpx_lo := (Finset.mem_filter.mp hx).2
    have hpx_hi : p x ≤ m + k + r - 2 := by
      rcases hp x hxS with hneg | h0 | hpos
      · omega
      · omega
      · exact hpos.2
    set b := p x - (m + r - 1)
    have hF_fac : (2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + r - 1) =
        (2 : ℤ) ^ (m + r - 1) * ((2 : ℤ) ^ b - 1) := by
      rw [mul_sub, mul_one, ← pow_add]; congr 2; omega
    have hG_fac : (2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + r - 1 - p x) =
        (2 : ℤ) ^ (k - b) * ((2 : ℤ) ^ b - 1) := by
      rw [mul_sub, mul_one, ← pow_add]
      have he1 : k - b + b = k := by omega
      have he2 : m + k + r - 1 - p x = k - b := by omega
      rw [he1, he2]
    rw [hF_fac, hG_fac]
    have hkb_le : (2 : ℤ) ^ (k - b) ≤ (2 : ℤ) ^ (k - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h2b_nn : (0 : ℤ) ≤ (2 : ℤ) ^ b - 1 := by
      have : (1 : ℤ) ≤ (2 : ℤ) ^ b := by
        have := pow_le_pow_right₀ (a := (2 : ℤ)) (by norm_num) (Nat.zero_le b); simpa using this
      linarith
    have hprod_nn : (0 : ℤ) ≤ (2 : ℤ) ^ (m + r - 1) * ((2 : ℤ) ^ b - 1) :=
      mul_nonneg (le_of_lt (pow_two_int_pos _)) h2b_nn
    have hmul := mul_le_mul_of_nonneg_right hkb_le hprod_nn
    linarith only [hmul]
  have hpos_sum_le :
      (2 : ℤ) ^ (m + r - 1) * ∑ x ∈ S_pos, ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + r - 1 - p x)) ≤
      (2 : ℤ) ^ (k - 1) * ∑ x ∈ S_pos, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + r - 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum hpos_pt
  have hG_neg_lb : (S_neg.card : ℤ) * (((2 : ℤ) ^ r - 1) * (2 : ℤ) ^ k) ≤
      ∑ x ∈ S_neg, ((2 : ℤ) ^ (m + k + r - 1 - p x) - (2 : ℤ) ^ k) := by
    calc (S_neg.card : ℤ) * (((2 : ℤ) ^ r - 1) * (2 : ℤ) ^ k)
        = ∑ _x ∈ S_neg, (((2 : ℤ) ^ r - 1) * (2 : ℤ) ^ k) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ S_neg, ((2 : ℤ) ^ (m + k + r - 1 - p x) - (2 : ℤ) ^ k) := by
          apply Finset.sum_le_sum; intro x hx
          have hpx := (Finset.mem_filter.mp hx).2
          have hpow : (2 : ℤ) ^ r * (2 : ℤ) ^ k ≤ (2 : ℤ) ^ (m + k + r - 1 - p x) := by
            rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
          linarith only [hpow]
  have hF_pos_eq : ∑ x ∈ S_pos, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + r - 1)) =
      (r : ℤ) * ((2 : ℤ) ^ q - (2 : ℤ) ^ (m + r)) +
      ((S_neg.card : ℤ) - K) * (2 : ℤ) ^ (m + r - 1) := by
    have hneg_sum : ∑ x ∈ S_neg, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + r - 1)) =
        (K - (S_neg.card : ℤ)) * (2 : ℤ) ^ (m + r - 1) := by
      rw [Finset.sum_sub_distrib, hK_eq, Finset.sum_const, nsmul_eq_mul]; ring
    linarith only [hF_split, hneg_sum]
  have hG_pos_eq : ∑ x ∈ S_pos, ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + r - 1 - p x)) =
      ∑ x ∈ S_neg, ((2 : ℤ) ^ (m + k + r - 1 - p x) - (2 : ℤ) ^ k) +
      (r : ℤ) * ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + r - q)) := by
    have hneg : ∑ x ∈ S_pos, ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + r - 1 - p x)) =
        -(∑ x ∈ S_pos, ((2 : ℤ) ^ (m + k + r - 1 - p x) - (2 : ℤ) ^ k)) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    linarith only [hG_split, hneg]
  have hGrhs_pos : (0 : ℤ) < (r : ℤ) * ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + r - q)) := by
    have hlt : (2 : ℤ) ^ (m + k + r - q) < (2 : ℤ) ^ k :=
      pow_lt_pow_right₀ (by norm_num) (by omega)
    have hrpos : (0 : ℤ) < (r : ℤ) := by positivity
    exact mul_pos hrpos (sub_pos.mpr hlt)
  set M := (2 : ℤ) ^ (m + k + r - 2)
  have hMpos : (0 : ℤ) < M := pow_two_int_pos _
  have hM_mul1 : (2 : ℤ) ^ (m + r - 1) * (2 : ℤ) ^ k = 2 * M := by
    rw [← pow_add]
    calc (2 : ℤ) ^ (m + r - 1 + k) = (2 : ℤ) ^ ((m + k + r - 2) + 1) := by congr 1; omega
      _ = 2 * M := by rw [pow_succ]; ring
  have hM_mul2 : (2 : ℤ) ^ (k - 1) * (2 : ℤ) ^ (m + r - 1) = M := by
    rw [← pow_add]; congr 1; omega
  have hM_mul3 : (2 : ℤ) ^ (k - 1) * ((2 : ℤ) ^ q - (2 : ℤ) ^ (m + r)) =
      2 * ((2 : ℤ) ^ d - 1) * M := by
    have hq_fac : (2 : ℤ) ^ q - (2 : ℤ) ^ (m + r) = (2 : ℤ) ^ (m + r) * ((2 : ℤ) ^ d - 1) := by
      rw [mul_sub, mul_one, ← pow_add, hq_eq]
    have hpow : (2 : ℤ) ^ (k - 1) * (2 : ℤ) ^ (m + r) = 2 * M := by
      rw [← pow_add]
      calc (2 : ℤ) ^ (k - 1 + (m + r)) = (2 : ℤ) ^ ((m + k + r - 2) + 1) := by congr 1; omega
        _ = 2 * M := by rw [pow_succ]; ring
    rw [hq_fac]
    calc (2 : ℤ) ^ (k - 1) * ((2 : ℤ) ^ (m + r) * ((2 : ℤ) ^ d - 1))
        = ((2 : ℤ) ^ (k - 1) * (2 : ℤ) ^ (m + r)) * ((2 : ℤ) ^ d - 1) := by ring
      _ = (2 * M) * ((2 : ℤ) ^ d - 1) := by rw [hpow]
      _ = 2 * ((2 : ℤ) ^ d - 1) * M := by ring
  have h2mr_pos : (0 : ℤ) < (2 : ℤ) ^ (m + r - 1) := pow_two_int_pos _
  have hstrict_M : (S_neg.card : ℤ) * (((2 : ℤ) ^ r - 1) * (2 * M)) <
      (r : ℤ) * (2 * ((2 : ℤ) ^ d - 1) * M) + ((S_neg.card : ℤ) - K) * M := by
    have h1 : (S_neg.card : ℤ) * (((2 : ℤ) ^ r - 1) * (2 * M)) ≤
        (2 : ℤ) ^ (m + r - 1) * ∑ x ∈ S_neg, ((2 : ℤ) ^ (m + k + r - 1 - p x) - (2 : ℤ) ^ k) := by
      calc (S_neg.card : ℤ) * (((2 : ℤ) ^ r - 1) * (2 * M))
          = (2 : ℤ) ^ (m + r - 1) * ((S_neg.card : ℤ) * (((2 : ℤ) ^ r - 1) * (2 : ℤ) ^ k)) := by
            rw [← hM_mul1]; ring
        _ ≤ (2 : ℤ) ^ (m + r - 1) * ∑ x ∈ S_neg, ((2 : ℤ) ^ (m + k + r - 1 - p x) - (2 : ℤ) ^ k) :=
            mul_le_mul_of_nonneg_left hG_neg_lb (le_of_lt h2mr_pos)
    have h2 : (2 : ℤ) ^ (m + r - 1) * ∑ x ∈ S_neg, ((2 : ℤ) ^ (m + k + r - 1 - p x) - (2 : ℤ) ^ k) <
        (2 : ℤ) ^ (m + r - 1) * ∑ x ∈ S_pos, ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + r - 1 - p x)) := by
      rw [hG_pos_eq, mul_add]
      have : 0 < (2 : ℤ) ^ (m + r - 1) * ((r : ℤ) * ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + r - q))) :=
        mul_pos h2mr_pos hGrhs_pos
      linarith only [this]
    have h3 : (2 : ℤ) ^ (k - 1) * ∑ x ∈ S_pos, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + r - 1)) =
        (r : ℤ) * (2 * ((2 : ℤ) ^ d - 1) * M) + ((S_neg.card : ℤ) - K) * M := by
      rw [hF_pos_eq, mul_add]
      have ha : (2 : ℤ) ^ (k - 1) * ((r : ℤ) * ((2 : ℤ) ^ q - (2 : ℤ) ^ (m + r))) =
          (r : ℤ) * (2 * ((2 : ℤ) ^ d - 1) * M) := by
        calc (2 : ℤ) ^ (k - 1) * ((r : ℤ) * ((2 : ℤ) ^ q - (2 : ℤ) ^ (m + r)))
            = (r : ℤ) * ((2 : ℤ) ^ (k - 1) * ((2 : ℤ) ^ q - (2 : ℤ) ^ (m + r))) := by ring
          _ = (r : ℤ) * (2 * ((2 : ℤ) ^ d - 1) * M) := by rw [hM_mul3]
      have hb : (2 : ℤ) ^ (k - 1) * (((S_neg.card : ℤ) - K) * (2 : ℤ) ^ (m + r - 1)) =
          ((S_neg.card : ℤ) - K) * M := by
        calc (2 : ℤ) ^ (k - 1) * (((S_neg.card : ℤ) - K) * (2 : ℤ) ^ (m + r - 1))
            = ((S_neg.card : ℤ) - K) * ((2 : ℤ) ^ (k - 1) * (2 : ℤ) ^ (m + r - 1)) := by ring
          _ = ((S_neg.card : ℤ) - K) * M := by rw [hM_mul2]
      rw [ha, hb]
    linarith only [h1, h2, hpos_sum_le, h3]
  have hstrict : (S_neg.card : ℤ) * ((2 : ℤ) ^ (r + 1) - 3) + K < 2 * (r : ℤ) * ((2 : ℤ) ^ d - 1) := by
    have h2r1 : (2 : ℤ) ^ (r + 1) = 2 * (2 : ℤ) ^ r := by rw [pow_succ]; ring
    have hfac : ((S_neg.card : ℤ) * ((2 : ℤ) ^ (r + 1) - 3) + K) * M <
        (2 * (r : ℤ) * ((2 : ℤ) ^ d - 1)) * M := by
      have hl : ((S_neg.card : ℤ) * ((2 : ℤ) ^ (r + 1) - 3) + K) * M =
          (S_neg.card : ℤ) * (((2 : ℤ) ^ r - 1) * (2 * M)) - ((S_neg.card : ℤ) - K) * M := by
        rw [h2r1]; ring
      have hr' : (2 * (r : ℤ) * ((2 : ℤ) ^ d - 1)) * M = (r : ℤ) * (2 * ((2 : ℤ) ^ d - 1) * M) := by ring
      linarith only [hstrict_M, hl, hr']
    exact lt_of_mul_lt_mul_right hfac (le_of_lt hMpos)
  have hcoeff_nn : (0 : ℤ) ≤ (2 : ℤ) ^ (r + 1) - 3 := by
    have h4 : (4 : ℤ) ≤ (2 : ℤ) ^ (r + 1) := by
      calc (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
        _ ≤ (2 : ℤ) ^ (r + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith only [h4]
  have hlb_K : ((2 : ℤ) ^ r - 1) * ((2 : ℤ) ^ (r + 1) - 1) * K ≤
      (S_neg.card : ℤ) * ((2 : ℤ) ^ (r + 1) - 3) + K := by
    have h1 := mul_le_mul_of_nonneg_right hQ_ge_K hcoeff_nn
    have h2r1 : (2 : ℤ) ^ (r + 1) = 2 * (2 : ℤ) ^ r := by rw [pow_succ]; ring
    have hid : ((2 : ℤ) ^ r - 1) * ((2 : ℤ) ^ (r + 1) - 1) * K =
        (2 : ℤ) ^ r * K * ((2 : ℤ) ^ (r + 1) - 3) + K := by rw [h2r1]; ring
    linarith only [h1, hid]
  have hprod_nn : (0 : ℤ) ≤ ((2 : ℤ) ^ r - 1) * ((2 : ℤ) ^ (r + 1) - 1) := by
    have h1 : (1 : ℤ) ≤ (2 : ℤ) ^ r := by
      have := pow_le_pow_right₀ (a := (2 : ℤ)) (by norm_num) (Nat.zero_le r); simpa using this
    have h2 : (1 : ℤ) ≤ (2 : ℤ) ^ (r + 1) := by
      have := pow_le_pow_right₀ (a := (2 : ℤ)) (by norm_num) (Nat.zero_le (r + 1)); simpa using this
    exact mul_nonneg (by linarith) (by linarith)
  have hlb_1 : ((2 : ℤ) ^ r - 1) * ((2 : ℤ) ^ (r + 1) - 1) ≤
      ((2 : ℤ) ^ r - 1) * ((2 : ℤ) ^ (r + 1) - 1) * K := by
    calc ((2 : ℤ) ^ r - 1) * ((2 : ℤ) ^ (r + 1) - 1)
        = ((2 : ℤ) ^ r - 1) * ((2 : ℤ) ^ (r + 1) - 1) * 1 := (mul_one _).symm
      _ ≤ ((2 : ℤ) ^ r - 1) * ((2 : ℤ) ^ (r + 1) - 1) * K :=
          mul_le_mul_of_nonneg_left hK_pos hprod_nn
  have hboundZ : (2 : ℤ) * (r : ℤ) * ((2 : ℤ) ^ d - 1) ≤
      ((2 : ℤ) ^ r - 1) * ((2 : ℤ) ^ (r + 1) - 1) := by
    have h1 : (1 : ℕ) ≤ 2 ^ d := Nat.one_le_two_pow
    have h2 : (1 : ℕ) ≤ 2 ^ r := Nat.one_le_two_pow
    have h3 : (1 : ℕ) ≤ 2 ^ (r + 1) := Nat.one_le_two_pow
    have hZ : ((2 * r * (2 ^ d - 1) : ℕ) : ℤ) ≤ (((2 ^ r - 1) * (2 ^ (r + 1) - 1) : ℕ) : ℤ) := by
      exact_mod_cast hbound
    push_cast [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3] at hZ
    exact hZ
  linarith only [hstrict, hlb_K, hlb_1, hboundZ]

/-- Unconditional r = 3, Q = 0 positive-branch exclusion (ALL m ≥ 1, ALL k ≥ 3, NO upper bound on m). -/

private lemma pow_two_ne_three_mul_pow_two (u v : ℕ) (h : (2 : ℤ) ^ u = 3 * (2 : ℤ) ^ v) : False := by
  have hN : (2 : ℕ) ^ u = 3 * (2 : ℕ) ^ v := by exact_mod_cast h
  have hle : v ≤ u := by
    by_contra hlt; push Not at hlt
    have : (2 : ℕ) ^ u < (2 : ℕ) ^ v := Nat.pow_lt_pow_right (by norm_num) hlt
    omega
  have h2 : (2 : ℕ) ^ (u - v) * (2 : ℕ) ^ v = 3 * (2 : ℕ) ^ v := by
    rw [← pow_add, Nat.sub_add_cancel hle, hN]
  have h3 : (2 : ℕ) ^ (u - v) = 3 := Nat.eq_of_mul_eq_mul_right (by positivity) h2
  rcases Nat.eq_zero_or_pos (u - v) with h0 | hpos
  · rw [h0] at h3; norm_num at h3
  · have : 2 ∣ (2 : ℕ) ^ (u - v) := dvd_pow_self 2 (by omega)
    rw [h3] at this; omega

theorem r3_Q0_no_pos {α : Type*} [DecidableEq α] {m k : ℕ}
    (hm : 1 ≤ m) (hk : 3 ≤ k)
    (S : Finset α) (q : ℕ) (p : α → ℕ)
    (hp : ∀ x ∈ S, (1 ≤ p x ∧ p x ≤ m - 1) ∨ p x = m + 2 ∨ (m + 3 ≤ p x ∧ p x ≤ m + k + 1))
    (hq_lo : m + 4 ≤ q) (hq_hi : q ≤ m + k + 2)
    (hF : ∑ x ∈ S, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 2)) =
      (3 : ℤ) * ((2 : ℤ) ^ q - (2 : ℤ) ^ (m + 3)))
    (hG : ∑ x ∈ S, ((2 : ℤ) ^ (m + k + 2 - p x) - (2 : ℤ) ^ k) =
      (3 : ℤ) * ((2 : ℤ) ^ (m + k + 3 - q) - (2 : ℤ) ^ k))
    (hcover : 3 ≤ (S.filter (fun x => p x ≠ m + 2)).card)
    (hQ : ¬ (S.filter (fun x => p x ≤ m - 1)).Nonempty) : False := by
  let S_neg := S.filter (fun x => p x ≤ m - 1)
  let S_pos := S.filter (fun x => m + 3 ≤ p x)
  rw [Finset.not_nonempty_iff_eq_empty] at hQ
  change S_neg = ∅ at hQ
  have hnz_eq : S.filter (fun x => p x ≠ m + 2) = S_pos := by
    ext x
    simp only [S_pos, Finset.mem_filter]
    constructor
    · rintro ⟨hx, hne⟩
      rcases hp x hx with h | h | h
      · have : x ∈ S_neg := Finset.mem_filter.mpr ⟨hx, h.2⟩
        rw [hQ] at this; exact absurd this (Finset.notMem_empty x)
      · exact absurd h hne
      · exact ⟨hx, h.1⟩
    · rintro ⟨hx, hge⟩; exact ⟨hx, by omega⟩
  rw [hnz_eq] at hcover
  -- Restrict F and G sums to S_pos
  have hF_pos : ∑ x ∈ S_pos, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 2)) =
      (3 : ℤ) * ((2 : ℤ) ^ q - (2 : ℤ) ^ (m + 3)) := by
    rw [← hF]; apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x hx hnot
    rcases hp x hx with h | h | h
    · have : x ∈ S_neg := Finset.mem_filter.mpr ⟨hx, h.2⟩
      rw [hQ] at this; exact absurd this (Finset.notMem_empty x)
    · rw [h, sub_self]
    · exact absurd (Finset.mem_filter.mpr ⟨hx, h.1⟩) hnot
  have hG_pos : ∑ x ∈ S_pos, ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + 2 - p x)) =
      (3 : ℤ) * ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + 3 - q)) := by
    have hsub : ∑ x ∈ S, ((2 : ℤ) ^ (m + k + 2 - p x) - (2 : ℤ) ^ k) =
        ∑ x ∈ S_pos, ((2 : ℤ) ^ (m + k + 2 - p x) - (2 : ℤ) ^ k) := by
      symm; apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x hx hnot
      rcases hp x hx with h | h | h
      · have : x ∈ S_neg := Finset.mem_filter.mpr ⟨hx, h.2⟩
        rw [hQ] at this; exact absurd this (Finset.notMem_empty x)
      · have : m + k + 2 - p x = k := by omega
        rw [this, sub_self]
      · exact absurd (Finset.mem_filter.mpr ⟨hx, h.1⟩) hnot
    have hneg : ∑ x ∈ S_pos, ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + 2 - p x)) =
        - ∑ x ∈ S_pos, ((2 : ℤ) ^ (m + k + 2 - p x) - (2 : ℤ) ^ k) := by
      rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro x _; ring
    linarith
  -- Upper bound |S_pos| ≤ 5 from G-sum
  have hP_le5 : S_pos.card ≤ 5 := by
    have h2k : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
      calc (2 : ℤ) ^ k = (2 : ℤ) ^ ((k - 1) + 1) := by congr 1; omega
        _ = 2 * (2 : ℤ) ^ (k - 1) := by rw [pow_succ]; ring
    have hlb : (S_pos.card : ℤ) * (2 : ℤ) ^ (k - 1) ≤
        ∑ x ∈ S_pos, ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + 2 - p x)) := by
      calc (S_pos.card : ℤ) * (2 : ℤ) ^ (k - 1)
          = ∑ _x ∈ S_pos, (2 : ℤ) ^ (k - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ S_pos, ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + 2 - p x)) := by
            apply Finset.sum_le_sum; intro x hx
            have hpx : m + 3 ≤ p x := (Finset.mem_filter.mp hx).2
            have hle : (2 : ℤ) ^ (m + k + 2 - p x) ≤ (2 : ℤ) ^ (k - 1) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            linarith
    have hub : (3 : ℤ) * ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + 3 - q)) <
        6 * (2 : ℤ) ^ (k - 1) := by
      have := pow_two_int_pos (m + k + 3 - q); linarith
    have hpos : (0 : ℤ) < (2 : ℤ) ^ (k - 1) := pow_two_int_pos _
    have hlt : (S_pos.card : ℤ) < 6 := by nlinarith
    omega
  -- Divide F_pos by 2^(m+2)
  set d := q - (m + 3) with hd_def
  have hd1 : 1 ≤ d := by omega
  have hF_div : ∑ x ∈ S_pos, (2 : ℤ) ^ (p x - (m + 2)) =
      (S_pos.card : ℤ) + 6 * ((2 : ℤ) ^ d - 1) := by
    have hmul : (2 : ℤ) ^ (m + 2) * ∑ x ∈ S_pos, (2 : ℤ) ^ (p x - (m + 2)) =
        (2 : ℤ) ^ (m + 2) * ((S_pos.card : ℤ) + 6 * ((2 : ℤ) ^ d - 1)) := by
      rw [Finset.mul_sum]
      have hlhs : ∑ x ∈ S_pos, (2 : ℤ) ^ (m + 2) * (2 : ℤ) ^ (p x - (m + 2)) =
          ∑ x ∈ S_pos, (2 : ℤ) ^ (p x) := by
        apply Finset.sum_congr rfl; intro x hx
        have hpx : m + 3 ≤ p x := (Finset.mem_filter.mp hx).2
        rw [← pow_add]; congr 1; omega
      rw [hlhs]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hF_pos
      have hq_eq : (2 : ℤ) ^ q = (2 : ℤ) ^ (m + 2) * (2 * (2 : ℤ) ^ d) := by
        have : q = (m + 2) + (1 + d) := by omega
        rw [this, pow_add (2 : ℤ) (m + 2) (1 + d), pow_add (2 : ℤ) 1 d, pow_one]
      have hm3_eq : (2 : ℤ) ^ (m + 3) = (2 : ℤ) ^ (m + 2) * 2 := by
        have : m + 3 = (m + 2) + 1 := by omega
        rw [this, pow_add, pow_one]
      rw [hq_eq, hm3_eq] at hF_pos
      linarith
    exact mul_left_cancel₀ (ne_of_gt (pow_two_int_pos (m + 2))) hmul
  -- LHS of hF_div is even since every p x - (m + 2) ≥ 1
  have h2_dvd_F : (2 : ℤ) ∣ ∑ x ∈ S_pos, (2 : ℤ) ^ (p x - (m + 2)) := by
    apply Finset.dvd_sum; intro x hx
    have hpx : m + 3 ≤ p x := (Finset.mem_filter.mp hx).2
    exact dvd_pow_self (2 : ℤ) (by omega)
  rw [hF_div] at h2_dvd_F
  -- Parity eliminates |S_pos| = 3 and |S_pos| = 5, leaving |S_pos| = 4!
  have hP4 : S_pos.card = 4 := by
    obtain ⟨t, ht⟩ := h2_dvd_F
    omega
  -- Now analyze |S_pos| = 4
  rw [hP4] at hF_div
  have hG4 : ∑ x ∈ S_pos, (2 : ℤ) ^ (m + k + 2 - p x) =
      (2 : ℤ) ^ k + 3 * (2 : ℤ) ^ (m + k + 3 - q) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hP4] at hG_pos
    push_cast at hG_pos; linarith
  -- Show d ≥ 2 from hG4 (since LHS ≤ 4 * 2^(k-1) = 2 * 2^k)
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have hd1' : d = 1 := by omega
    have heq : m + k + 3 - q = k - 1 := by omega
    rw [heq] at hG4
    have h2k : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
      calc (2 : ℤ) ^ k = (2 : ℤ) ^ ((k - 1) + 1) := by congr 1; omega
        _ = 2 * (2 : ℤ) ^ (k - 1) := by rw [pow_succ]; ring
    have hub : ∑ x ∈ S_pos, (2 : ℤ) ^ (m + k + 2 - p x) ≤ 4 * (2 : ℤ) ^ (k - 1) := by
      calc ∑ x ∈ S_pos, (2 : ℤ) ^ (m + k + 2 - p x)
          ≤ ∑ _x ∈ S_pos, (2 : ℤ) ^ (k - 1) := Finset.sum_le_sum fun x hx =>
            pow_le_pow_right₀ (by norm_num) (by have := (Finset.mem_filter.mp hx).2; omega)
        _ = 4 * (2 : ℤ) ^ (k - 1) := by rw [Finset.sum_const, hP4]; norm_num
    have hpos : (0 : ℤ) < (2 : ℤ) ^ (k - 1) := pow_two_int_pos _
    linarith
  -- Count how many x ∈ S_pos have p x = m + 3 (i.e. b x = 1)
  let C1 := S_pos.filter (fun x => p x = m + 3)
  let C2 := S_pos.filter (fun x => m + 4 ≤ p x)
  have hC_disj : Disjoint C1 C2 := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have h1 := (Finset.mem_filter.mp hx1).2
    have h2 := (Finset.mem_filter.mp hx2).2
    omega
  have hC_union : C1 ∪ C2 = S_pos := by
    ext x; simp only [C1, C2, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hx; have hpx := (Finset.mem_filter.mp hx).2
      by_cases he : p x = m + 3
      · exact Or.inl ⟨hx, he⟩
      · exact Or.inr ⟨hx, by omega⟩
  have hC_card : C1.card + C2.card = 4 := by
    rw [← Finset.card_union_of_disjoint hC_disj, hC_union, hP4]
  -- Mod 4 on hF_div: ∑_{C1} 2 + ∑_{C2} 2^(b x) = 6 * 2^d - 2 ≡ 2 (mod 4) ⇒ C1.card is odd (1 or 3)
  have h4_dvd_C2 : (4 : ℤ) ∣ ∑ x ∈ C2, (2 : ℤ) ^ (p x - (m + 2)) := by
    apply Finset.dvd_sum; intro x hx
    have hpx : m + 4 ≤ p x := (Finset.mem_filter.mp hx).2
    refine ⟨(2 : ℤ) ^ (p x - (m + 4)), ?_⟩
    have he : p x - (m + 2) = 2 + (p x - (m + 4)) := by omega
    rw [he, pow_add]; norm_num
  have h4_dvd_6d : (4 : ℤ) ∣ 6 * (2 : ℤ) ^ d := by
    refine ⟨6 * (2 : ℤ) ^ (d - 2), ?_⟩
    calc (6 : ℤ) * (2 : ℤ) ^ d = 6 * (2 : ℤ) ^ (2 + (d - 2)) := by congr 2; omega
      _ = 4 * (6 * (2 : ℤ) ^ (d - 2)) := by rw [pow_add]; ring
  have hF_split4 : 2 * (C1.card : ℤ) + ∑ x ∈ C2, (2 : ℤ) ^ (p x - (m + 2)) =
      6 * (2 : ℤ) ^ d - 2 := by
    rw [← hC_union, Finset.sum_union hC_disj] at hF_div
    have hC1_sum : ∑ x ∈ C1, (2 : ℤ) ^ (p x - (m + 2)) = 2 * (C1.card : ℤ) := by
      calc ∑ x ∈ C1, (2 : ℤ) ^ (p x - (m + 2))
          = ∑ _x ∈ C1, (2 : ℤ) := Finset.sum_congr rfl fun x hx => by
            have hpx := (Finset.mem_filter.mp hx).2
            have : p x - (m + 2) = 1 := by omega
            rw [this, pow_one]
        _ = 2 * (C1.card : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hC1_sum] at hF_div
    push_cast at hF_div; linarith
  have hC1_odd : C1.card = 1 ∨ C1.card = 3 := by
    obtain ⟨r1, hr1⟩ := h4_dvd_C2
    obtain ⟨r2, hr2⟩ := h4_dvd_6d
    omega
  -- Rewrite hG4 using C1 and C2
  have hG_split4 : (C1.card : ℤ) * (2 : ℤ) ^ (k - 1) + ∑ x ∈ C2, (2 : ℤ) ^ (m + k + 2 - p x) =
      (2 : ℤ) ^ k + 3 * (2 : ℤ) ^ (m + k + 3 - q) := by
    rw [← hC_union, Finset.sum_union hC_disj] at hG4
    have hC1_sum : ∑ x ∈ C1, (2 : ℤ) ^ (m + k + 2 - p x) = (C1.card : ℤ) * (2 : ℤ) ^ (k - 1) := by
      calc ∑ x ∈ C1, (2 : ℤ) ^ (m + k + 2 - p x)
          = ∑ _x ∈ C1, (2 : ℤ) ^ (k - 1) := Finset.sum_congr rfl fun x hx => by
            have hpx := (Finset.mem_filter.mp hx).2
            congr 1; omega
        _ = (C1.card : ℤ) * (2 : ℤ) ^ (k - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    linarith
  have h2k : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
    calc (2 : ℤ) ^ k = (2 : ℤ) ^ ((k - 1) + 1) := by congr 1; omega
      _ = 2 * (2 : ℤ) ^ (k - 1) := by rw [pow_succ]; ring
  have h2k1 : (2 : ℤ) ^ (k - 1) = 2 * (2 : ℤ) ^ (k - 2) := by
    have : k - 1 = 1 + (k - 2) := by omega
    rw [this, pow_add, pow_one]
  rcases hC1_odd with hC1_1 | hC1_3
  · -- Case C1.card = 1, C2.card = 3
    have hC2_3 : C2.card = 3 := by omega
    rw [hC1_1] at hG_split4
    have hG_C2 : ∑ x ∈ C2, (2 : ℤ) ^ (m + k + 2 - p x) =
        (2 : ℤ) ^ (k - 1) + 3 * (2 : ℤ) ^ (m + k + 3 - q) := by
      push_cast at hG_split4; linarith
    have hC2_ub : ∑ x ∈ C2, (2 : ℤ) ^ (m + k + 2 - p x) ≤ 3 * (2 : ℤ) ^ (k - 2) := by
      calc ∑ x ∈ C2, (2 : ℤ) ^ (m + k + 2 - p x)
          ≤ ∑ _x ∈ C2, (2 : ℤ) ^ (k - 2) := Finset.sum_le_sum fun x hx =>
            pow_le_pow_right₀ (by norm_num) (by have := (Finset.mem_filter.mp hx).2; omega)
        _ = 3 * (2 : ℤ) ^ (k - 2) := by rw [Finset.sum_const, hC2_3]; norm_num
    -- Eliminate d = 2 and d = 3 by upper bound 3 * 2^(k-2)
    have hd4 : 4 ≤ d := by
      by_contra hlt
      have h2k2 : (2 : ℤ) ^ (k - 2) = 2 * (2 : ℤ) ^ (k - 3) := by
        have : k - 2 = 1 + (k - 3) := by omega
        rw [this, pow_add, pow_one]
      have hpos3 : (0 : ℤ) < (2 : ℤ) ^ (k - 3) := pow_two_int_pos _
      have hcase : d = 2 ∨ d = 3 := by omega
      rcases hcase with hd2' | hd3'
      · have heq : m + k + 3 - q = k - 2 := by omega
        rw [heq] at hG_C2; linarith
      · have heq : m + k + 3 - q = k - 3 := by omega
        rw [heq] at hG_C2; linarith
    -- Since C2.card = 3, unpack C2 = {y1, y2, y3}
    obtain ⟨y1, y2, y3, h12, h13, h23, hC2_eq⟩ := Finset.card_eq_three.mp hC2_3
    have hy1 : y1 ∈ C2 := by rw [hC2_eq]; simp
    have hy2 : y2 ∈ C2 := by rw [hC2_eq]; simp
    have hy3 : y3 ∈ C2 := by rw [hC2_eq]; simp
    have hsum3 : (2 : ℤ) ^ (m + k + 2 - p y1) + (2 : ℤ) ^ (m + k + 2 - p y2) +
        (2 : ℤ) ^ (m + k + 2 - p y3) =
        (2 : ℤ) ^ (k - 1) + 3 * (2 : ℤ) ^ (m + k + 3 - q) := by
      rw [hC2_eq, Finset.sum_insert (by simp [h12, h13]),
          Finset.sum_insert (by simp [h23]), Finset.sum_singleton] at hG_C2
      linarith
    have hp1 : m + 4 ≤ p y1 := (Finset.mem_filter.mp hy1).2
    have hp2 : m + 4 ≤ p y2 := (Finset.mem_filter.mp hy2).2
    have hp3 : m + 4 ≤ p y3 := (Finset.mem_filter.mp hy3).2
    have h2k2 : (2 : ℤ) ^ (k - 2) = 2 * (2 : ℤ) ^ (k - 3) := by
      have : k - 2 = 1 + (k - 3) := by omega
      rw [this, pow_add, pow_one]
    have hposq : (0 : ℤ) < (2 : ℤ) ^ (m + k + 3 - q) := pow_two_int_pos _
    -- At least two of p y1, p y2, p y3 must equal m + 4 (else sum ≤ 2^(k-2) + 2^(k-3) + 2^(k-3) = 2^(k-1))
    by_cases h1 : p y1 = m + 4
    · by_cases h2 : p y2 = m + 4
      · have e1 : m + k + 2 - p y1 = k - 2 := by omega
        have e2 : m + k + 2 - p y2 = k - 2 := by omega
        rw [e1, e2] at hsum3
        exact pow_two_ne_three_mul_pow_two (m + k + 2 - p y3) (m + k + 3 - q) (by linarith)
      · by_cases h3 : p y3 = m + 4
        · have e1 : m + k + 2 - p y1 = k - 2 := by omega
          have e3 : m + k + 2 - p y3 = k - 2 := by omega
          rw [e1, e3] at hsum3
          exact pow_two_ne_three_mul_pow_two (m + k + 2 - p y2) (m + k + 3 - q) (by linarith)
        · have ha : (2 : ℤ) ^ (m + k + 2 - p y1) ≤ (2 : ℤ) ^ (k - 2) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have hb : (2 : ℤ) ^ (m + k + 2 - p y2) ≤ (2 : ℤ) ^ (k - 3) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have hc : (2 : ℤ) ^ (m + k + 2 - p y3) ≤ (2 : ℤ) ^ (k - 3) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
    · by_cases h2 : p y2 = m + 4
      · by_cases h3 : p y3 = m + 4
        · have e2 : m + k + 2 - p y2 = k - 2 := by omega
          have e3 : m + k + 2 - p y3 = k - 2 := by omega
          rw [e2, e3] at hsum3
          exact pow_two_ne_three_mul_pow_two (m + k + 2 - p y1) (m + k + 3 - q) (by linarith)
        · have ha : (2 : ℤ) ^ (m + k + 2 - p y1) ≤ (2 : ℤ) ^ (k - 3) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have hb : (2 : ℤ) ^ (m + k + 2 - p y2) ≤ (2 : ℤ) ^ (k - 2) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have hc : (2 : ℤ) ^ (m + k + 2 - p y3) ≤ (2 : ℤ) ^ (k - 3) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
      · have ha : (2 : ℤ) ^ (m + k + 2 - p y1) ≤ (2 : ℤ) ^ (k - 3) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hb : (2 : ℤ) ^ (m + k + 2 - p y2) ≤ (2 : ℤ) ^ (k - 3) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hc : (2 : ℤ) ^ (m + k + 2 - p y3) ≤ (2 : ℤ) ^ (k - 2) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
  · -- Case C1.card = 3, C2.card = 1
    have hC2_1 : C2.card = 1 := by omega
    obtain ⟨y, hC2_eq⟩ := Finset.card_eq_one.mp hC2_1
    have hy : y ∈ C2 := by rw [hC2_eq]; simp
    have hpy : m + 4 ≤ p y := (Finset.mem_filter.mp hy).2
    rw [hC1_3, hC2_eq, Finset.sum_singleton] at hG_split4 hF_split4
    push_cast at hG_split4 hF_split4
    have hG_y : (2 : ℤ) ^ (k - 1) + (2 : ℤ) ^ (m + k + 2 - p y) =
        3 * (2 : ℤ) ^ (m + k + 3 - q) := by linarith
    by_cases hd2' : d = 2
    · have heq : m + k + 3 - q = k - 2 := by omega
      rw [heq] at hG_y
      have hpow_y : (2 : ℤ) ^ (m + k + 2 - p y) = (2 : ℤ) ^ (k - 2) := by linarith
      have hpow_yN : (2 : ℕ) ^ (m + k + 2 - p y) = (2 : ℕ) ^ (k - 2) := by exact_mod_cast hpow_y
      have hexp_y : m + k + 2 - p y = k - 2 :=
        Nat.pow_right_injective (by norm_num : 1 < 2) hpow_yN
      have hpy_eq : p y = m + 4 := by omega
      rw [hd2', hpy_eq] at hF_split4
      have : m + 4 - (m + 2) = 2 := by omega
      rw [this] at hF_split4
      norm_num at hF_split4
    · -- d ≥ 3: 3 * 2^(m+k+3-q) ≤ 3 * 2^(k-3) < 2^(k-1)
      have hle : (2 : ℤ) ^ (m + k + 3 - q) ≤ (2 : ℤ) ^ (k - 3) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h2k2 : (2 : ℤ) ^ (k - 2) = 2 * (2 : ℤ) ^ (k - 3) := by
        have : k - 2 = 1 + (k - 3) := by omega
        rw [this, pow_add, pow_one]
      have hpos3 : (0 : ℤ) < (2 : ℤ) ^ (k - 3) := pow_two_int_pos _
      have hposy : (0 : ℤ) < (2 : ℤ) ^ (m + k + 2 - p y) := pow_two_int_pos _
      linarith

/-! ### Geometric wrappers: r = 3 no-positive-branch and r = 4 uniform layer vanishing (m ≤ 62, k ≥ 4) -/



/-- Unconditional r = 4, Q = 0, d ≥ 3 positive-branch exclusion (ALL m ≥ 1, ALL k ≥ 4, NO upper bound on m). -/
theorem r4_Q0_d_ge_3_no_pos {α : Type*} [DecidableEq α] {m k : ℕ}
    (hm : 1 ≤ m) (hk : 4 ≤ k)
    (S : Finset α) (q : ℕ) (p : α → ℕ)
    (hp : ∀ x ∈ S, p x = m + 3 ∨ (m + 4 ≤ p x ∧ p x ≤ m + k + 2))
    (hq_lo : m + 7 ≤ q) (hq_hi : q ≤ m + k + 3)
    (hF : ∑ x ∈ S, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 3)) =
      (4 : ℤ) * ((2 : ℤ) ^ q - (2 : ℤ) ^ (m + 4)))
    (hG : ∑ x ∈ S, ((2 : ℤ) ^ (m + k + 3 - p x) - (2 : ℤ) ^ k) =
      (4 : ℤ) * ((2 : ℤ) ^ (m + k + 4 - q) - (2 : ℤ) ^ k))
    (hcover : 4 ≤ (S.filter (fun x => p x ≠ m + 3)).card) : False := by
  let S_pos := S.filter (fun x => p x ≠ m + 3)
  have hSpos_prop : ∀ x ∈ S_pos, m + 4 ≤ p x ∧ p x ≤ m + k + 2 := by
    intro x hx
    rcases hp x (Finset.mem_filter.mp hx).1 with h0 | hpos
    · exact absurd h0 (Finset.mem_filter.mp hx).2
    · exact hpos
  set d := q - (m + 4)
  have hd3 : 3 ≤ d := by omega
  have hdk : d ≤ k - 1 := by omega
  have hF_pos : ∑ x ∈ S_pos, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 3)) =
      (4 : ℤ) * ((2 : ℤ) ^ q - (2 : ℤ) ^ (m + 4)) := by
    rw [← hF]; apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x hxS hnot
    have h0 : p x = m + 3 := by by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hxS, hne⟩)
    rw [h0, sub_self]
  have hG_pos : ∑ x ∈ S_pos, ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + 3 - p x)) =
      (4 : ℤ) * ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + 4 - q)) := by
    have hsub : ∑ x ∈ S_pos, ((2 : ℤ) ^ (m + k + 3 - p x) - (2 : ℤ) ^ k) =
        (4 : ℤ) * ((2 : ℤ) ^ (m + k + 4 - q) - (2 : ℤ) ^ k) := by
      rw [← hG]; apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x hxS hnot
      have h0 : p x = m + 3 := by by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hxS, hne⟩)
      have he : m + k + 3 - p x = k := by omega
      rw [he, sub_self]
    have hneg : ∑ x ∈ S_pos, ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + 3 - p x)) =
        -(∑ x ∈ S_pos, ((2 : ℤ) ^ (m + k + 3 - p x) - (2 : ℤ) ^ k)) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hneg, hsub]; ring
  -- Scale F-sum by 2^(m+3): ∑ (2^(b x) - 1) = 8 * (2^d - 1)
  let b := fun x => p x - (m + 3)
  have hb_prop : ∀ x ∈ S_pos, 1 ≤ b x ∧ b x ≤ k - 1 := fun x hx => by
    have := hSpos_prop x hx; dsimp [b]; omega
  have hF_sc : ∑ x ∈ S_pos, ((2 : ℤ) ^ (b x) - 1) = 8 * ((2 : ℤ) ^ d - 1) := by
    have h2pos : (0 : ℤ) < (2 : ℤ) ^ (m + 3) := pow_two_int_pos _
    have hmul : (2 : ℤ) ^ (m + 3) * ∑ x ∈ S_pos, ((2 : ℤ) ^ (b x) - 1) =
        (2 : ℤ) ^ (m + 3) * (8 * ((2 : ℤ) ^ d - 1)) := by
      rw [Finset.mul_sum]
      have hlhs : ∑ x ∈ S_pos, (2 : ℤ) ^ (m + 3) * ((2 : ℤ) ^ (b x) - 1) =
          ∑ x ∈ S_pos, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 3)) := by
        apply Finset.sum_congr rfl; intro x hx
        have := (hSpos_prop x hx).1
        rw [mul_sub, mul_one, ← pow_add]; congr 2; dsimp [b]; omega
      rw [hlhs, hF_pos]
      have hq1 : (2 : ℤ) ^ q = (2 : ℤ) ^ (m + 3) * (2 * (2 : ℤ) ^ d) := by
        have : (2 : ℤ) ^ q = (2 : ℤ) ^ (m + 3) * (2 : ℤ) ^ (d + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [this, pow_succ]; ring
      have hm4 : (2 : ℤ) ^ (m + 4) = (2 : ℤ) ^ (m + 3) * 2 := by
        rw [show m + 4 = (m + 3) + 1 by omega, pow_succ]
      rw [hq1, hm4]; ring
    exact mul_left_cancel₀ (ne_of_gt h2pos) hmul
  -- Parity of |S_pos|: each 2^(b x) - 1 is odd, RHS is even, so 2 ∣ |S_pos|
  have hP_even : 2 ∣ S_pos.card := by
    have hmod : (∑ x ∈ S_pos, ((2 : ℤ) ^ (b x) - 1)) % 2 = ((S_pos.card : ℤ)) % 2 := by
      have hsub : 2 ∣ (∑ x ∈ S_pos, ((2 : ℤ) ^ (b x) - 1) - (S_pos.card : ℤ)) := by
        have hrw : ∑ x ∈ S_pos, ((2 : ℤ) ^ (b x) - 1) - (S_pos.card : ℤ) =
            ∑ x ∈ S_pos, ((2 : ℤ) ^ (b x) - 2) := by
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
              nsmul_eq_mul, nsmul_eq_mul]; ring
        rw [hrw]; apply Finset.dvd_sum; intro x hx
        have hb1 := (hb_prop x hx).1
        have : (2 : ℤ) ∣ (2 : ℤ) ^ (b x) := dvd_pow_self (2 : ℤ) (by omega)
        exact dvd_sub this (dvd_refl 2)
      omega
    have h0 : (8 * ((2 : ℤ) ^ d - 1)) % 2 = 0 := by omega
    rw [hF_sc, h0] at hmod
    omega
  -- Upper bound |S_pos| ≤ 7 from G-sum: each term ≥ 2^(k-1), RHS < 4 * 2^k = 8 * 2^(k-1)
  have hP_le7 : S_pos.card ≤ 7 := by
    have hlb : (S_pos.card : ℤ) * (2 : ℤ) ^ (k - 1) ≤
        ∑ x ∈ S_pos, ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + 3 - p x)) := by
      calc (S_pos.card : ℤ) * (2 : ℤ) ^ (k - 1)
          = ∑ _x ∈ S_pos, (2 : ℤ) ^ (k - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ S_pos, ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + 3 - p x)) := by
            apply Finset.sum_le_sum; intro x hx
            have := hSpos_prop x hx
            have hle : (2 : ℤ) ^ (m + k + 3 - p x) ≤ (2 : ℤ) ^ (k - 1) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            have h2k : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
              (conv_lhs => rw [show k = (k - 1) + 1 by omega]); rw [pow_succ]; ring
            linarith
    have h2k : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
      (conv_lhs => rw [show k = (k - 1) + 1 by omega]); rw [pow_succ]; ring
    have hpos1 : (0 : ℤ) < (2 : ℤ) ^ (m + k + 4 - q) := pow_two_int_pos _
    have hpos2 : (0 : ℤ) < (2 : ℤ) ^ (k - 1) := pow_two_int_pos _
    have hlt : (S_pos.card : ℤ) * (2 : ℤ) ^ (k - 1) < 8 * (2 : ℤ) ^ (k - 1) := by linarith
    have hlt' : (S_pos.card : ℤ) < 8 := by nlinarith only [hlt, hpos2]
    omega
  -- Rewrite G-sum as ∑_{S_pos} 2^(k - b x) = (|S_pos| - 4) * 2^k + 4 * 2^(k - d)
  have hG_inv : ∑ x ∈ S_pos, (2 : ℤ) ^ (k - b x) =
      ((S_pos.card : ℤ) - 4) * (2 : ℤ) ^ k + 4 * (2 : ℤ) ^ (k - d) := by
    have h1 : ∑ x ∈ S_pos, ((2 : ℤ) ^ k - (2 : ℤ) ^ (k - b x)) =
        (4 : ℤ) * ((2 : ℤ) ^ k - (2 : ℤ) ^ (k - d)) := by
      have hl : ∑ x ∈ S_pos, ((2 : ℤ) ^ k - (2 : ℤ) ^ (k - b x)) =
          ∑ x ∈ S_pos, ((2 : ℤ) ^ k - (2 : ℤ) ^ (m + k + 3 - p x)) := by
        apply Finset.sum_congr rfl; intro x hx
        have := hSpos_prop x hx
        have he : k - b x = m + k + 3 - p x := by dsimp [b]; omega
        rw [he]
      have hr : m + k + 4 - q = k - d := by omega
      rw [hl, hG_pos, hr]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    linarith
  have hF_pow : ∑ x ∈ S_pos, (2 : ℤ) ^ (b x) = 8 * (2 : ℤ) ^ d - 8 + (S_pos.card : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hF_sc
    linarith
  -- So S_pos.card ∈ {4, 6}
  have hP46 : S_pos.card = 4 ∨ S_pos.card = 6 := by
    change 4 ≤ S_pos.card at hcover
    obtain ⟨t, ht⟩ := hP_even; omega
  rcases hP46 with hP4 | hP6
  · -- Case |S_pos| = 4: ∑ 2^(k - b x) = 4 * 2^(k - d) ≤ 2^(k - 1), so every b x ≥ 2
    rw [hP4] at hG_inv hF_pow
    norm_num at hG_inv hF_pow
    have h2kd_le : 4 * (2 : ℤ) ^ (k - d) ≤ (2 : ℤ) ^ (k - 1) := by
      have : 4 * (2 : ℤ) ^ (k - d) = (2 : ℤ) ^ (k - d + 2) := by
        rw [pow_add]; norm_num; ring
      rw [this]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hb_ge2 : ∀ x ∈ S_pos, 2 ≤ b x := by
      intro x hx
      by_contra hlt
      have hb1 : b x = 1 := by have := (hb_prop x hx).1; omega
      have hterm : (2 : ℤ) ^ (k - 1) ≤ ∑ y ∈ S_pos, (2 : ℤ) ^ (k - b y) := by
        calc (2 : ℤ) ^ (k - 1) = (2 : ℤ) ^ (k - b x) := by rw [hb1]
          _ ≤ ∑ y ∈ S_pos, (2 : ℤ) ^ (k - b y) :=
              Finset.single_le_sum (fun y _ => le_of_lt (pow_two_int_pos _)) hx
      -- Strict because |S_pos| = 4 > 1
      have hne : (S_pos.erase x).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hx, hP4]; omega
      obtain ⟨y, hy⟩ := hne
      have hsum_split : ∑ z ∈ S_pos, (2 : ℤ) ^ (k - b z) =
          (2 : ℤ) ^ (k - b x) + ∑ z ∈ S_pos.erase x, (2 : ℤ) ^ (k - b z) :=
        (Finset.add_sum_erase _ _ hx).symm
      have hy_pos : (0 : ℤ) < ∑ z ∈ S_pos.erase x, (2 : ℤ) ^ (k - b z) :=
        Finset.sum_pos (fun z _ => pow_two_int_pos _) ⟨y, hy⟩
      rw [hb1] at hsum_split
      linarith
    -- Mod 8 on hF_pow: ∑ 2^(b x) = 8 * 2^d - 4 ≡ 4 (mod 8), so at least one b x = 2
    let E2 := S_pos.filter (fun x => b x = 2)
    have hE2_odd : ¬ 2 ∣ E2.card := by
      intro hev
      have hdvd8 : (8 : ℤ) ∣ ∑ x ∈ S_pos, (2 : ℤ) ^ (b x) := by
        have hsplit : ∑ x ∈ S_pos, (2 : ℤ) ^ (b x) =
            ∑ x ∈ E2, (2 : ℤ) ^ (b x) + ∑ x ∈ S_pos.filter (fun x => b x ≠ 2), (2 : ℤ) ^ (b x) :=
          (Finset.sum_filter_add_sum_filter_not S_pos (fun x => b x = 2) _).symm
        rw [hsplit]
        apply dvd_add
        · have hE2_sum : ∑ x ∈ E2, (2 : ℤ) ^ (b x) = (E2.card : ℤ) * 4 := by
            calc ∑ x ∈ E2, (2 : ℤ) ^ (b x)
                = ∑ _x ∈ E2, (4 : ℤ) := Finset.sum_congr rfl fun x hx => by
                    rw [(Finset.mem_filter.mp hx).2]; norm_num
              _ = (E2.card : ℤ) * 4 := by rw [Finset.sum_const, nsmul_eq_mul]
          rw [hE2_sum]
          obtain ⟨t, ht⟩ := hev
          refine ⟨(t : ℤ), ?_⟩; push_cast [ht]; ring
        · apply Finset.dvd_sum; intro x hx
          have hxS := (Finset.mem_filter.mp hx).1
          have hne2 := (Finset.mem_filter.mp hx).2
          have hge3 : 3 ≤ b x := by have := hb_ge2 x hxS; omega
          have : (2 : ℤ) ^ 3 ∣ (2 : ℤ) ^ (b x) := pow_dvd_pow 2 hge3
          norm_num at this; exact this
      rw [hF_pow] at hdvd8
      have : (8 : ℤ) ∣ 8 * (2 : ℤ) ^ d := dvd_mul_right 8 _
      have : (8 : ℤ) ∣ 4 := by
        have h := dvd_sub this hdvd8
        have heq : 8 * (2 : ℤ) ^ d - (8 * (2 : ℤ) ^ d - 8 + 4) = 4 := by ring
        rwa [heq] at h
      omega
    have hE2_ne : E2.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      exact hE2_odd (by rw [h, Finset.card_empty]; exact dvd_zero 2)
    obtain ⟨x0, hx0E2⟩ := hE2_ne
    have hx0S := (Finset.mem_filter.mp hx0E2).1
    have hbx0 : b x0 = 2 := (Finset.mem_filter.mp hx0E2).2
    -- From G-sum: 2^(k-2) < 4 * 2^(k-d), forcing d = 3!
    have hd_eq3 : d = 3 := by
      have hsplit : ∑ z ∈ S_pos, (2 : ℤ) ^ (k - b z) =
          (2 : ℤ) ^ (k - 2) + ∑ z ∈ S_pos.erase x0, (2 : ℤ) ^ (k - b z) := by
        rw [← hbx0]; exact (Finset.add_sum_erase _ _ hx0S).symm
      have hne : (S_pos.erase x0).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hx0S, hP4]; omega
      have hpos : (0 : ℤ) < ∑ z ∈ S_pos.erase x0, (2 : ℤ) ^ (k - b z) :=
        Finset.sum_pos (fun z _ => pow_two_int_pos _) hne
      have hlt : (2 : ℤ) ^ (k - 2) < 4 * (2 : ℤ) ^ (k - d) := by linarith
      by_contra hne3
      have hd4 : 4 ≤ d := by omega
      have hle : 4 * (2 : ℤ) ^ (k - d) ≤ (2 : ℤ) ^ (k - 2) := by
        have : 4 * (2 : ℤ) ^ (k - d) = (2 : ℤ) ^ (k - d + 2) := by rw [pow_add]; norm_num; ring
        rw [this]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    -- Now d = 3: ∑_{S_pos} 2^(b x) = 60, ∑_{S_pos} 2^(k - b x) = 2^(k - 1).
    -- Also E2.card = 1 (if E2.card ≥ 3 then ∑ 2^(k-b x) ≥ 3*2^(k-2) > 2^(k-1))
    rw [hd_eq3] at hG_inv hF_pow
    norm_num at hF_pow
    have h4kd : 4 * (2 : ℤ) ^ (k - 3) = (2 : ℤ) ^ (k - 1) := by
      have : (2 : ℤ) ^ (k - 1) = (2 : ℤ) ^ ((k - 3) + 2) := by congr 1; omega
      rw [this, pow_add]; norm_num; ring
    rw [h4kd] at hG_inv
    have hE2_le1 : E2.card ≤ 1 := by
      by_contra hge2
      have hge3 : 3 ≤ E2.card := by
        have : E2.card ≠ 2 := fun h => hE2_odd (by rw [h])
        omega
      have hlb : (E2.card : ℤ) * (2 : ℤ) ^ (k - 2) ≤ ∑ x ∈ S_pos, (2 : ℤ) ^ (k - b x) := by
        calc (E2.card : ℤ) * (2 : ℤ) ^ (k - 2)
            = ∑ x ∈ E2, (2 : ℤ) ^ (k - b x) := by
                rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),
                    Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ x ∈ S_pos, (2 : ℤ) ^ (k - b x) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => le_of_lt (pow_two_int_pos _))
      have h2k1 : (2 : ℤ) ^ (k - 1) = 2 * (2 : ℤ) ^ (k - 2) := by
        rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]; ring
      have hpos : (0 : ℤ) < (2 : ℤ) ^ (k - 2) := pow_two_int_pos _
      have h3z : (3 : ℤ) ≤ (E2.card : ℤ) := by exact_mod_cast hge3
      nlinarith only [hlb, hG_inv, h2k1, hpos, h3z]
    -- Every z ∈ S_pos.erase x0 has b z ≥ 3, and ∑_{S_pos.erase x0} 2^(b z) = 56, ∑ 2^(k - b z) = 2^(k - 2)
    have hrem_ge3 : ∀ z ∈ S_pos.erase x0, 3 ≤ b z := by
      intro z hz
      have hzS := Finset.mem_of_mem_erase hz
      have hne : z ≠ x0 := Finset.ne_of_mem_erase hz
      have hge2 := hb_ge2 z hzS
      by_contra hlt3
      have hb2 : b z = 2 := by omega
      have hzE2 : z ∈ E2 := Finset.mem_filter.mpr ⟨hzS, hb2⟩
      have hsub2 : ({x0, z} : Finset _) ⊆ E2 := by
        intro w hw; simp at hw; rcases hw with rfl | rfl; exact hx0E2; exact hzE2
      have hcard2 : 2 ≤ E2.card := by
        have := Finset.card_le_card hsub2
        rw [Finset.card_pair hne.symm] at this; exact this
      omega
    have hrem_F : ∑ z ∈ S_pos.erase x0, (2 : ℤ) ^ (b z) = 56 := by
      have hsp := (Finset.add_sum_erase S_pos (fun z => (2 : ℤ) ^ (b z)) hx0S).symm
      rw [hbx0] at hsp; norm_num at hsp; linarith
    have hrem_G : ∑ z ∈ S_pos.erase x0, (2 : ℤ) ^ (k - b z) = (2 : ℤ) ^ (k - 2) := by
      have hsp := (Finset.add_sum_erase S_pos (fun z => (2 : ℤ) ^ (k - b z)) hx0S).symm
      rw [hbx0] at hsp
      have h2k1 : (2 : ℤ) ^ (k - 1) = 2 * (2 : ℤ) ^ (k - 2) := by
        rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]; ring
      linarith
    have hrem_card : (S_pos.erase x0).card = 3 := by rw [Finset.card_erase_of_mem hx0S, hP4]
    -- Every z ∈ S_pos.erase x0 has 2^(b z) < 56 => b z ≤ 5, and since |rem| = 3, b z ∈ {3, 4, 5}.
    -- Also 2^3 + 2^4 + 2^5 = 56 is the unique 3-term sum of powers of 2 ≥ 8 equaling 56!
    -- Even simpler: if any b z ≥ 6 then 2^(b z) ≥ 64 > 56; so b z ∈ {3, 4, 5}.
    -- Let c3, c4, c5 be counts of 3, 4, 5: c3 + c4 + c5 = 3 and 8*c3 + 16*c4 + 32*c5 = 56 => c3 + 2*c4 + 4*c5 = 7
    -- => c3 = 1, c4 = 1, c5 = 1 => G-sum = 2^(k-3) + 2^(k-4) + 2^(k-5) = 7 * 2^(k-5) ≠ 8 * 2^(k-5) = 2^(k-2)!
    let R := S_pos.erase x0
    have hbz_le5 : ∀ z ∈ R, b z = 3 ∨ b z = 4 ∨ b z = 5 := by
      intro z hz
      have hge3 := hrem_ge3 z hz
      have hle56 : (2 : ℤ) ^ (b z) ≤ 56 := by
        calc (2 : ℤ) ^ (b z) ≤ ∑ w ∈ R, (2 : ℤ) ^ (b w) :=
              Finset.single_le_sum (fun _ _ => le_of_lt (pow_two_int_pos _)) hz
          _ = 56 := hrem_F
      by_contra hnot
      have hge6 : 6 ≤ b z := by omega
      have h64 : (64 : ℤ) ≤ (2 : ℤ) ^ (b z) := by
        calc (64 : ℤ) = (2 : ℤ) ^ 6 := by norm_num
          _ ≤ (2 : ℤ) ^ (b z) := pow_le_pow_right₀ (by norm_num) hge6
      linarith
    -- Check k ≥ 5 (since b z = 5 ≤ k - 1 would need k ≥ 6, actually if k ≤ 5 then b z ≤ 4 so sum ≤ 3*16 = 48 < 56!)
    have hk6 : 6 ≤ k := by
      by_contra hlt6
      have hle48 : ∑ z ∈ R, (2 : ℤ) ^ (b z) ≤ 48 := by
        calc ∑ z ∈ R, (2 : ℤ) ^ (b z)
            ≤ ∑ _z ∈ R, (16 : ℤ) := Finset.sum_le_sum fun z hz => by
                have hbk := (hb_prop z (Finset.mem_of_mem_erase hz)).2
                calc (2 : ℤ) ^ (b z) ≤ (2 : ℤ) ^ 4 := pow_le_pow_right₀ (by norm_num) (by omega)
                  _ = 16 := by norm_num
          _ = (R.card : ℤ) * 16 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = 48 := by rw [hrem_card]; norm_num
      linarith
    let R3 := R.filter (fun z => b z = 3)
    let R4 := R.filter (fun z => b z = 4)
    let R5 := R.filter (fun z => b z = 5)
    have hR_card : R3.card + R4.card + R5.card = 3 := by
      have h12 : Disjoint R3 R4 := Finset.disjoint_left.mpr fun z h1 h2 => by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have h123 : Disjoint (R3 ∪ R4) R5 := Finset.disjoint_left.mpr fun z h1 h2 => by
        have := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with h | h <;> (have := (Finset.mem_filter.mp h).2; omega)
      have hun : (R3 ∪ R4) ∪ R5 = R := by
        ext z; simp only [R3, R4, R5, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        · intro hz; rcases hbz_le5 z hz with h | h | h
          · exact Or.inl (Or.inl ⟨hz, h⟩)
          · exact Or.inl (Or.inr ⟨hz, h⟩)
          · exact Or.inr ⟨hz, h⟩
      rw [← Finset.card_union_of_disjoint h12, ← Finset.card_union_of_disjoint h123, hun, hrem_card]
    have hR_F : 8 * (R3.card : ℤ) + 16 * (R4.card : ℤ) + 32 * (R5.card : ℤ) = 56 := by
      have h12 : Disjoint R3 R4 := Finset.disjoint_left.mpr fun z h1 h2 => by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have h123 : Disjoint (R3 ∪ R4) R5 := Finset.disjoint_left.mpr fun z h1 h2 => by
        have := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with h | h <;> (have := (Finset.mem_filter.mp h).2; omega)
      have hun : (R3 ∪ R4) ∪ R5 = R := by
        ext z; simp only [R3, R4, R5, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        · intro hz; rcases hbz_le5 z hz with h | h | h
          · exact Or.inl (Or.inl ⟨hz, h⟩)
          · exact Or.inl (Or.inr ⟨hz, h⟩)
          · exact Or.inr ⟨hz, h⟩
      change ∑ z ∈ R, (2 : ℤ) ^ (b z) = 56 at hrem_F
      rw [← hun, Finset.sum_union h123, Finset.sum_union h12] at hrem_F
      have s3 : ∑ z ∈ R3, (2 : ℤ) ^ (b z) = 8 * (R3.card : ℤ) := by
        rw [Finset.sum_congr rfl (fun z hz => by rw [(Finset.mem_filter.mp hz).2]),
            Finset.sum_const, nsmul_eq_mul]; ring
      have s4 : ∑ z ∈ R4, (2 : ℤ) ^ (b z) = 16 * (R4.card : ℤ) := by
        rw [Finset.sum_congr rfl (fun z hz => by rw [(Finset.mem_filter.mp hz).2]),
            Finset.sum_const, nsmul_eq_mul]; ring
      have s5 : ∑ z ∈ R5, (2 : ℤ) ^ (b z) = 32 * (R5.card : ℤ) := by
        rw [Finset.sum_congr rfl (fun z hz => by rw [(Finset.mem_filter.mp hz).2]),
            Finset.sum_const, nsmul_eq_mul]; ring
      linarith
    have hR345 : R3.card = 1 ∧ R4.card = 1 ∧ R5.card = 1 := by omega
    have hR_G : (4 * (R3.card : ℤ) + 2 * (R4.card : ℤ) + (R5.card : ℤ)) * (2 : ℤ) ^ (k - 5) =
        8 * (2 : ℤ) ^ (k - 5) := by
      have h12 : Disjoint R3 R4 := Finset.disjoint_left.mpr fun z h1 h2 => by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have h123 : Disjoint (R3 ∪ R4) R5 := Finset.disjoint_left.mpr fun z h1 h2 => by
        have := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with h | h <;> (have := (Finset.mem_filter.mp h).2; omega)
      have hun : (R3 ∪ R4) ∪ R5 = R := by
        ext z; simp only [R3, R4, R5, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        · intro hz; rcases hbz_le5 z hz with h | h | h
          · exact Or.inl (Or.inl ⟨hz, h⟩)
          · exact Or.inl (Or.inr ⟨hz, h⟩)
          · exact Or.inr ⟨hz, h⟩
      change ∑ z ∈ R, (2 : ℤ) ^ (k - b z) = (2 : ℤ) ^ (k - 2) at hrem_G
      rw [← hun, Finset.sum_union h123, Finset.sum_union h12] at hrem_G
      have s3 : ∑ z ∈ R3, (2 : ℤ) ^ (k - b z) = 4 * (R3.card : ℤ) * (2 : ℤ) ^ (k - 5) := by
        rw [Finset.sum_congr rfl (fun z hz => by
            rw [(Finset.mem_filter.mp hz).2, show k - 3 = (k - 5) + 2 by omega, pow_add]),
            Finset.sum_const, nsmul_eq_mul]; ring
      have s4 : ∑ z ∈ R4, (2 : ℤ) ^ (k - b z) = 2 * (R4.card : ℤ) * (2 : ℤ) ^ (k - 5) := by
        rw [Finset.sum_congr rfl (fun z hz => by
            rw [(Finset.mem_filter.mp hz).2, show k - 4 = (k - 5) + 1 by omega, pow_add]),
            Finset.sum_const, nsmul_eq_mul]; ring
      have s5 : ∑ z ∈ R5, (2 : ℤ) ^ (k - b z) = (R5.card : ℤ) * (2 : ℤ) ^ (k - 5) := by
        rw [Finset.sum_congr rfl (fun z hz => by rw [(Finset.mem_filter.mp hz).2]),
            Finset.sum_const, nsmul_eq_mul]
      have hrhs : (2 : ℤ) ^ (k - 2) = 8 * (2 : ℤ) ^ (k - 5) := by
        rw [show k - 2 = (k - 5) + 3 by omega, pow_add]; norm_num; ring
      linarith
    have hpos5 : (0 : ℤ) < (2 : ℤ) ^ (k - 5) := pow_two_int_pos _
    have h7 : (7 : ℤ) * (2 : ℤ) ^ (k - 5) = 8 * (2 : ℤ) ^ (k - 5) := by
      rw [hR345.1, hR345.2.1, hR345.2.2] at hR_G; push_cast at hR_G; linarith
    nlinarith only [h7, hpos5]
  · -- Case |S_pos| = 6: ∑ 2^(k - b x) = 2 * 2^k + 4 * 2^(k - d), ∑ 2^(b x) = 8 * 2^d - 2
    rw [hP6] at hG_inv hF_pow
    norm_num at hG_inv hF_pow
    let E1 := S_pos.filter (fun x => b x = 1)
    let E2p := S_pos.filter (fun x => b x ≠ 1)
    have hE_card : E1.card + E2p.card = 6 := by
      dsimp only [E1, E2p]
      rw [Finset.card_filter_add_card_filter_not, hP6]
    -- Mod 4 on hF_pow: 2 * E1.card ≡ 8*2^d - 2 ≡ 2 (mod 4) => E1.card is odd
    have hE1_odd : ¬ 2 ∣ E1.card := by
      intro hev
      have hdvd4 : (4 : ℤ) ∣ ∑ x ∈ S_pos, (2 : ℤ) ^ (b x) := by
        rw [← Finset.sum_filter_add_sum_filter_not S_pos (fun x => b x = 1)]
        apply dvd_add
        · have hE1s : ∑ x ∈ E1, (2 : ℤ) ^ (b x) = (E1.card : ℤ) * 2 := by
            rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),
                Finset.sum_const, nsmul_eq_mul]; ring
          rw [hE1s]; obtain ⟨t, ht⟩ := hev; refine ⟨(t : ℤ), ?_⟩; push_cast [ht]; ring
        · apply Finset.dvd_sum; intro x hx
          have h1 := (hb_prop x (Finset.mem_filter.mp hx).1).1
          have hne := (Finset.mem_filter.mp hx).2
          have : (2 : ℤ) ^ 2 ∣ (2 : ℤ) ^ (b x) := pow_dvd_pow 2 (by omega)
          norm_num at this; exact this
      rw [hF_pow] at hdvd4
      have : (4 : ℤ) ∣ 8 * (2 : ℤ) ^ d := ⟨2 * (2 : ℤ) ^ d, by ring⟩
      have : (4 : ℤ) ∣ 2 := by
        have h := dvd_sub this hdvd4
        have heq : 8 * (2 : ℤ) ^ d - (8 * (2 : ℤ) ^ d - 8 + 6) = 2 := by ring
        rwa [heq] at h
      omega
    -- Upper/lower bounds on E1.card from G-sum: 2 * 2^k < ∑ 2^(k - b x) ≤ 5 * 2^(k - 1)
    have hE1_ge3 : 3 ≤ E1.card := by
      have hub : ∑ x ∈ S_pos, (2 : ℤ) ^ (k - b x) ≤
          (E1.card : ℤ) * (2 : ℤ) ^ (k - 1) + (E2p.card : ℤ) * (2 : ℤ) ^ (k - 2) := by
        rw [← Finset.sum_filter_add_sum_filter_not S_pos (fun x => b x = 1)]
        apply add_le_add
        · rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),
              Finset.sum_const, nsmul_eq_mul]
        · calc ∑ x ∈ E2p, (2 : ℤ) ^ (k - b x)
              ≤ ∑ _x ∈ E2p, (2 : ℤ) ^ (k - 2) := Finset.sum_le_sum fun x hx => by
                  have h1 := (hb_prop x (Finset.mem_filter.mp hx).1).1
                  have hne := (Finset.mem_filter.mp hx).2
                  exact pow_le_pow_right₀ (by norm_num) (by omega)
            _ = (E2p.card : ℤ) * (2 : ℤ) ^ (k - 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      have h2k : (2 : ℤ) ^ k = 4 * (2 : ℤ) ^ (k - 2) := by
        rw [show k = (k - 2) + 2 by omega, pow_add]; norm_num; ring
      have h2k1 : (2 : ℤ) ^ (k - 1) = 2 * (2 : ℤ) ^ (k - 2) := by
        rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]; ring
      have hpos : (0 : ℤ) < (2 : ℤ) ^ (k - 2) := pow_two_int_pos _
      have hpos_d : (0 : ℤ) < 4 * (2 : ℤ) ^ (k - d) := by positivity
      have hE_z : (E1.card : ℤ) + (E2p.card : ℤ) = 6 := by exact_mod_cast hE_card
      have hlt : 8 * (2 : ℤ) ^ (k - 2) < (2 * (E1.card : ℤ) + (E2p.card : ℤ)) * (2 : ℤ) ^ (k - 2) := by
        nlinarith only [hub, hG_inv, h2k, h2k1, hpos_d]
      have hlt' : 8 < 2 * (E1.card : ℤ) + (E2p.card : ℤ) := by nlinarith only [hlt, hpos]
      omega
    have hE1_le4 : E1.card ≤ 4 := by
      by_contra hge5
      have hlb : (E1.card : ℤ) * (2 : ℤ) ^ (k - 1) < ∑ x ∈ S_pos, (2 : ℤ) ^ (k - b x) := by
        rw [← Finset.sum_filter_add_sum_filter_not S_pos (fun x => b x = 1)]
        have h1 : ∑ x ∈ E1, (2 : ℤ) ^ (k - b x) = (E1.card : ℤ) * (2 : ℤ) ^ (k - 1) := by
          rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),
              Finset.sum_const, nsmul_eq_mul]
        have hE2p_ne : E2p.Nonempty := by
          have : E1.card = 5 := by
            have : E1.card ≤ 6 := by omega
            have : E1.card ≠ 6 := fun h => hE1_odd (by rw [h]; decide)
            omega
          rw [← Finset.card_pos]; omega
        have h2 : (0 : ℤ) < ∑ x ∈ E2p, (2 : ℤ) ^ (k - b x) :=
          Finset.sum_pos (fun _ _ => pow_two_int_pos _) hE2p_ne
        linarith
      have h2kd_le : 4 * (2 : ℤ) ^ (k - d) ≤ (2 : ℤ) ^ (k - 1) := by
        have : 4 * (2 : ℤ) ^ (k - d) = (2 : ℤ) ^ (k - d + 2) := by rw [pow_add]; norm_num; ring
        rw [this]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have h2k : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
        (conv_lhs => rw [show k = (k - 1) + 1 by omega]); rw [pow_succ]; ring
      have hpos : (0 : ℤ) < (2 : ℤ) ^ (k - 1) := pow_two_int_pos _
      have h5z : (5 : ℤ) ≤ (E1.card : ℤ) := by exact_mod_cast (show 5 ≤ E1.card by omega)
      nlinarith only [hlb, hG_inv, h2kd_le, h2k, hpos, h5z]
    -- Therefore E1.card = 3 and E2p.card = 3!
    have hE1_3 : E1.card = 3 := by
      have : E1.card ≠ 4 := fun h => hE1_odd (by rw [h]; decide)
      omega
    have hE2p_3 : E2p.card = 3 := by omega
    have hE2p_G : ∑ x ∈ E2p, (2 : ℤ) ^ (k - b x) = (2 : ℤ) ^ (k - 1) + 4 * (2 : ℤ) ^ (k - d) := by
      rw [← Finset.sum_filter_add_sum_filter_not S_pos (fun x => b x = 1)] at hG_inv
      have h1 : ∑ x ∈ E1, (2 : ℤ) ^ (k - b x) = 3 * (2 : ℤ) ^ (k - 1) := by
        rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),
            Finset.sum_const, nsmul_eq_mul, hE1_3]; norm_num
      have h2k : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
        (conv_lhs => rw [show k = (k - 1) + 1 by omega]); rw [pow_succ]; ring
      linarith
    have hE2p_F : ∑ x ∈ E2p, (2 : ℤ) ^ (b x) = 8 * (2 : ℤ) ^ d - 8 := by
      rw [← Finset.sum_filter_add_sum_filter_not S_pos (fun x => b x = 1)] at hF_pow
      have h1 : ∑ x ∈ E1, (2 : ℤ) ^ (b x) = 6 := by
        rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),
            Finset.sum_const, nsmul_eq_mul, hE1_3]; norm_num
      linarith
    -- Let E2 = {x ∈ E2p : b x = 2}, E3p = {x ∈ E2p : b x ≥ 3}.
    -- Since ∑_{E2p} 2^(k - b x) > 2^(k - 1), E2.card ≥ 2!
    let E2 := E2p.filter (fun x => b x = 2)
    let E3p := E2p.filter (fun x => b x ≠ 2)
    have hE2_card_sum : E2.card + E3p.card = 3 := by
      dsimp only [E2, E3p]
      rw [Finset.card_filter_add_card_filter_not, hE2p_3]
    have hE2_ge2 : 2 ≤ E2.card := by
      by_contra hlt2
      have hub : ∑ x ∈ E2p, (2 : ℤ) ^ (k - b x) ≤
          (E2.card : ℤ) * (2 : ℤ) ^ (k - 2) + (E3p.card : ℤ) * (2 : ℤ) ^ (k - 3) := by
        rw [← Finset.sum_filter_add_sum_filter_not E2p (fun x => b x = 2)]
        apply add_le_add
        · rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),
              Finset.sum_const, nsmul_eq_mul]
        · calc ∑ x ∈ E3p, (2 : ℤ) ^ (k - b x)
              ≤ ∑ _x ∈ E3p, (2 : ℤ) ^ (k - 3) := Finset.sum_le_sum fun x hx => by
                  have hxE2p := (Finset.mem_filter.mp hx).1
                  have hne2 := (Finset.mem_filter.mp hx).2
                  have hne1 := (Finset.mem_filter.mp hxE2p).2
                  have h1 := (hb_prop x (Finset.mem_filter.mp hxE2p).1).1
                  exact pow_le_pow_right₀ (by norm_num) (by omega)
            _ = (E3p.card : ℤ) * (2 : ℤ) ^ (k - 3) := by rw [Finset.sum_const, nsmul_eq_mul]
      have h2k1 : (2 : ℤ) ^ (k - 1) = 4 * (2 : ℤ) ^ (k - 3) := by
        rw [show k - 1 = (k - 3) + 2 by omega, pow_add]; norm_num; ring
      have h2k2 : (2 : ℤ) ^ (k - 2) = 2 * (2 : ℤ) ^ (k - 3) := by
        rw [show k - 2 = (k - 3) + 1 by omega, pow_succ]; ring
      have hpos : (0 : ℤ) < (2 : ℤ) ^ (k - 3) := pow_two_int_pos _
      have hpos_d : (0 : ℤ) < 4 * (2 : ℤ) ^ (k - d) := by positivity
      have hle1 : (E2.card : ℤ) ≤ 1 := by exact_mod_cast (show E2.card ≤ 1 by omega)
      have hsumz : (E2.card : ℤ) + (E3p.card : ℤ) = 3 := by exact_mod_cast hE2_card_sum
      nlinarith only [hub, hE2p_G, h2k1, h2k2, hpos, hpos_d, hle1, hsumz]
    -- E2.card ∈ {2, 3}
    have hE2_23 : E2.card = 2 ∨ E2.card = 3 := by omega
    rcases hE2_23 with hE2_2 | hE2_3
    · -- E2.card = 2, E3p.card = 1: single element z with 2^(k - b z) = 4 * 2^(k - d) => b z = d - 2
      have hE3p_1 : E3p.card = 1 := by omega
      obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hE3p_1
      have hzG : (2 : ℤ) ^ (k - b z) = 4 * (2 : ℤ) ^ (k - d) := by
        rw [← Finset.sum_filter_add_sum_filter_not E2p (fun x => b x = 2)] at hE2p_G
        have h1 : ∑ x ∈ E2, (2 : ℤ) ^ (k - b x) = (2 : ℤ) ^ (k - 1) := by
          rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),
              Finset.sum_const, nsmul_eq_mul, hE2_2]
          have : (2 : ℤ) ^ (k - 1) = 2 * (2 : ℤ) ^ (k - 2) := by
            rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]; ring
          push_cast; linarith
        have h2 : ∑ x ∈ E3p, (2 : ℤ) ^ (k - b x) = (2 : ℤ) ^ (k - b z) := by
          rw [hz_eq, Finset.sum_singleton]
        linarith
      have hbz_eq : b z = d - 2 := by
        have h4 : 4 * (2 : ℤ) ^ (k - d) = (2 : ℤ) ^ (k - d + 2) := by rw [pow_add]; norm_num; ring
        rw [h4] at hzG
        have hN : (2 : ℕ) ^ (k - b z) = (2 : ℕ) ^ (k - d + 2) := by exact_mod_cast hzG
        have heq := Nat.pow_right_injective (by norm_num : 1 < 2) hN
        have hzS : z ∈ S_pos := (Finset.mem_filter.mp (Finset.mem_filter.mp (hz_eq ▸ Finset.mem_singleton_self z)).1).1
        have := hb_prop z hzS
        omega
      -- Plug into hE2p_F: 8 + 2^(d - 2) = 8 * 2^d - 8 => 16 = 31 * 2^(d - 2), impossible!
      rw [← Finset.sum_filter_add_sum_filter_not E2p (fun x => b x = 2)] at hE2p_F
      have h1 : ∑ x ∈ E2, (2 : ℤ) ^ (b x) = 8 := by
        rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),
            Finset.sum_const, nsmul_eq_mul, hE2_2]; norm_num
      have h2 : ∑ x ∈ E3p, (2 : ℤ) ^ (b x) = (2 : ℤ) ^ (d - 2) := by
        rw [hz_eq, Finset.sum_singleton, hbz_eq]
      have h2d : (2 : ℤ) ^ d = 4 * (2 : ℤ) ^ (d - 2) := by
        (conv_lhs => rw [show d = (d - 2) + 2 by omega]); rw [pow_add]; norm_num; ring
      change ∑ x ∈ E2, (2 : ℤ) ^ (b x) + ∑ x ∈ E3p, (2 : ℤ) ^ (b x) = 8 * (2 : ℤ) ^ d - 8 at hE2p_F
      rw [h1, h2, h2d] at hE2p_F
      set t : ℤ := (2 : ℤ) ^ (d - 2)
      omega
    · -- E2.card = 3: ∑_{E2p} 2^(b x) = 12 = 8 * 2^d - 8 => 20 = 8 * 2^d, impossible!
      have hE3p_0 : E3p = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [← Finset.sum_filter_add_sum_filter_not E2p (fun x => b x = 2)] at hE2p_F
      have h1 : ∑ x ∈ E2, (2 : ℤ) ^ (b x) = 12 := by
        rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),
            Finset.sum_const, nsmul_eq_mul, hE2_3]; norm_num
      have h2 : ∑ x ∈ E3p, (2 : ℤ) ^ (b x) = 0 := by rw [hE3p_0, Finset.sum_empty]
      change ∑ x ∈ E2, (2 : ℤ) ^ (b x) + ∑ x ∈ E3p, (2 : ℤ) ^ (b x) = 8 * (2 : ℤ) ^ d - 8 at hE2p_F
      rw [h1, h2] at hE2p_F
      set t : ℤ := (2 : ℤ) ^ d
      omega

/-- Unconditional m-free strict shift descent step (via r_step_setup + r_step_pos_Q_pos_uncond_contra). -/
theorem uncond_shift_strict_descent_step {a m k r : ℕ} (hmk : m + k = a)
    (hm : 1 ≤ m) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (hbound : 2 * r * (2 ^ (k - 1) - 1) ≤ (2 ^ r - 1) * (2 ^ (r + 1) - 1))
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
  have hq_hi : q ≤ m + k + r - 1 := by rcases hq'_dich with h | h | h <;> omega
  have hSneg_empty : ∀ x ∈ S, ¬ (p x ≤ m - 1) := by
    intro x hx hneg
    have hQne : (S.filter (fun y => p y ≤ m - 1)).Nonempty :=
      ⟨x, Finset.mem_filter.mpr ⟨hx, hneg⟩⟩
    have hd_le : q - (m + r) ≤ k - 1 := by omega
    have hbound_d : 2 * r * (2 ^ (q - (m + r)) - 1) ≤ (2 ^ r - 1) * (2 ^ (r + 1) - 1) :=
      le_trans (Nat.mul_le_mul_left (2 * r) (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) hd_le) 1)) hbound
    exact r_step_pos_Q_pos_uncond_contra hm (by omega) hr S q p
      (fun y hy => (hp_dich y hy).1) hq_lo hq_hi hF_eq hG_eq hQne hbound_d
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

/-- Iterated unconditional m-free shift descent from r0 up to r0 + t (≤ k - 1). -/
theorem uncond_shift_bound_by_descent {a m k r0 : ℕ} (hmk : m + k = a)
    (hm : 1 ≤ m) (hk : 2 ≤ k) (hr0 : 2 ≤ r0)
    (hbound_all : ∀ r : ℕ, r0 ≤ r → r < k →
      2 * r * (2 ^ (k - 1) - 1) ≤ (2 ^ r - 1) * (2 ^ (r + 1) - 1))
    (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ) (hV : Valid a A u v)
    (hprev : ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card < k → u R = 0 ∧ v R = 0)
    (B : Finset (Fin (2 * a))) (hBsub : B ⊆ Aᶜ) (hBcard : B.card = k) :
    ∀ t : ℕ, r0 + t < k →
      ∀ S : Finset (Fin (2 * a)), S ⊆ A → S.card = m + (r0 + t) →
        ∀ q : ℕ, m + (r0 + t) + 1 ≤ q → F a A u (S ∪ B) = (2 : ℤ) ^ q →
          q + 2 * (t + 1) ≤ m + (r0 + t) + k - 1 := by
  intro t
  induction t with
  | zero =>
    intro hlt S hSsub hScard q hq_lo hFq
    obtain ⟨x, hxS, px, hpx_lo, hFpx⟩ :=
      uncond_shift_strict_descent_step hmk hm hk hr0 (hbound_all r0 (le_refl _) (by omega))
        A u v hV hprev B S hBsub hBcard hSsub (by simpa using hScard) q (by simpa using hq_lo) hFq
    have hcard_er : (S.erase x).card = m + (r0 - 1) := by
      rw [Finset.card_erase_of_mem hxS, hScard]; omega
    obtain ⟨px', hpx'_dich, hFpx', _, _⟩ :=
      subcube_exp_dichotomy hmk hm (by omega) (by omega : 1 ≤ r0 - 1) A u v hV hprev B (S.erase x)
        hBsub hBcard ((Finset.erase_subset x S).trans hSsub) hcard_er
    have hpeq : px' = px := by
      have h2 : (2 : ℤ) ^ px' = (2 : ℤ) ^ px := by linarith
      exact Nat.pow_right_injective (by norm_num : 1 < 2) (by exact_mod_cast h2)
    rw [hpeq] at hpx'_dich
    rcases hpx'_dich with h | h | h <;> omega
  | succ t ih =>
    intro hlt S hSsub hScard q hq_lo hFq
    obtain ⟨x, hxS, px, hpx_lo, hFpx⟩ :=
      uncond_shift_strict_descent_step hmk hm hk (by omega : 2 ≤ r0 + (t + 1))
        (hbound_all (r0 + (t + 1)) (by omega) (by omega))
        A u v hV hprev B S hBsub hBcard hSsub hScard q hq_lo hFq
    have hcard_er : (S.erase x).card = m + (r0 + t) := by
      rw [Finset.card_erase_of_mem hxS, hScard]; omega
    have hrec := ih (by omega) (S.erase x) ((Finset.erase_subset x S).trans hSsub)
      hcard_er px (by omega) hFpx
    omega

/-- Helper: given no positive (m + k - 1)-subsets of A for fixed B, layer k vanishes for ALL T with T ∩ Aᶜ = B. -/
lemma uv_eq_zero_of_no_pos_k_minus_one {a m k : ℕ} (hmk : m + k = a)
    (hm : 1 ≤ m) (hk : 3 ≤ k)
    (A : Finset (Fin (2 * a))) (hA : A.card = a)
    (u v : Finset (Fin (2 * a)) → ℤ) (hV : Valid a A u v)
    (hprev : ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card < k → u R = 0 ∧ v R = 0)
    (B : Finset (Fin (2 * a))) (hBsub : B ⊆ Aᶜ) (hBcard : B.card = k)
    (hno_pos : ∀ S : Finset (Fin (2 * a)), S ⊆ A → S.card = m + (k - 1) →
      ∀ q : ℕ, m + (k - 1) + 1 ≤ q → F a A u (S ∪ B) = (2 : ℤ) ^ q → False)
    (T : Finset (Fin (2 * a))) (hT : T.card = a) (hTB : T ∩ Aᶜ = B) :
    u T = 0 ∧ v T = 0 := by
  have hAcard : A.card = m + k := by omega
  obtain ⟨q, p, hq_dich, hp_dich, hF_eq, hG_eq, _, _, hq_zero, _⟩ :=
    r_step_setup hmk hm (by omega) (by omega : 2 ≤ k) A u v hV hprev B A hBsub hBcard Finset.Subset.rfl hAcard
  have hp_nopos : ∀ x ∈ A, (1 ≤ p x ∧ p x ≤ m - 1) ∨ p x = m + k - 1 := by
    intro x hx
    rcases (hp_dich x hx).1 with hneg | h0 | hpos
    · exact Or.inl hneg
    · exact Or.inr h0
    · have hcard' : (A.erase x).card = m + (k - 1) := by
        rw [Finset.card_erase_of_mem hx, hAcard]; omega
      exact absurd (hno_pos (A.erase x) (Finset.erase_subset x A) hcard' (p x) (by omega) (hp_dich x hx).2)
        False.elim
  have hq_eq : q = m + k := by
    rcases hq_dich with hneg | hzero | hpos
    · exact absurd (r_step_arith_no_neg_of_no_pos_sub (k := k) hm (by omega) hk
        A q p (by simpa using hp_nopos) hneg.1 hneg.2 (by simpa using hF_eq) (by simpa using hG_eq))
        False.elim
    · exact hzero
    · exact absurd (r_step_arith_no_pos_of_no_pos_sub (k := k) hm (by omega) (by omega : 2 ≤ k)
        A q p (by simpa using hp_nopos) hpos.1 hpos.2 (by simpa using hG_eq)) False.elim
  have hTA_sub : T ∩ A ⊆ A := Finset.inter_subset_right
  have hTA_card : (T ∩ A).card = m := by
    have := card_inter_add_compl a A T
    rw [hTB, hBcard] at this; omega
  have hT_eq : (T ∩ A) ∪ B = T := by
    rw [← hTB]; ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
  have hres := hq_zero hq_eq (T ∩ A) (Finset.mem_powersetCard.mpr ⟨hTA_sub, hTA_card⟩)
  rwa [hT_eq] at hres

/-- Unconditional m-free layer vanishing for ANY k ≥ 3 and r0 ≥ 2 with 2 * r0 - 1 ≤ k and
    `∀ r ∈ [r0, k - 1], 2 * r * (2^(k - 1) - 1) ≤ (2^r - 1) * (2^(r + 1) - 1)`. -/
theorem uv_eq_zero_of_uncond_descent {a m k r0 : ℕ} (hmk : m + k = a)
    (hm : 1 ≤ m) (hk : 3 ≤ k) (hr0 : 2 ≤ r0) (hk_ge : 2 * r0 - 1 ≤ k)
    (hbound_all : ∀ r : ℕ, r0 ≤ r → r < k →
      2 * r * (2 ^ (k - 1) - 1) ≤ (2 ^ r - 1) * (2 ^ (r + 1) - 1))
    (A : Finset (Fin (2 * a))) (hA : A.card = a)
    (u v : Finset (Fin (2 * a)) → ℤ) (hV : Valid a A u v)
    (hprev : ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card < k → u R = 0 ∧ v R = 0)
    (T : Finset (Fin (2 * a))) (hT : T.card = a) (hTk : (T ∩ Aᶜ).card = k) :
    u T = 0 ∧ v T = 0 := by
  refine uv_eq_zero_of_no_pos_k_minus_one hmk hm hk A hA u v hV hprev (T ∩ Aᶜ)
    Finset.inter_subset_right hTk ?_ T hT rfl
  intro S hSsub hScard q hq_lo hFq
  set t := k - 1 - r0
  have ht_eq : r0 + t = k - 1 := by omega
  have hbd := uncond_shift_bound_by_descent hmk hm (by omega) hr0 hbound_all A u v hV hprev
    (T ∩ Aᶜ) Finset.inter_subset_right hTk t (by omega) S hSsub
    (by rw [ht_eq]; exact hScard) q (by rw [ht_eq]; exact hq_lo) hFq
  omega

/-- Unconditional k = 3 layer vanishing for ALL a ≥ 4 (no upper bound on a!). -/
theorem uv_eq_zero_of_k_eq_three {a : ℕ} (ha : 4 ≤ a)
    (A : Finset (Fin (2 * a))) (hA : A.card = a)
    (u v : Finset (Fin (2 * a)) → ℤ) (hV : Valid a A u v)
    (hprev : ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card < 3 → u R = 0 ∧ v R = 0)
    (T : Finset (Fin (2 * a))) (hT : T.card = a) (hTk : (T ∩ Aᶜ).card = 3) :
    u T = 0 ∧ v T = 0 := by
  refine uv_eq_zero_of_uncond_descent (m := a - 3) (k := 3) (r0 := 2)
    (by omega) (by omega) (by omega) (by omega) (by omega) ?_ A hA u v hV hprev T hT hTk
  intro r hr_lo hr_hi
  have : r = 2 := by omega
  subst this; norm_num

/-- Unconditional k = 4 layer vanishing for ALL a ≥ 5 (no upper bound on a!):
    r = 3 Q > 0 killed by r_step_pos_Q_pos_uncond_contra (42 ≤ 105), Q = 0 killed by r3_Q0_no_pos. -/
theorem uv_eq_zero_of_k_eq_four {a : ℕ} (ha : 5 ≤ a)
    (A : Finset (Fin (2 * a))) (hA : A.card = a)
    (u v : Finset (Fin (2 * a)) → ℤ) (hV : Valid a A u v)
    (hprev : ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card < 4 → u R = 0 ∧ v R = 0)
    (T : Finset (Fin (2 * a))) (hT : T.card = a) (hTk : (T ∩ Aᶜ).card = 4) :
    u T = 0 ∧ v T = 0 := by
  set m := a - 4
  have hmk : m + 4 = a := by omega
  have hm : 1 ≤ m := by omega
  refine uv_eq_zero_of_no_pos_k_minus_one hmk hm (by omega) A hA u v hV hprev (T ∩ Aᶜ)
    Finset.inter_subset_right hTk ?_ T hT rfl
  intro S hSsub hScard q hq_lo hFq
  obtain ⟨q', p, hq'_dich, hp_dich, hF_eq, hG_eq, hFq', _, _, hcover⟩ :=
    r_step_setup hmk hm (by omega) (by norm_num : 2 ≤ 3) A u v hV hprev (T ∩ Aᶜ) S
      Finset.inter_subset_right hTk hSsub (by simpa using hScard)
  have hqq' : q' = q := by
    have h2 : (2 : ℤ) ^ q' = (2 : ℤ) ^ q := by linarith
    exact Nat.pow_right_injective (by norm_num : 1 < 2) (by exact_mod_cast h2)
  rw [hqq'] at hq'_dich hF_eq hG_eq hFq' hcover
  have hq_hi : q ≤ m + 4 + 3 - 1 := by rcases hq'_dich with h | h | h <;> omega
  have hnoQ : ¬ (S.filter (fun y => p y ≤ m - 1)).Nonempty := by
    intro hQne
    have hd_le : q - (m + 3) ≤ 3 := by omega
    have hbd : 2 * 3 * (2 ^ (q - (m + 3)) - 1) ≤ (2 ^ 3 - 1) * (2 ^ (3 + 1) - 1) := by
      calc 2 * 3 * (2 ^ (q - (m + 3)) - 1) ≤ 2 * 3 * (2 ^ 3 - 1) :=
            Nat.mul_le_mul_left 6 (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) hd_le) 1)
        _ ≤ (2 ^ 3 - 1) * (2 ^ (3 + 1) - 1) := by norm_num
    exact r_step_pos_Q_pos_uncond_contra (r := 3) hm (by omega) (by norm_num) S q p
      (fun y hy => (hp_dich y hy).1) (by omega) (by omega) hF_eq hG_eq hQne hbd
  have hcov3 : 3 ≤ (S.filter (fun x => p x ≠ m + 2)).card := by
    by_contra hlt
    have hqeq : q = m + 3 := hcover (by simpa [show m + 3 - 1 = m + 2 by omega] using hlt)
    omega
  exact r3_Q0_no_pos (k := 4) hm (by omega) S q p
    (fun y hy => by simpa [show m + 3 - 1 = m + 2 by omega, show m + 4 + 3 - 2 = m + 4 + 1 by omega] using (hp_dich y hy).1)
    (by omega) (by omega)
    (by simpa [show m + 3 - 1 = m + 2 by omega] using hF_eq)
    (by simpa [show m + 4 + 3 - 1 = m + 4 + 2 by omega] using hG_eq)
    hcov3 hnoQ

/-- Unconditional k = 5 layer vanishing for ALL a ≥ 6 (no upper bound on a!). -/
theorem uv_eq_zero_of_k_eq_five {a : ℕ} (ha : 6 ≤ a)
    (A : Finset (Fin (2 * a))) (hA : A.card = a)
    (u v : Finset (Fin (2 * a)) → ℤ) (hV : Valid a A u v)
    (hprev : ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card < 5 → u R = 0 ∧ v R = 0)
    (T : Finset (Fin (2 * a))) (hT : T.card = a) (hTk : (T ∩ Aᶜ).card = 5) :
    u T = 0 ∧ v T = 0 := by
  refine uv_eq_zero_of_uncond_descent (m := a - 5) (k := 5) (r0 := 3)
    (by omega) (by omega) (by omega) (by omega) (by omega) ?_ A hA u v hV hprev T hT hTk
  intro r hr_lo hr_hi
  have : r = 3 ∨ r = 4 := by omega
  rcases this with rfl | rfl <;> norm_num

/-- Unconditional k = 6 layer vanishing for ALL a ≥ 7 (no upper bound on a!):
    r = 5 steps to r = 4 with d ≥ 3 (120 ≤ 1953), then r = 4 Q > 0 killed by
    r_step_pos_Q_pos_uncond_contra (248 ≤ 465) and Q = 0 killed by r4_Q0_d_ge_3_no_pos. -/
theorem uv_eq_zero_of_k_eq_six {a : ℕ} (ha : 7 ≤ a)
    (A : Finset (Fin (2 * a))) (hA : A.card = a)
    (u v : Finset (Fin (2 * a)) → ℤ) (hV : Valid a A u v)
    (hprev : ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card < 6 → u R = 0 ∧ v R = 0)
    (T : Finset (Fin (2 * a))) (hT : T.card = a) (hTk : (T ∩ Aᶜ).card = 6) :
    u T = 0 ∧ v T = 0 := by
  set m := a - 6
  have hmk : m + 6 = a := by omega
  have hm : 1 ≤ m := by omega
  refine uv_eq_zero_of_no_pos_k_minus_one hmk hm (by omega) A hA u v hV hprev (T ∩ Aᶜ)
    Finset.inter_subset_right hTk ?_ T hT rfl
  intro S5 hS5sub hS5card q5 hq5_lo hFq5
  -- Step 1: r = 5 -> r = 4 with px ≥ q5 + 1 ≥ m + 7 (d ≥ 3)
  obtain ⟨x, hxS5, q4, hq4_lo, hFq4⟩ :=
    uncond_shift_strict_descent_step hmk hm (by omega) (r := 5) (by norm_num) (by norm_num)
      A u v hV hprev (T ∩ Aᶜ) S5 Finset.inter_subset_right hTk hS5sub (by simpa using hS5card)
      q5 (by omega) hFq5
  set S4 := S5.erase x
  have hS4sub : S4 ⊆ A := (Finset.erase_subset x S5).trans hS5sub
  have hS4card : S4.card = m + 4 := by rw [Finset.card_erase_of_mem hxS5, hS5card]; omega
  obtain ⟨q4', p, hq4'_dich, hp_dich, hF_eq, hG_eq, hFq4', _, _, hcover⟩ :=
    r_step_setup hmk hm (by omega) (r := 4) (by norm_num) A u v hV hprev (T ∩ Aᶜ) S4
      Finset.inter_subset_right hTk hS4sub hS4card
  have hqq' : q4' = q4 := by
    have h2 : (2 : ℤ) ^ q4' = (2 : ℤ) ^ q4 := by linarith
    exact Nat.pow_right_injective (by norm_num : 1 < 2) (by exact_mod_cast h2)
  rw [hqq'] at hq4'_dich hF_eq hG_eq hFq4' hcover
  have hq4_hi : q4 ≤ m + 6 + 4 - 1 := by rcases hq4'_dich with h | h | h <;> omega
  have hnoQ : ¬ (S4.filter (fun y => p y ≤ m - 1)).Nonempty := by
    intro hQne
    have hd_le : q4 - (m + 4) ≤ 5 := by omega
    have hbd : 2 * 4 * (2 ^ (q4 - (m + 4)) - 1) ≤ (2 ^ 4 - 1) * (2 ^ (4 + 1) - 1) := by
      calc 2 * 4 * (2 ^ (q4 - (m + 4)) - 1) ≤ 2 * 4 * (2 ^ 5 - 1) :=
            Nat.mul_le_mul_left 8 (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) hd_le) 1)
        _ ≤ (2 ^ 4 - 1) * (2 ^ (4 + 1) - 1) := by norm_num
    exact r_step_pos_Q_pos_uncond_contra (r := 4) hm (by omega) (by norm_num) S4 q4 p
      (fun y hy => (hp_dich y hy).1) (by omega) (by omega) hF_eq hG_eq hQne hbd
  have hp_noneg : ∀ y ∈ S4, p y = m + 3 ∨ (m + 4 ≤ p y ∧ p y ≤ m + 6 + 2) := by
    intro y hy
    rcases (hp_dich y hy).1 with hneg | h0 | hpos
    · exact absurd ⟨y, Finset.mem_filter.mpr ⟨hy, hneg.2⟩⟩ hnoQ
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hcov4 : 4 ≤ (S4.filter (fun y => p y ≠ m + 3)).card := by
    by_contra hlt
    have hqeq : q4 = m + 4 := hcover (by simpa [show m + 4 - 1 = m + 3 by omega] using hlt)
    omega
  exact r4_Q0_d_ge_3_no_pos (k := 6) hm (by omega) S4 q4 p hp_noneg (by omega) (by omega)
    (by simpa [show m + 4 - 1 = m + 3 by omega] using hF_eq)
    (by simpa [show m + 6 + 4 - 1 = m + 6 + 3 by omega] using hG_eq)
    hcov4

/-- Base k = a (R = Aᶜ): u Aᶜ = 0 ∧ v Aᶜ = 0. -/
lemma uv_Ac_eq_zero {a : ℕ} (A : Finset (Fin (2 * a))) (_hA : A.card = a)
    (u v : Finset (Fin (2 * a)) → ℤ) (hV : Valid a A u v)
    (R : Finset (Fin (2 * a))) (hR : R.card = a) (hRAc : (R ∩ Aᶜ).card = a) :
    u R = 0 ∧ v R = 0 := by
  have hsub : R ⊆ Aᶜ := by
    have : R ∩ Aᶜ = R := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    rw [← this]; exact Finset.inter_subset_right
  have hRA : (R ∩ A).card = 0 := by
    have := card_inter_add_compl a A R; omega
  obtain ⟨_, _, hmul, hF1, _⟩ := hV R
  have hF_one : F a A u R = 1 := hF1.mpr hsub
  have hpow : R.powersetCard a = {R} := by
    ext S; simp only [Finset.mem_powersetCard, Finset.mem_singleton]
    exact ⟨fun ⟨hS, hc⟩ => Finset.eq_of_subset_of_card_le hS (by omega),
           fun h => by subst h; exact ⟨Finset.Subset.rfl, hR⟩⟩
  have hF_eq : F a A u R = 1 + u R := by
    unfold F; rw [hRA, hpow, Finset.sum_singleton]; norm_num
  have hG_eq : G a A v R = (2 : ℤ) ^ a + v R := by
    unfold G; rw [hRAc, hpow, Finset.sum_singleton]
  have hu : u R = 0 := by linarith
  rw [hF_one, one_mul, hR] at hmul
  have hv : v R = 0 := by linarith
  exact ⟨hu, hv⟩

/-- Complete low-strip closure: given k ≤ 2 vanishing (from BalancedPolyZeroEdge),
    ALL layers 0 ≤ k ≤ 6 vanish for EVERY a ≥ 3 (no upper bound on a!). -/
theorem all_zero_of_k_le_six {a : ℕ} (ha : 3 ≤ a)
    (A : Finset (Fin (2 * a))) (hA : A.card = a)
    (u v : Finset (Fin (2 * a)) → ℤ) (hV : Valid a A u v)
    (hk12 : ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card ≤ 2 → u R = 0 ∧ v R = 0) :
    ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card ≤ 6 → u R = 0 ∧ v R = 0 := by
  have hk3 : ∀ R, R.card = a → (R ∩ Aᶜ).card < 4 → u R = 0 ∧ v R = 0 := by
    intro R hR hlt
    by_cases h2 : (R ∩ Aᶜ).card ≤ 2
    · exact hk12 R hR h2
    · have h3 : (R ∩ Aᶜ).card = 3 := by omega
      by_cases ha3 : a = 3
      · exact uv_Ac_eq_zero A hA u v hV R hR (by omega)
      · exact uv_eq_zero_of_k_eq_three (by omega) A hA u v hV (fun R' hR' h' => hk12 R' hR' (by omega)) R hR h3
  have hk4 : ∀ R, R.card = a → (R ∩ Aᶜ).card < 5 → u R = 0 ∧ v R = 0 := by
    intro R hR hlt
    by_cases h3 : (R ∩ Aᶜ).card < 4
    · exact hk3 R hR h3
    · have h4 : (R ∩ Aᶜ).card = 4 := by omega
      have ha4 : 4 ≤ a := by
        have := Finset.card_le_card (Finset.inter_subset_left (s₁ := R) (s₂ := Aᶜ)); omega
      by_cases heq : a = 4
      · exact uv_Ac_eq_zero A hA u v hV R hR (by omega)
      · exact uv_eq_zero_of_k_eq_four (by omega) A hA u v hV hk3 R hR h4
  have hk5 : ∀ R, R.card = a → (R ∩ Aᶜ).card < 6 → u R = 0 ∧ v R = 0 := by
    intro R hR hlt
    by_cases h4 : (R ∩ Aᶜ).card < 5
    · exact hk4 R hR h4
    · have h5 : (R ∩ Aᶜ).card = 5 := by omega
      have ha5 : 5 ≤ a := by
        have := Finset.card_le_card (Finset.inter_subset_left (s₁ := R) (s₂ := Aᶜ)); omega
      by_cases heq : a = 5
      · exact uv_Ac_eq_zero A hA u v hV R hR (by omega)
      · exact uv_eq_zero_of_k_eq_five (by omega) A hA u v hV hk4 R hR h5
  intro R hR hle6
  by_cases h5 : (R ∩ Aᶜ).card < 6
  · exact hk5 R hR h5
  · have h6 : (R ∩ Aᶜ).card = 6 := by omega
    have ha6 : 6 ≤ a := by
      have := Finset.card_le_card (Finset.inter_subset_left (s₁ := R) (s₂ := Aᶜ)); omega
    by_cases heq : a = 6
    · exact uv_Ac_eq_zero A hA u v hV R hR (by omega)
    · exact uv_eq_zero_of_k_eq_six (by omega) A hA u v hV hk5 R hR h6

/-- Symmetric low-strip closure: ALL layers 0 ≤ m ≤ 6 vanish for EVERY a ≥ 3. -/
theorem all_zero_of_m_le_six {a : ℕ} (ha : 3 ≤ a)
    (A : Finset (Fin (2 * a))) (hA : A.card = a)
    (u v : Finset (Fin (2 * a)) → ℤ) (hV : Valid a A u v)
    (hm12 : ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ A).card ≤ 2 → u R = 0 ∧ v R = 0) :
    ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ A).card ≤ 6 → u R = 0 ∧ v R = 0 := by
  have hAc : Aᶜ.card = a := card_Ac a A hA
  have hV' := valid_symm a A u v hV
  have hres := all_zero_of_k_le_six ha Aᶜ hAc v u hV' (fun R hR hle => by
    rw [compl_compl] at hle
    exact (hm12 R hR hle).symm)
  intro R hR hle
  exact (hres R hR (by rwa [compl_compl])).symm

/-- Complete uniform rigidity of d3cc2a9dd8f7 for ALL 3 ≤ a ≤ 261 (given k ≤ 2 vanishing
    from BalancedPolyZeroEdge): combines k = 0..6 (all a) with uv_eq_zero_of_exp_bound at
    r0 = 4 (m = a - k ≤ 261 - 7 = 254, 2 * (m + 4) ≤ 516 < 517 = 2 * 4^4 + 4 + 1). -/
theorem all_zero_of_a_le_261 {a : ℕ} (ha : 3 ≤ a) (ha_ub : a ≤ 261)
    (A : Finset (Fin (2 * a))) (hA : A.card = a)
    (u v : Finset (Fin (2 * a)) → ℤ) (hV : Valid a A u v)
    (hk12 : ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card ≤ 2 → u R = 0 ∧ v R = 0) :
    ∀ R : Finset (Fin (2 * a)), R.card = a → u R = 0 ∧ v R = 0 := by
  have hk6 := all_zero_of_k_le_six ha A hA u v hV hk12
  suffices h : ∀ k : ℕ, k ≤ a →
      ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card = k → u R = 0 ∧ v R = 0 by
    intro R hR
    have hle : (R ∩ Aᶜ).card ≤ a := by
      have := Finset.card_le_card (Finset.inter_subset_left (s₁ := R) (s₂ := Aᶜ)); omega
    exact h (R ∩ Aᶜ).card hle R hR rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hka R hR hRk
    by_cases h6 : k ≤ 6
    · exact hk6 R hR (by omega)
    · by_cases htop : k = a
      · exact uv_Ac_eq_zero A hA u v hV R hR (by omega)
      · have hprev : ∀ R' : Finset (Fin (2 * a)), R'.card = a → (R' ∩ Aᶜ).card < k →
            u R' = 0 ∧ v R' = 0 := fun R' hR' hlt' =>
          ih (R' ∩ Aᶜ).card hlt' (by omega) R' hR' rfl
        have hsize : 2 * ((a - k) + 4) < 2 * 4 ^ 4 + 4 + 1 := by omega
        exact uv_eq_zero_of_exp_bound (m := a - k) (k := k) (r0 := 4)
          (by omega) (by omega) (by omega) (by omega) hsize A hA u v hV hprev R hR hRk

/-- Row d3cc2a9dd8f7 settled completely for ALL 3 ≤ a ≤ 261 (given k ≤ 2 vanishing). -/
theorem no_neg_u_of_a_le_261 {a : ℕ} (ha : 3 ≤ a) (ha_ub : a ≤ 261)
    (A : Finset (Fin (2 * a))) (hA : A.card = a)
    (u v : Finset (Fin (2 * a)) → ℤ) (hV : Valid a A u v)
    (hk12 : ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card ≤ 2 → u R = 0 ∧ v R = 0)
    (T : Finset (Fin (2 * a))) (hT : T.card = a) (_hTnot : ¬ T ⊆ A) (hu : u T < 0) : False := by
  have h0 := (all_zero_of_a_le_261 ha ha_ub A hA u v hV hk12 T hT).1
  omega

end BalancedPolyLowStrip
