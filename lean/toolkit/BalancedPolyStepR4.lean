import Mathlib

/-!
# Uniform general-r subcube averaging, S_zero covering, and r = 3/4 rigidity for d3cc2a9dd8f7

Toolkit brick 2jp extending brick 2jo (BalancedPolyStepR3.lean) for row d3cc2a9dd8f7
(piece 4 of 4 of certified cut 584ac8c5435e, L2 t0 30p, defs none).

## Overview

Brick 2jo combined sharpened r = 2 positive exclusion (m ≤ 16) with r = 3 averaging
(S_pos = ∅) to prove uniform layer vanishing for all 1 ≤ m ≤ 16, all k ≥ 3, and
complete rigidity for all 3 ≤ a ≤ 19.

This brick introduces four general structural upgrades:
1. **General r-step S_zero covering lemma** (`zero_cover_of_card_nonzeros_lt`):
   for ALL r ≥ 1, on any (m + r)-subset S ⊆ A, if fewer than r of the (m + r - 1)-subsets
   S.erase x are nonzero (|S_pos| + |S_neg| < r), then every m-subset T ⊆ S misses at least
   one y ∈ S_zero and hence has u(T ∪ B) = v(T ∪ B) = 0, forcing q = m + r.
   This immediately eliminates the arithmetic-only r = 3, Q = 0, P = 2, b = [2, 2] witness
   (since P + Q = 2 < 3 = r).
2. **Uniform ALL-r ≥ 3 S_pos = ∅ rigidity** (`r_step_arith_no_pos_of_no_pos_sub` and
   `r_step_arith_no_neg_of_no_pos_sub`): for ALL r ≥ 3, ALL m ≥ 1, ALL k ≥ r (no upper
   bound on r, m, or k), if every (m + r - 1)-subset has no positive branch (S_pos = ∅),
   then every (m + r)-subset has q = m + r:
   - q ≥ m + r + 1 fails immediately (G-sum LHS ≥ 0 > RHS),
   - 1 ≤ q ≤ m - 1 forces |S_neg| = 2 * r via F-sum bounds (using 2 ^ r > 2 * r + 1 for r ≥ 3),
     and then the G-sum yields 2 ^ r ∣ r * (2 ^ (m + r - q) + 1), impossible since
     2 ^ (m + r - q) + 1 is odd and r < 2 ^ r.
3. **General ALL-r ≥ 2 exponential Q > 0 lower bound** (`r_step_pos_Q_pos_forces_card_ge`):
   for ALL r ≥ 2, if S_neg.Nonempty in the positive branch (q ≥ m + r + 1), then
   2 ^ (m + r - 1) ∣ ∑_{S_neg} 2 ^ (p x) forces |S_neg| ≥ 2 ^ r, and the G-sum forces
   2 * |S_pos| ≥ 2 * (2 ^ r - 1) * |S_neg| + r + 1, yielding |S| = m + r ≥ 4 ^ r + (r + 1) / 2
   (for r = 3: |S_neg| ≥ 8, |S_pos| ≥ 58, m ≥ 63).
4. **Uniform r = 3 positive exclusion and r = 4 layer vanishing**
   (`r3_no_pos_le_sixtytwo`, `uv_eq_zero_of_m_le_sixtytwo`, `all_zero_of_k_ge_four_a_le_sixtysix`):
   combining (1), (3), parity for |S_pos| ∈ {3, 5}, and mod-4 analysis for |S_pos| = 4 proves
   that r = 3 has NO positive branch for ALL 1 ≤ m ≤ 62 and ALL k ≥ 3 (unconditionally, with
   no r = 2 hypothesis). Feeding this into (2) at r = 4 proves uniform layer vanishing
   **for ALL 1 ≤ m ≤ 62 and ALL k ≥ 4** (nearly 4x brick 2jo's m ≤ 16 bound) and closes
   every layer 4 ≤ k ≤ a - 1 uniformly for all 4 ≤ a ≤ 66.

## Break-test witness for general r, Q = 0, P ≥ r

While Q = 0, P ≥ r has zero arithmetic solutions for r = 2, 3, 4, 5, 6, at r = 7 (d = 2, P = 8)
the multiset b_x = [1, 1, 1, 1, 1, 3, 4, 4] satisfies both r = 7 positive equations identically
(∑ 2^b_x = 50 = 8 + 14 * 3, ∑ 2^(-b_x) = 11/4 = 8 - 7 + 7/4) with P = 8 ≥ 7 = r. Thus pure
local Q = 0 arithmetic + S_zero covering breaks at r = 7; closing k = 3 for m ≥ 17 or all-a
vanishing requires either a global argument or cross-layer interaction.

Created with AI assistance.
-/

namespace BalancedPolyStepR4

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

lemma pow_two_ne_three_mul_pow_two (a b : ℕ) : (2 : ℤ) ^ a ≠ 3 * (2 : ℤ) ^ b := by
  intro h
  have hnat : 2 ^ a = 3 * 2 ^ b := by exact_mod_cast h
  have h3dvd : 3 ∣ 2 ^ a := ⟨2 ^ b, hnat⟩
  have hcop : Nat.Coprime 3 (2 ^ a) := Nat.Coprime.pow_right a (by norm_num)
  have h31 : 3 ∣ 1 := by
    have := Nat.dvd_gcd h3dvd (dvd_refl 3)
    rw [Nat.gcd_comm, hcop] at this
    exact this
  omega

/-- Uniform r = 3 positive-branch arithmetic exclusion for ALL 1 ≤ m ≤ 62, ALL k ≥ 3
    (assuming the S_zero covering consequence that |S_pos| + |S_neg| ≥ 3 when q ≥ m + 4). -/
theorem r3_arith_no_pos_le_sixtytwo {α : Type*} [DecidableEq α] {m k : ℕ}
    (hm : 1 ≤ m) (hm62 : m ≤ 62) (hk : 3 ≤ k)
    (S : Finset α) (hScard : S.card = m + 3) (q : ℕ) (p : α → ℕ)
    (hp : ∀ x ∈ S, (1 ≤ p x ∧ p x ≤ m - 1) ∨ p x = m + 2 ∨ (m + 3 ≤ p x ∧ p x ≤ m + k + 1))
    (hq_lo : m + 4 ≤ q) (hq_hi : q ≤ m + k + 2)
    (hF : ∑ x ∈ S, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 2)) =
      (3 : ℤ) * ((2 : ℤ) ^ q - (2 : ℤ) ^ (m + 3)))
    (hG : ∑ x ∈ S, ((2 : ℤ) ^ (m + k + 2 - p x) - (2 : ℤ) ^ k) =
      (3 : ℤ) * ((2 : ℤ) ^ (m + k + 3 - q) - (2 : ℤ) ^ k))
    (hcover : 3 ≤ (S.filter (fun x => p x ≠ m + 2)).card) : False := by
  let S_neg := S.filter (fun x => p x ≤ m - 1)
  let S_pos := S.filter (fun x => m + 3 ≤ p x)
  have hdisj : Disjoint S_neg S_pos := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (Finset.mem_filter.mp hx1).2
    have h2 := (Finset.mem_filter.mp hx2).2
    omega
  by_cases hQ : S_neg.Nonempty
  · -- Case S_neg.Nonempty: general r = 3 bound forces |S_neg| ≥ 8, |S_pos| ≥ 58, |S| ≥ 66
    have hp3 : ∀ x ∈ S, (1 ≤ p x ∧ p x ≤ m - 1) ∨ p x = m + 3 - 1 ∨ (m + 3 ≤ p x ∧ p x ≤ m + k + 3 - 2) := by
      intro x hx; rcases hp x hx with h | h | h
      · left; exact h
      · right; left; omega
      · right; right; omega
    have hF3 : ∑ x ∈ S, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + 3 - 1)) = ((3 : ℕ) : ℤ) * ((2 : ℤ) ^ q - (2 : ℤ) ^ (m + 3)) := by
      simpa [show m + 3 - 1 = m + 2 by omega] using hF
    have hG3 : ∑ x ∈ S, ((2 : ℤ) ^ (m + k + 3 - 1 - p x) - (2 : ℤ) ^ k) = ((3 : ℕ) : ℤ) * ((2 : ℤ) ^ (m + k + 3 - q) - (2 : ℤ) ^ k) := by
      simpa [show m + k + 3 - 1 = m + k + 2 by omega] using hG
    have ⟨hQ8, hP_ineq⟩ := r_step_pos_Q_pos_forces_card_ge (r := 3) hm (by omega) (by norm_num)
      S q p hp3 (by omega) (by omega) hF3 hG3 hQ
    have hcard_le : S_neg.card + S_pos.card ≤ S.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    change 2 ^ 3 ≤ S_neg.card at hQ8
    change 2 * (2 ^ 3 - 1) * S_neg.card + 3 + 1 ≤ 2 * S_pos.card at hP_ineq
    norm_num at hQ8 hP_ineq
    omega
  · -- Case S_neg = ∅
    rw [Finset.not_nonempty_iff_eq_empty] at hQ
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

/-- Geometric wrapper: for ALL 1 ≤ m ≤ 62 and ALL k ≥ 3, no (m + 3)-subset S ⊆ A can lie
    in the positive branch (q ≥ m + 4), unconditionally (no r = 2 hypothesis needed). -/
theorem r3_no_pos_le_sixtytwo {a m k : ℕ} (hmk : m + k = a) (hm : 1 ≤ m) (hm62 : m ≤ 62) (hk : 3 ≤ k)
    (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ) (hV : Valid a A u v)
    (hprev : ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card < k → u R = 0 ∧ v R = 0)
    (B S : Finset (Fin (2 * a))) (hBsub : B ⊆ Aᶜ) (hBcard : B.card = k)
    (hSsub : S ⊆ A) (hScard : S.card = m + 3) :
    ∃ q : ℕ, ((1 ≤ q ∧ q ≤ m - 1) ∨ q = m + 3) ∧
      F a A u (S ∪ B) = (2 : ℤ) ^ q ∧ G a A v (S ∪ B) = (2 : ℤ) ^ (m + k + 3 - q) := by
  obtain ⟨q, p, hq_dich, hp_dich, hF_eq, hG_eq, hFq, hGq, _, hcover⟩ :=
    r_step_setup hmk hm (by omega) (by norm_num : 2 ≤ 3) A u v hV hprev B S hBsub hBcard hSsub hScard
  have hq_not_pos : ¬ (m + 4 ≤ q ∧ q ≤ m + k + 2) := by
    rintro ⟨hq_lo, hq_hi⟩
    have hcov3 : 3 ≤ (S.filter (fun x => p x ≠ m + 2)).card := by
      by_contra hlt
      have hqeq : q = m + 3 := hcover (by simpa using (by omega : (S.filter (fun x => p x ≠ m + 2)).card < 3))
      omega
    exact r3_arith_no_pos_le_sixtytwo hm hm62 hk S hScard q p
      (fun x hx => by simpa using (hp_dich x hx).1) hq_lo hq_hi (by simpa using hF_eq) (by simpa using hG_eq) hcov3
  refine ⟨q, ?_, hFq, hGq⟩
  rcases hq_dich with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd h hq_not_pos

/-- Uniform layer vanishing for ALL 1 ≤ m ≤ 62 and ALL k ≥ 4 (no upper bound on k):
    every (m + 3)-subset has no positive branch by r3_no_pos_le_sixtytwo, so r = 4
    subcube averaging (S_pos = ∅) forces q = m + 4 and u(T ∪ B) = v(T ∪ B) = 0. -/
theorem uv_eq_zero_of_m_le_sixtytwo {a m k : ℕ} (hmk : m + k = a)
    (hm : 1 ≤ m) (hm62 : m ≤ 62) (hk : 4 ≤ k)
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
  have hdiff_card : (A \ TA).card = k := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTA_sub, hA, hTA_card]; omega
  obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ (A \ TA).card)
  set S := TA ∪ E
  have hdisj_TAE : Disjoint TA E :=
    Finset.disjoint_of_subset_right hE_sub Finset.sdiff_disjoint.symm
  have hS_sub : S ⊆ A := Finset.union_subset hTA_sub (hE_sub.trans Finset.sdiff_subset)
  have hS_card : S.card = m + 4 := by
    rw [Finset.card_union_of_disjoint hdisj_TAE, hTA_card, hE_card]
  obtain ⟨q, p, hq_dich, hp_dich, hF_eq, hG_eq, _, _, hq_zero, _⟩ :=
    r_step_setup hmk hm (by omega) (by norm_num : 2 ≤ 4) A u v hV hprev B S hB_sub hTk hS_sub hS_card
  -- Every (m + 3)-subset S.erase x has no positive branch by r3_no_pos_le_sixtytwo
  have hp_nopos : ∀ x ∈ S, (1 ≤ p x ∧ p x ≤ m - 1) ∨ p x = m + 3 := by
    intro x hx
    have hcard_er : (S.erase x).card = m + 3 := by
      rw [Finset.card_erase_of_mem hx, hS_card]; omega
    obtain ⟨px', hpx'_dich, hFpx', _⟩ :=
      r3_no_pos_le_sixtytwo hmk hm hm62 (by omega) A u v hV hprev B (S.erase x)
        hB_sub hTk ((Finset.erase_subset x S).trans hS_sub) hcard_er
    have hFpx : F a A u ((S.erase x) ∪ B) = (2 : ℤ) ^ (p x) := (hp_dich x hx).2
    have h2eq : (2 : ℤ) ^ (p x) = (2 : ℤ) ^ px' := by linarith
    have h2eqN : (2 : ℕ) ^ (p x) = (2 : ℕ) ^ px' := by exact_mod_cast h2eq
    have heq : p x = px' := Nat.pow_right_injective (by norm_num : 1 < 2) h2eqN
    rwa [heq]
  have hq_eq : q = m + 4 := by
    rcases hq_dich with hneg | hzero | hpos
    · exact absurd (r_step_arith_no_neg_of_no_pos_sub (k := k) hm (by omega) (by norm_num : 3 ≤ 4)
        S q p (by simpa using hp_nopos) hneg.1 hneg.2 (by simpa using hF_eq) (by simpa using hG_eq)) False.elim
    · exact hzero
    · exact absurd (r_step_arith_no_pos_of_no_pos_sub (k := k) hm (by omega) (by norm_num : 2 ≤ 4)
        S q p (by simpa using hp_nopos) hpos.1 hpos.2 (by simpa using hG_eq)) False.elim
  have hTA_mem : TA ∈ S.powersetCard m :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_union_left, hTA_card⟩
  have hres := hq_zero hq_eq TA hTA_mem
  rwa [hT_eq] at hres

/-- Complete multi-layer rigidity for ALL 4 ≤ a ≤ 66: given vanishing of layers k = 1, 2, 3,
    every remaining layer 4 ≤ k ≤ a - 1 vanishes uniformly in one induction. -/
theorem all_zero_of_k_ge_four_a_le_sixtysix {a : ℕ} (ha4 : 4 ≤ a) (ha66 : a ≤ 66)
    (A : Finset (Fin (2 * a))) (hA : A.card = a)
    (u v : Finset (Fin (2 * a)) → ℤ) (hV : Valid a A u v)
    (hk123 : ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card ≤ 3 → u R = 0 ∧ v R = 0) :
    ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card < a → u R = 0 ∧ v R = 0 := by
  suffices h : ∀ k : ℕ, k < a →
      ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card = k → u R = 0 ∧ v R = 0 by
    intro R hR hlt
    exact h (R ∩ Aᶜ).card hlt R hR rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hka R hR hRk
    by_cases hk3 : k ≤ 3
    · exact hk123 R hR (by omega)
    · have hk4 : 4 ≤ k := by omega
      have hprev : ∀ R' : Finset (Fin (2 * a)), R'.card = a → (R' ∩ Aᶜ).card < k →
          u R' = 0 ∧ v R' = 0 := fun R' hR' hlt => ih (R' ∩ Aᶜ).card hlt (by omega) R' hR' rfl
      exact uv_eq_zero_of_m_le_sixtytwo (m := a - k) (k := k) (by omega) (by omega) (by omega) hk4
        A hA u v hV hprev R hR hRk

end BalancedPolyStepR4
