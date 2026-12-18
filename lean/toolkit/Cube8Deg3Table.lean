import Mathlib

/-!
# Degree-3 Integer Tables on an 8-Cube: Lagrange Interpolation Bound

Offline proof of OpenGoat pnp task `92b0cc039b69` (piece 1 of 2 of a certified cut, depth 1):
for any degree-3 integer table `F(S) = ∑_{|U| ≤ 3, U ⊆ S} c(U)` on subsets of an 8-element set `T`
such that `F(S) ∣ 2^{|S|}` for all `S ⊆ T`, we have `F(∅) * F(T) ≤ 237 < 256`, hence
`F(∅) * F(T) ≠ 256`.

DMP / PDL IM frame:
- COUNT: 4 levels of the 8-cube (`k = 0, 1, 3, 7`) determine level `k = 8` for any degree-3 table;
  4 cases `|U| ∈ {0, 1, 2, 3}` for the binomial identity `24·N(8) = -40·N(0) + 10·N(1) - N(3) + 5·N(7)`.
- WHY-LINKS:
  1. `F(∅) ∣ 2^0 = 1` forces `F(∅) ∈ {1, -1}`, so `G(S) := F(∅) * F(S)` satisfies `G(∅) = 1`
     and `|G(S)| ≤ 2^{|S|}` for all `S ⊆ T`.
  2. Symmetrizing `G` by level gives `s(k) = ∑_{|S|=k, S ⊆ T} G(S)`, which is a linear
     combination of `N(U, k) = |{S ⊆ T : |S| = k, U ⊆ S}| = C(8 - |U|, k - |U|)` over `|U| ≤ 3`.
  3. Lagrange interpolation of degree-≤3 polynomials at `(0, 1, 3, 7)` gives the integer identity
     `24 * s(8) = -40 * s(0) + 10 * s(1) - s(3) + 5 * s(7)`.
  4. Level bounds `s(0) = 1`, `s(1) ≤ 16`, `s(3) ≥ -448`, `s(7) ≤ 1024` yield
     `24 * G(T) ≤ -40 + 160 + 448 + 5120 = 5688 < 6144 = 24 * 256`.
- TICKS: 3 (subset-counting bijection, degree-3 Lagrange identity, integer level-bound arithmetic).
- BREAK: checked `U ⊈ T` (all `N(U, k) = 0`) and `|U| ∈ {0, 1, 2, 3}`; the hypothesis
  `65 ≤ F(∅) * F(T)` is slack (not needed for `≠ 256`).
-/

open Finset

namespace Cube8Deg3Table

private lemma card_powersetCard_filter_superset {α : Type*} [DecidableEq α]
    (T U : Finset α) (hUT : U ⊆ T) (k : ℕ) :
    ((T.powersetCard k).filter (fun S => U ⊆ S)).card =
      if U.card ≤ k then Nat.choose (T.card - U.card) (k - U.card) else 0 := by
  split_ifs with hk
  · have hTU : (T \ U).card = T.card - U.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hUT]
    rw [← hTU, ← Finset.card_powersetCard]
    refine Finset.card_bij (fun S _ => S \ U) ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset_sdiff hS.1.1 (Subset.refl U), ?_⟩
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS.2, hS.1.2]
    · intro S₁ hS₁ S₂ hS₂ hEq
      rw [Finset.mem_filter] at hS₁ hS₂
      have h1 : S₁ \ U ∪ U = S₁ := Finset.sdiff_union_of_subset hS₁.2
      have h2 : S₂ \ U ∪ U = S₂ := Finset.sdiff_union_of_subset hS₂.2
      rw [← h1, ← h2, hEq]
    · intro R hR
      rw [Finset.mem_powersetCard] at hR
      refine ⟨R ∪ U, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powersetCard]
        have hdisj : Disjoint R U :=
          Disjoint.mono_left hR.1 disjoint_sdiff_self_left
        refine ⟨⟨Finset.union_subset (hR.1.trans Finset.sdiff_subset) hUT, ?_⟩,
          Finset.subset_union_right⟩
        rw [Finset.card_union_of_disjoint hdisj, hR.2]
        omega
      · have hdisj : Disjoint R U :=
          Disjoint.mono_left hR.1 disjoint_sdiff_self_left
        exact Finset.union_sdiff_cancel_right hdisj
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS hUS
    rw [Finset.mem_powersetCard] at hS
    have := Finset.card_le_card hUS
    omega

private lemma card_powersetCard_filter_not_subset {α : Type*} [DecidableEq α]
    (T U : Finset α) (hUT : ¬ U ⊆ T) (k : ℕ) :
    ((T.powersetCard k).filter (fun S => U ⊆ S)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S hS hUS
  rw [Finset.mem_powersetCard] at hS
  exact hUT (hUS.trans hS.1)

lemma cube8_deg3_coeff_identity {α : Type*} [DecidableEq α]
    (T U : Finset α) (hT : T.card = 8) (hU : U.card ≤ 3) :
    let N := fun k => (((T.powersetCard k).filter (fun S => U ⊆ S)).card : ℤ)
    24 * N 8 = -40 * N 0 + 10 * N 1 - N 3 + 5 * N 7 := by
  intro N
  by_cases hUT : U ⊆ T
  · dsimp only [N]
    simp only [card_powersetCard_filter_superset T U hUT, hT]
    have hcases : U.card = 0 ∨ U.card = 1 ∨ U.card = 2 ∨ U.card = 3 := by omega
    rcases hcases with h | h | h | h <;> simp [h] <;> decide
  · dsimp only [N]
    simp only [card_powersetCard_filter_not_subset T U hUT]
    norm_num

theorem row_92b0cc039b69 :
  ∀ (n : ℕ) (c : Finset (Fin n) → ℤ),
    let F := fun S : Finset (Fin n) ↦ ∑ t : {U : Finset (Fin n) // U.card ≤ 3}, if t.1 ⊆ S then c t.1 else 0;
    ∀ T : Finset (Fin n), T.card = 8 → (∀ S ⊆ T, F S ∣ (2 : ℤ)^S.card) →
      65 ≤ F ∅ * F T → F ∅ * F T ≠ 256 := by
  intro n c F T hT hdiv _h65
  let G : Finset (Fin n) → ℤ := fun S => F ∅ * F S
  have hF0_dvd : F ∅ ∣ (1 : ℤ) := by
    have h := hdiv ∅ (Finset.empty_subset T)
    simpa using h
  have hF0_pm : F ∅ = 1 ∨ F ∅ = -1 := by
    have h1 : F ∅ ≤ 1 := Int.le_of_dvd (by norm_num) hF0_dvd
    have h2 : -F ∅ ≤ 1 := Int.le_of_dvd (by norm_num) (neg_dvd.mpr hF0_dvd)
    have hne : F ∅ ≠ 0 := by
      intro h0
      rcases hF0_dvd with ⟨k, hk⟩
      rw [h0, zero_mul] at hk
      norm_num at hk
    omega
  have hG0 : G ∅ = 1 := by
    dsimp only [G]
    rcases hF0_pm with h | h <;> simp [h]
  have hG_bound : ∀ S ⊆ T, -(2 : ℤ) ^ S.card ≤ G S ∧ G S ≤ (2 : ℤ) ^ S.card := by
    intro S hS
    have hpos : (0 : ℤ) < (2 : ℤ) ^ S.card := by positivity
    have h1 : F S ≤ (2 : ℤ) ^ S.card := Int.le_of_dvd hpos (hdiv S hS)
    have h2 : -F S ≤ (2 : ℤ) ^ S.card := Int.le_of_dvd hpos (neg_dvd.mpr (hdiv S hS))
    dsimp only [G]
    rcases hF0_pm with h | h <;> rw [h] <;> constructor <;> linarith
  let s : ℕ → ℤ := fun k => ∑ S ∈ T.powersetCard k, G S
  have hs_expand : ∀ k, s k =
      ∑ t : {U : Finset (Fin n) // U.card ≤ 3},
        (F ∅ * c t.1) * (((T.powersetCard k).filter (fun S => t.1 ⊆ S)).card : ℤ) := by
    intro k
    dsimp only [s, G, F]
    simp_rw [Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hident : 24 * s 8 = -40 * s 0 + 10 * s 1 - s 3 + 5 * s 7 := by
    simp only [hs_expand]
    have hmul : ∀ (a : ℤ) (f : {U : Finset (Fin n) // U.card ≤ 3} → ℤ),
        a * ∑ t, f t = ∑ t, a * f t := fun a f => Finset.mul_sum _ _ _
    simp only [hmul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hid := cube8_deg3_coeff_identity T t.1 hT t.2
    dsimp only at hid
    linear_combination (F ∅ * c t.1) * hid
  have hs8 : s 8 = G T := by
    dsimp only [s]
    rw [← hT, Finset.powersetCard_self, Finset.sum_singleton]
  have hs0 : s 0 = 1 := by
    dsimp only [s]
    rw [Finset.powersetCard_zero, Finset.sum_singleton, hG0]
  have hs_upper : ∀ k, s k ≤ (Nat.choose 8 k : ℤ) * (2 : ℤ) ^ k := by
    intro k
    dsimp only [s]
    calc ∑ S ∈ T.powersetCard k, G S
        ≤ ∑ _S ∈ T.powersetCard k, (2 : ℤ) ^ k := by
          refine Finset.sum_le_sum fun S hS => ?_
          rw [Finset.mem_powersetCard] at hS
          rw [← hS.2]
          exact (hG_bound S hS.1).2
      _ = (Nat.choose 8 k : ℤ) * (2 : ℤ) ^ k := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, hT]
  have hs_lower : ∀ k, -((Nat.choose 8 k : ℤ) * (2 : ℤ) ^ k) ≤ s k := by
    intro k
    dsimp only [s]
    calc -((Nat.choose 8 k : ℤ) * (2 : ℤ) ^ k)
        = ∑ _S ∈ T.powersetCard k, -((2 : ℤ) ^ k) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, hT, mul_neg]
      _ ≤ ∑ S ∈ T.powersetCard k, G S := by
          refine Finset.sum_le_sum fun S hS => ?_
          rw [Finset.mem_powersetCard] at hS
          rw [← hS.2]
          exact (hG_bound S hS.1).1
  have h1 : s 1 ≤ 16 := by
    have h := hs_upper 1
    have hc : Nat.choose 8 1 = 8 := by decide
    rw [hc] at h; norm_num at h; exact h
  have h3 : -448 ≤ s 3 := by
    have h := hs_lower 3
    have hc : Nat.choose 8 3 = 56 := by decide
    rw [hc] at h; norm_num at h; exact h
  have h7 : s 7 ≤ 1024 := by
    have h := hs_upper 7
    have hc : Nat.choose 8 7 = 8 := by decide
    rw [hc] at h; norm_num at h; exact h
  change G T ≠ 256
  rw [← hs8]
  linarith

end Cube8Deg3Table
