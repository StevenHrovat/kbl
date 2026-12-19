import Mathlib

/-!
# Balanced multilinear factor bounds (toward row d3cc2a9dd8f7)

Toolkit brick 2ja for the pnp Balanced Exception Lemma certified-cut family
(row `d3cc2a9dd8f7`, piece 4 of 4 of `584ac8c5435e`, L2 t0 30p, defs none).

Given `A : Finset (Fin (2 * a))` of cardinality `a ≥ 3` and integer functions `u, v`
defining
- `F X = 2^(X ∩ A).card + ∑ R ∈ X.powersetCard a, u R`
- `G X = 2^(X ∩ Aᶜ).card + ∑ R ∈ X.powersetCard a, v R`
with `0 < F X`, `0 < G X`, `F X * G X = 2^X.card`, `F X = 1 ↔ X ⊆ Aᶜ`, and
`G X = 1 ↔ X ⊆ A` for every `X`:

- `u_A_eq_zero`, `v_A_eq_zero`, `u_Ac_eq_zero`, `v_Ac_eq_zero`: both corrections vanish
  on `A` and `Aᶜ`.
- `weighted_sum_nonneg`: for every `X`,
  `0 ≤ 2^(X ∩ Aᶜ).card * (∑ R ∈ X.powersetCard a, u R) + 2^(X ∩ A).card * (∑ R ∈ X.powersetCard a, v R)`,
  from `(2^s * F X - 2^r * G X)^2 ≥ 0`.
- `neg_u_bounds`: any `a`-set `T ⊈ A` with `u T < 0` must satisfy
  `2 ≤ (T ∩ A).card ≤ a - 1` and `0 < v T`.
- `u_nonpos_of_inter_Ac_eq_one`: any `a`-set `R` with `(R ∩ Aᶜ).card = 1` satisfies
  `u R ≤ 0` and `0 ≤ v R`.

Break attempt: dropping `F X = 1 ↔ X ⊆ Aᶜ` allows `(T ∩ A).card = 1` with `F T = 1, u T = -1`,
breaking `2 ≤ (T ∩ A).card`. Dropping `0 < F X` breaks `weighted_sum_nonneg` when `F X < 0`.
Created with AI assistance.
-/

namespace BalancedPolyFactor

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

lemma card_inter_add_compl (a : ℕ) (A X : Finset (Fin (2 * a))) :
    (X ∩ A).card + (X ∩ Aᶜ).card = X.card := by
  have h1 : Disjoint (X ∩ A) (X ∩ Aᶜ) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_compl.mp (Finset.mem_inter.mp hx2).2) (Finset.mem_inter.mp hx1).2
  have h2 : (X ∩ A) ∪ (X ∩ Aᶜ) = X := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
    tauto
  rw [← Finset.card_union_of_disjoint h1, h2]

lemma powersetCard_self_eq (a : ℕ) (R : Finset (Fin (2 * a))) (hR : R.card = a) :
    R.powersetCard a = {R} := by
  ext S
  simp only [Finset.mem_powersetCard, Finset.mem_singleton]
  constructor
  · rintro ⟨hSR, hSc⟩
    exact Finset.eq_of_subset_of_card_le hSR (by omega)
  · rintro rfl
    exact ⟨Finset.Subset.rfl, hR⟩

theorem F_eq_of_card_eq (a : ℕ) (A : Finset (Fin (2 * a))) (u : Finset (Fin (2 * a)) → ℤ)
    (R : Finset (Fin (2 * a))) (hR : R.card = a) :
    F a A u R = (2 : ℤ) ^ (R ∩ A).card + u R := by
  simp [F, powersetCard_self_eq a R hR]

theorem G_eq_of_card_eq (a : ℕ) (A : Finset (Fin (2 * a))) (v : Finset (Fin (2 * a)) → ℤ)
    (R : Finset (Fin (2 * a))) (hR : R.card = a) :
    G a A v R = (2 : ℤ) ^ (R ∩ Aᶜ).card + v R := by
  simp [G, powersetCard_self_eq a R hR]

theorem u_A_eq_zero (a : ℕ) (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ)
    (hA : A.card = a) (hV : Valid a A u v) : u A = 0 := by
  obtain ⟨_, _, hmul, _, hG1⟩ := hV A
  have hG : G a A v A = 1 := hG1.mpr Finset.Subset.rfl
  rw [hG, mul_one, hA, F_eq_of_card_eq a A u A hA, Finset.inter_self, hA] at hmul
  linarith

theorem v_A_eq_zero (a : ℕ) (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ)
    (hA : A.card = a) (hV : Valid a A u v) : v A = 0 := by
  obtain ⟨_, _, _, _, hG1⟩ := hV A
  have hG : G a A v A = 1 := hG1.mpr Finset.Subset.rfl
  rw [G_eq_of_card_eq a A v A hA] at hG
  have h0 : A ∩ Aᶜ = ∅ := by ext x; simp
  rw [h0, Finset.card_empty, pow_zero] at hG
  linarith

theorem u_Ac_eq_zero (a : ℕ) (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ)
    (hA : A.card = a) (hV : Valid a A u v) : u Aᶜ = 0 := by
  have hAc : Aᶜ.card = a := by
    have := Finset.card_compl A
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨_, _, _, hF1, _⟩ := hV Aᶜ
  have hF : F a A u Aᶜ = 1 := hF1.mpr Finset.Subset.rfl
  rw [F_eq_of_card_eq a A u Aᶜ hAc] at hF
  have h0 : Aᶜ ∩ A = ∅ := by ext x; simp
  rw [h0, Finset.card_empty, pow_zero] at hF
  linarith

theorem v_Ac_eq_zero (a : ℕ) (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ)
    (hA : A.card = a) (hV : Valid a A u v) : v Aᶜ = 0 := by
  have hAc : Aᶜ.card = a := by
    have := Finset.card_compl A
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨_, _, hmul, hF1, _⟩ := hV Aᶜ
  have hF : F a A u Aᶜ = 1 := hF1.mpr Finset.Subset.rfl
  rw [hF, one_mul, hAc, G_eq_of_card_eq a A v Aᶜ hAc, Finset.inter_self, hAc] at hmul
  linarith

theorem weighted_sum_nonneg (a : ℕ) (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ)
    (hV : Valid a A u v) (X : Finset (Fin (2 * a))) :
    0 ≤ (2 : ℤ) ^ (X ∩ Aᶜ).card * (∑ R ∈ X.powersetCard a, u R) +
        (2 : ℤ) ^ (X ∩ A).card * (∑ R ∈ X.powersetCard a, v R) := by
  obtain ⟨hFpos, hGpos, hmul, _, _⟩ := hV X
  set r := (X ∩ A).card
  set s := (X ∩ Aᶜ).card
  set Su := ∑ R ∈ X.powersetCard a, u R
  set Sv := ∑ R ∈ X.powersetCard a, v R
  have hrs : r + s = X.card := card_inter_add_compl a A X
  have h2 : (2 : ℤ) ^ r * (2 : ℤ) ^ s = (2 : ℤ) ^ X.card := by
    rw [← pow_add, hrs]
  have hFX : F a A u X = (2 : ℤ) ^ r + Su := rfl
  have hGX : G a A v X = (2 : ℤ) ^ s + Sv := rfl
  have hsq : 0 ≤ ((2 : ℤ) ^ s * F a A u X - (2 : ℤ) ^ r * G a A v X) ^ 2 := sq_nonneg _
  have hsum_pos : 0 < (2 : ℤ) ^ s * F a A u X + (2 : ℤ) ^ r * G a A v X := by
    positivity
  have hprod : ((2 : ℤ) ^ s * F a A u X) * ((2 : ℤ) ^ r * G a A v X) = ((2 : ℤ) ^ X.card) ^ 2 := by
    calc ((2 : ℤ) ^ s * F a A u X) * ((2 : ℤ) ^ r * G a A v X)
        = ((2 : ℤ) ^ r * (2 : ℤ) ^ s) * (F a A u X * G a A v X) := by ring
      _ = (2 : ℤ) ^ X.card * (2 : ℤ) ^ X.card := by rw [h2, hmul]
      _ = ((2 : ℤ) ^ X.card) ^ 2 := by ring
  have hineq : (2 : ℤ) * (2 : ℤ) ^ X.card ≤ (2 : ℤ) ^ s * F a A u X + (2 : ℤ) ^ r * G a A v X := by
    nlinarith
  rw [hFX, hGX] at hineq
  nlinarith

theorem neg_u_bounds (a : ℕ) (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ)
    (hV : Valid a A u v) (T : Finset (Fin (2 * a)))
    (hT : T.card = a) (hTA : ¬ T ⊆ A) (hu : u T < 0) :
    2 ≤ (T ∩ A).card ∧ (T ∩ A).card ≤ a - 1 ∧ 0 < v T := by
  obtain ⟨hFpos, _, _, hF1, _⟩ := hV T
  have hFT := F_eq_of_card_eq a A u T hT
  have hk_lt : (T ∩ A).card < a := by
    have hle : (T ∩ A).card ≤ T.card := Finset.card_le_card Finset.inter_subset_left
    have hne : (T ∩ A).card ≠ T.card := by
      intro heq
      have hsub : T ⊆ T ∩ A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega) |>.symm.subset
      exact hTA (hsub.trans Finset.inter_subset_right)
    omega
  have hk_ge2 : 2 ≤ (T ∩ A).card := by
    by_contra hlt
    push Not at hlt
    interval_cases hk : (T ∩ A).card
    · rw [pow_zero] at hFT
      omega
    · rw [pow_one] at hFT
      have hF_eq1 : F a A u T = 1 := by omega
      have hsubAc : T ⊆ Aᶜ := hF1.mp hF_eq1
      have h0 : T ∩ A = ∅ := by
        ext x
        simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
        intro hxT hxA
        exact (Finset.mem_compl.mp (hsubAc hxT)) hxA
      rw [h0, Finset.card_empty] at hk
      omega
  have hv_pos : 0 < v T := by
    have hw := weighted_sum_nonneg a A u v hV T
    rw [powersetCard_self_eq a T hT, Finset.sum_singleton, Finset.sum_singleton] at hw
    have h2r : (0 : ℤ) < (2 : ℤ) ^ (T ∩ A).card := by positivity
    have h2s : (0 : ℤ) < (2 : ℤ) ^ (T ∩ Aᶜ).card := by positivity
    nlinarith
  exact ⟨hk_ge2, by omega, hv_pos⟩

theorem u_nonpos_of_inter_Ac_eq_one (a : ℕ) (A : Finset (Fin (2 * a)))
    (u v : Finset (Fin (2 * a)) → ℤ) (hV : Valid a A u v)
    (R : Finset (Fin (2 * a))) (hR : R.card = a) (hs : (R ∩ Aᶜ).card = 1) :
    u R ≤ 0 ∧ 0 ≤ v R := by
  obtain ⟨_, hGpos, hmul, _, hG1⟩ := hV R
  have hnotA : ¬ R ⊆ A := by
    intro hsub
    have h0 : R ∩ Aᶜ = ∅ := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_compl, Finset.notMem_empty, iff_false, not_and]
      intro hxR hnot
      exact hnot (hsub hxR)
    rw [h0, Finset.card_empty] at hs
    omega
  have hGne1 : G a A v R ≠ 1 := fun h => hnotA (hG1.mp h)
  have hGge2 : 2 ≤ G a A v R := by omega
  have hGR := G_eq_of_card_eq a A v R hR
  rw [hs, pow_one] at hGR
  have hv : 0 ≤ v R := by omega
  have hr : (R ∩ A).card + 1 = a := by
    have := card_inter_add_compl a A R
    omega
  have hFR := F_eq_of_card_eq a A u R hR
  have hRcard : R.card = (R ∩ A).card + 1 := by omega
  have hpow : (2 : ℤ) ^ R.card = (2 : ℤ) ^ (R ∩ A).card * 2 := by
    rw [hRcard, pow_succ]
  rw [hpow] at hmul
  have hFle : F a A u R ≤ (2 : ℤ) ^ (R ∩ A).card := by nlinarith
  exact ⟨by linarith, hv⟩

end BalancedPolyFactor
