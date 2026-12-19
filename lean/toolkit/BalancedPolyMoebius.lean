import Mathlib

/-!
# Balanced multilinear Möbius identity and power-of-2 structure (toward row d3cc2a9dd8f7)

Toolkit brick 2jc for the pnp Balanced Exception Lemma certified-cut family
(row `d3cc2a9dd8f7`, piece 4 of 4 of `584ac8c5435e`, L2 t0 30p, defs none),
extending brick 2ja (`BalancedPolyFactor.lean`).

Given `A : Finset (Fin (2 * a))` of cardinality `a` and integer functions `u, v`
defining
- `F X = 2^(X ∩ A).card + ∑ R ∈ X.powersetCard a, u R`
- `G X = 2^(X ∩ Aᶜ).card + ∑ R ∈ X.powersetCard a, v R`
with `0 < F X`, `0 < G X`, `F X * G X = 2^X.card`, `F X = 1 ↔ X ⊆ Aᶜ`, and
`G X = 1 ↔ X ⊆ A` for every `X`:

- `exists_pow_two_F_G`: for every `X`, `∃ k ≤ X.card, F X = 2^k ∧ G X = 2^(X.card - k)`.
- `F_eq_sum_f`, `G_eq_sum_g`: exact degree-`≤ a` multilinear Möbius expansions
  `F X = ∑ R ∈ X.powerset, f R` and `G X = ∑ S ∈ X.powerset, g S`.
- `sum_u_mul_v_compl_eq_zero`: top Möbius identity at `Finset.univ`,
  `∑ R ∈ Finset.univ.powersetCard a, u R * v Rᶜ = 0`.
- `u_nonneg_of_inter_A_eq_one`: for any `a`-set `R` with `(R ∩ A).card = 1`,
  `0 ≤ u R ∧ v R ≤ 0`.
- `u_mul_v_compl_eq_zero_of_a_eq_three`: when `a = 3`, every 3-set `R` satisfies
  `0 ≤ u R * v Rᶜ` and hence `u R * v Rᶜ = 0`.

Break attempt: dropping `F X * G X = 2^X.card` (e.g. taking `u R = 1, v R = 1` on a
complementary pair `R, Rᶜ` of size `a` with `R ≠ A, Aᶜ`) makes
`∑ R ∈ univ.powersetCard a, u R * v Rᶜ = 2 ≠ 0`, breaking `sum_u_mul_v_compl_eq_zero`.
Dropping `F X = 1 ↔ X ⊆ Aᶜ` allows `(R ∩ A).card = 1` with `F R = 1, u R = -1`,
breaking `u_nonneg_of_inter_A_eq_one`.
Created with AI assistance.
-/

namespace BalancedPolyMoebius

open Finset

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

def f (a : ℕ) (A : Finset (Fin (2 * a))) (u : Finset (Fin (2 * a)) → ℤ)
    (R : Finset (Fin (2 * a))) : ℤ :=
  if R ⊆ A then 1 else if R.card = a then u R else 0

def g (a : ℕ) (A : Finset (Fin (2 * a))) (v : Finset (Fin (2 * a)) → ℤ)
    (S : Finset (Fin (2 * a))) : ℤ :=
  if S ⊆ Aᶜ then 1 else if S.card = a then v S else 0

lemma card_compl_eq (a : ℕ) (A : Finset (Fin (2 * a))) (hA : A.card = a) :
    Aᶜ.card = a := by
  have := Finset.card_compl A
  simp only [Fintype.card_fin] at this
  omega

lemma powersetCard_self_eq (a : ℕ) (R : Finset (Fin (2 * a))) (hR : R.card = a) :
    R.powersetCard a = {R} := by
  ext S
  simp only [Finset.mem_powersetCard, Finset.mem_singleton]
  constructor
  · rintro ⟨hSR, hSc⟩
    exact Finset.eq_of_subset_of_card_le hSR (by omega)
  · rintro rfl
    exact ⟨Finset.Subset.rfl, hR⟩

lemma u_A_eq_zero (a : ℕ) (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ)
    (hA : A.card = a) (hV : Valid a A u v) : u A = 0 := by
  obtain ⟨_, _, hmul, _, hG1⟩ := hV A
  have hG : G a A v A = 1 := hG1.mpr Finset.Subset.rfl
  rw [hG, mul_one, hA] at hmul
  simp only [F, powersetCard_self_eq a A hA, Finset.sum_singleton, Finset.inter_self, hA] at hmul
  linarith

lemma v_A_eq_zero (a : ℕ) (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ)
    (hA : A.card = a) (hV : Valid a A u v) : v A = 0 := by
  obtain ⟨_, _, _, _, hG1⟩ := hV A
  have hG : G a A v A = 1 := hG1.mpr Finset.Subset.rfl
  simp only [G, powersetCard_self_eq a A hA, Finset.sum_singleton] at hG
  have h0 : A ∩ Aᶜ = ∅ := by ext x; simp
  rw [h0, Finset.card_empty, pow_zero] at hG
  linarith

lemma u_Ac_eq_zero (a : ℕ) (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ)
    (hA : A.card = a) (hV : Valid a A u v) : u Aᶜ = 0 := by
  have hAc := card_compl_eq a A hA
  obtain ⟨_, _, _, hF1, _⟩ := hV Aᶜ
  have hF : F a A u Aᶜ = 1 := hF1.mpr Finset.Subset.rfl
  simp only [F, powersetCard_self_eq a Aᶜ hAc, Finset.sum_singleton] at hF
  have h0 : Aᶜ ∩ A = ∅ := by ext x; simp
  rw [h0, Finset.card_empty, pow_zero] at hF
  linarith

lemma v_Ac_eq_zero (a : ℕ) (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ)
    (hA : A.card = a) (hV : Valid a A u v) : v Aᶜ = 0 := by
  have hAc := card_compl_eq a A hA
  obtain ⟨_, _, hmul, hF1, _⟩ := hV Aᶜ
  have hF : F a A u Aᶜ = 1 := hF1.mpr Finset.Subset.rfl
  rw [hF, one_mul, hAc] at hmul
  simp only [G, powersetCard_self_eq a Aᶜ hAc, Finset.sum_singleton, Finset.inter_self, hAc] at hmul
  linarith

/-- Every `F X` and `G X` is a power of 2 with exponents summing to `X.card`. -/
theorem exists_pow_two_F_G (a : ℕ) (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ)
    (hV : Valid a A u v) (X : Finset (Fin (2 * a))) :
    ∃ k : ℕ, k ≤ X.card ∧ F a A u X = (2 : ℤ) ^ k ∧ G a A v X = (2 : ℤ) ^ (X.card - k) := by
  obtain ⟨hFpos, hGpos, hmul, _, _⟩ := hV X
  set fn : ℕ := (F a A u X).toNat
  set gn : ℕ := (G a A v X).toNat
  have hFcast : (fn : ℤ) = F a A u X := Int.toNat_of_nonneg (le_of_lt hFpos)
  have hGcast : (gn : ℤ) = G a A v X := Int.toNat_of_nonneg (le_of_lt hGpos)
  have hmulN : fn * gn = 2 ^ X.card := by
    have : ((fn * gn : ℕ) : ℤ) = ((2 ^ X.card : ℕ) : ℤ) := by
      push_cast
      rw [hFcast, hGcast, hmul]
    exact Int.ofNat.inj this
  have hdvd : fn ∣ 2 ^ X.card := ⟨gn, hmulN.symm⟩
  obtain ⟨k, hk_le, hfn⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  have hgn : gn = 2 ^ (X.card - k) := by
    have hpow : 2 ^ k * gn = 2 ^ k * 2 ^ (X.card - k) := by
      rw [← hfn, hmulN, hfn, ← pow_add, Nat.add_sub_of_le hk_le]
    exact Nat.eq_of_mul_eq_mul_left (by positivity) hpow
  refine ⟨k, hk_le, ?_, ?_⟩
  · rw [← hFcast, hfn]; push_cast; rfl
  · rw [← hGcast, hgn]; push_cast; rfl

/-- Exact multilinear Möbius expansion of `F`. -/
theorem F_eq_sum_f (a : ℕ) (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ)
    (hA : A.card = a) (hV : Valid a A u v) (X : Finset (Fin (2 * a))) :
    F a A u X = ∑ R ∈ X.powerset, f a A u R := by
  have huA := u_A_eq_zero a A u v hA hV
  have h1 : (2 : ℤ) ^ (X ∩ A).card = ∑ R ∈ X.powerset, if R ⊆ A then (1 : ℤ) else 0 := by
    rw [Finset.sum_boole]
    have hfilt : (X.powerset.filter fun R => R ⊆ A) = (X ∩ A).powerset := by
      ext R
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
    rw [hfilt, Finset.card_powerset]
    norm_cast
  have h2 : ∑ R ∈ X.powersetCard a, u R =
      ∑ R ∈ X.powerset, if ¬ R ⊆ A ∧ R.card = a then u R else 0 := by
    rw [← Finset.sum_filter]
    have hsub : (X.powerset.filter fun R => ¬ R ⊆ A ∧ R.card = a) = (X.powersetCard a).erase A := by
      ext R
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_erase, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hRX, hnotA, hRc⟩
        refine ⟨fun h => hnotA (h ▸ Finset.Subset.rfl), hRX, hRc⟩
      · rintro ⟨hne, hRX, hRc⟩
        refine ⟨hRX, fun hRA => hne (Finset.eq_of_subset_of_card_le hRA (by omega)), hRc⟩
    rw [hsub]
    by_cases hAmem : A ∈ X.powersetCard a
    · rw [Finset.sum_erase_eq_sub hAmem, huA, sub_zero]
    · rw [Finset.erase_eq_of_notMem hAmem]
  rw [F, h1, h2, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro R _
  unfold f
  by_cases hRA : R ⊆ A
  · simp [hRA]
  · by_cases hRc : R.card = a <;> simp [hRA, hRc]

/-- Exact multilinear Möbius expansion of `G`. -/
theorem G_eq_sum_g (a : ℕ) (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ)
    (hA : A.card = a) (hV : Valid a A u v) (X : Finset (Fin (2 * a))) :
    G a A v X = ∑ S ∈ X.powerset, g a A v S := by
  have hAc := card_compl_eq a A hA
  have hvAc := v_Ac_eq_zero a A u v hA hV
  have h1 : (2 : ℤ) ^ (X ∩ Aᶜ).card = ∑ S ∈ X.powerset, if S ⊆ Aᶜ then (1 : ℤ) else 0 := by
    rw [Finset.sum_boole]
    have hfilt : (X.powerset.filter fun S => S ⊆ Aᶜ) = (X ∩ Aᶜ).powerset := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
    rw [hfilt, Finset.card_powerset]
    norm_cast
  have h2 : ∑ S ∈ X.powersetCard a, v S =
      ∑ S ∈ X.powerset, if ¬ S ⊆ Aᶜ ∧ S.card = a then v S else 0 := by
    rw [← Finset.sum_filter]
    have hsub : (X.powerset.filter fun S => ¬ S ⊆ Aᶜ ∧ S.card = a) = (X.powersetCard a).erase Aᶜ := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_erase, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hSX, hnotAc, hSc⟩
        refine ⟨fun h => hnotAc (h ▸ Finset.Subset.rfl), hSX, hSc⟩
      · rintro ⟨hne, hSX, hSc⟩
        refine ⟨hSX, fun hSAc => hne (Finset.eq_of_subset_of_card_le hSAc (by omega)), hSc⟩
    rw [hsub]
    by_cases hAcmem : Aᶜ ∈ X.powersetCard a
    · rw [Finset.sum_erase_eq_sub hAcmem, hvAc, sub_zero]
    · rw [Finset.erase_eq_of_notMem hAcmem]
  rw [G, h1, h2, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  unfold g
  by_cases hSAc : S ⊆ Aᶜ
  · simp [hSAc]
  · by_cases hSc : S.card = a <;> simp [hSAc, hSc]

/-- Alternating sum of `(-1)^|X| * 2^|X|` over all subsets of `Fin (2 * a)` is `1`. -/
lemma sum_alt_pow_two (a : ℕ) :
    ∑ X : Finset (Fin (2 * a)), (-1 : ℤ) ^ X.card * (2 : ℤ) ^ X.card = 1 := by
  have h1 : ∀ X : Finset (Fin (2 * a)),
      (-1 : ℤ) ^ X.card * (2 : ℤ) ^ X.card = (-2 : ℤ) ^ X.card := by
    intro X; rw [← mul_pow]; norm_num
  simp_rw [h1]
  have hpow : (∑ X : Finset (Fin (2 * a)), (-2 : ℤ) ^ X.card) =
      ∑ X ∈ (Finset.univ : Finset (Fin (2 * a))).powerset, (-2 : ℤ) ^ X.card := by
    congr 1
  rw [hpow, Finset.sum_powerset_apply_card]
  have hbin := add_pow (-2 : ℤ) 1 (Finset.univ : Finset (Fin (2 * a))).card
  simp only [one_pow, mul_one] at hbin
  have hcard : (Finset.univ : Finset (Fin (2 * a))).card = 2 * a := by simp
  rw [hcard] at hbin ⊢
  have hsum : ∑ k ∈ Finset.range (2 * a + 1), (↑((2 * a).choose k) : ℤ) * (-2 : ℤ) ^ k =
      (-2 + 1 : ℤ) ^ (2 * a) := by
    rw [hbin]
    apply Finset.sum_congr rfl
    intro k _; ring
  have hsmul : ∑ k ∈ Finset.range (2 * a + 1), (2 * a).choose k • (-2 : ℤ) ^ k =
      ∑ k ∈ Finset.range (2 * a + 1), (↑((2 * a).choose k) : ℤ) * (-2 : ℤ) ^ k := by
    apply Finset.sum_congr rfl
    intro k _; simp
  rw [hsmul, hsum, show (-2 + 1 : ℤ) = -1 by norm_num, pow_mul]
  norm_num

/-- Alternating sum of `(-1)^|X|` over all supersets of `U` is `1` iff `U = univ`, else `0`. -/
lemma sum_alt_supsets (a : ℕ) (U : Finset (Fin (2 * a))) :
    ∑ X ∈ Finset.univ.filter (fun X : Finset (Fin (2 * a)) => U ⊆ X), (-1 : ℤ) ^ X.card =
      if U = Finset.univ then 1 else 0 := by
  by_cases hU : U = Finset.univ
  · subst hU
    have hfilt : (Finset.univ.filter fun X : Finset (Fin (2 * a)) => Finset.univ ⊆ X) = {Finset.univ} := by
      ext X
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.univ_subset_iff]
    rw [hfilt, Finset.sum_singleton]
    have hc : (Finset.univ : Finset (Fin (2 * a))).card = 2 * a := by simp
    rw [hc, pow_mul]
    norm_num
  · simp only [hU, ite_false]
    have hne : Uᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply hU
      ext x
      simp only [Finset.mem_univ, iff_true]
      by_contra hx
      have : x ∈ Uᶜ := Finset.mem_compl.mpr hx
      rw [hemp] at this
      exact Finset.notMem_empty x this
    have hbij : ∑ X ∈ Finset.univ.filter (fun X : Finset (Fin (2 * a)) => U ⊆ X), (-1 : ℤ) ^ X.card =
        ∑ Y ∈ Uᶜ.powerset, (-1 : ℤ) ^ U.card * (-1 : ℤ) ^ Y.card := by
      refine Finset.sum_bij (fun X _ => X \ U) ?_ ?_ ?_ ?_
      · intro X hX
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX
        rw [Finset.mem_powerset]
        intro x hx
        rw [Finset.mem_sdiff] at hx
        exact Finset.mem_compl.mpr hx.2
      · intro X1 hX1 X2 hX2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX1 hX2
        rw [← Finset.union_sdiff_of_subset hX1, ← Finset.union_sdiff_of_subset hX2, heq]
      · intro Y hY
        rw [Finset.mem_powerset] at hY
        refine ⟨U ∪ Y, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.subset_union_left]
        · ext x
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨h1 | h2, hnot⟩
            · exact absurd h1 hnot
            · exact h2
          · intro hxY
            exact ⟨Or.inr hxY, Finset.mem_compl.mp (hY hxY)⟩
      · intro X hX
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX
        have hdisj : Disjoint U (X \ U) := Finset.disjoint_sdiff
        have hun : U ∪ (X \ U) = X := Finset.union_sdiff_of_subset hX
        conv_lhs => rw [← hun, Finset.card_union_of_disjoint hdisj, pow_add]
    rw [hbij, ← Finset.mul_sum]
    have hzero : ∑ Y ∈ Uᶜ.powerset, (-1 : ℤ) ^ Y.card = 0 := by
      rw [Finset.sum_powerset_apply_card]
      have hbin := add_pow (-1 : ℤ) 1 Uᶜ.card
      simp only [one_pow, mul_one, neg_add_cancel] at hbin
      have hpos : Uᶜ.card ≠ 0 := Finset.card_ne_zero.mpr hne
      rw [zero_pow hpos] at hbin
      have hsmul : ∑ k ∈ Finset.range (Uᶜ.card + 1), Uᶜ.card.choose k • (-1 : ℤ) ^ k =
          ∑ k ∈ Finset.range (Uᶜ.card + 1), (-1 : ℤ) ^ k * ↑(Uᶜ.card.choose k) := by
        apply Finset.sum_congr rfl
        intro k _; simp [mul_comm]
      rw [hsmul, ← hbin]
    rw [hzero, mul_zero]

/-- Top Möbius identity at `Finset.univ`: `∑_{|R|=a} u(R) * v(Rᶜ) = 0`. -/
theorem sum_u_mul_v_compl_eq_zero (a : ℕ) (A : Finset (Fin (2 * a)))
    (u v : Finset (Fin (2 * a)) → ℤ) (hA : A.card = a) (hV : Valid a A u v) :
    ∑ R ∈ (Finset.univ : Finset (Fin (2 * a))).powersetCard a, u R * v Rᶜ = 0 := by
  have hAc := card_compl_eq a A hA
  have huA := u_A_eq_zero a A u v hA hV
  have hstep1 : (1 : ℤ) =
      ∑ X : Finset (Fin (2 * a)),
        (-1 : ℤ) ^ X.card * ((∑ R ∈ X.powerset, f a A u R) * (∑ S ∈ X.powerset, g a A v S)) := by
    calc (1 : ℤ) = ∑ X : Finset (Fin (2 * a)), (-1 : ℤ) ^ X.card * (2 : ℤ) ^ X.card :=
          (sum_alt_pow_two a).symm
      _ = ∑ X : Finset (Fin (2 * a)),
            (-1 : ℤ) ^ X.card * ((∑ R ∈ X.powerset, f a A u R) * (∑ S ∈ X.powerset, g a A v S)) := by
          apply Finset.sum_congr rfl
          intro X _
          rw [← (hV X).2.2.1, F_eq_sum_f a A u v hA hV X, G_eq_sum_g a A u v hA hV X]
  have hstep2 : (1 : ℤ) =
      ∑ R : Finset (Fin (2 * a)), ∑ S : Finset (Fin (2 * a)),
        if R ∪ S = Finset.univ then f a A u R * g a A v S else 0 := by
    rw [hstep1]
    have hdirect :
        ∑ X : Finset (Fin (2 * a)),
          (-1 : ℤ) ^ X.card * ((∑ R ∈ X.powerset, f a A u R) * (∑ S ∈ X.powerset, g a A v S)) =
        ∑ R : Finset (Fin (2 * a)), ∑ S : Finset (Fin (2 * a)),
          (f a A u R * g a A v S) *
            (∑ X ∈ Finset.univ.filter (fun X => R ∪ S ⊆ X), (-1 : ℤ) ^ X.card) := by
      have hinner : ∀ X : Finset (Fin (2 * a)),
          (-1 : ℤ) ^ X.card * ((∑ R ∈ X.powerset, f a A u R) * (∑ S ∈ X.powerset, g a A v S)) =
          ∑ R : Finset (Fin (2 * a)), ∑ S : Finset (Fin (2 * a)),
            if R ∪ S ⊆ X then (f a A u R * g a A v S) * (-1 : ℤ) ^ X.card else 0 := by
        intro X
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        have h1 : ∑ R ∈ X.powerset, (-1 : ℤ) ^ X.card * ∑ S ∈ X.powerset, f a A u R * g a A v S =
            ∑ R : Finset (Fin (2 * a)), if R ⊆ X then
              ∑ S : Finset (Fin (2 * a)), if S ⊆ X then (f a A u R * g a A v S) * (-1 : ℤ) ^ X.card else 0
            else 0 := by
          rw [← Finset.sum_filter]
          have hfilt : (Finset.univ.filter fun R : Finset (Fin (2 * a)) => R ⊆ X) = X.powerset := by
            ext R; simp
          rw [hfilt]
          apply Finset.sum_congr rfl
          intro R _
          rw [Finset.mul_sum, ← Finset.sum_filter, hfilt]
          apply Finset.sum_congr rfl
          intro S _; ring
        rw [h1]
        apply Finset.sum_congr rfl
        intro R _
        by_cases hRX : R ⊆ X
        · simp only [hRX, ite_true]
          apply Finset.sum_congr rfl
          intro S _
          simp [Finset.union_subset_iff, hRX]
        · simp only [hRX, ite_false]
          symm
          apply Finset.sum_eq_zero
          intro S _
          simp [Finset.union_subset_iff, hRX]
      simp_rw [hinner]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro R _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro S _
      rw [Finset.mul_sum, ← Finset.sum_filter]
    rw [hdirect]
    apply Finset.sum_congr rfl
    intro R _
    apply Finset.sum_congr rfl
    intro S _
    rw [sum_alt_supsets a (R ∪ S)]
    split_ifs <;> ring
  have hstep3 :
      (∑ R : Finset (Fin (2 * a)), ∑ S : Finset (Fin (2 * a)),
        if R ∪ S = Finset.univ then f a A u R * g a A v S else 0) =
      ∑ R ∈ (Finset.univ : Finset (Fin (2 * a))).powersetCard a, f a A u R * g a A v Rᶜ := by
    have hcard_f : ∀ R : Finset (Fin (2 * a)), f a A u R ≠ 0 → R.card ≤ a := by
      intro R hne
      unfold f at hne
      by_cases hRA : R ⊆ A
      · exact (Finset.card_le_card hRA).trans (le_of_eq hA)
      · by_cases hRc : R.card = a
        · omega
        · simp [hRA, hRc] at hne
    have hcard_g : ∀ S : Finset (Fin (2 * a)), g a A v S ≠ 0 → S.card ≤ a := by
      intro S hne
      unfold g at hne
      by_cases hSAc : S ⊆ Aᶜ
      · exact (Finset.card_le_card hSAc).trans (le_of_eq hAc)
      · by_cases hSc : S.card = a
        · omega
        · simp [hSAc, hSc] at hne
    have houter : ∀ R : Finset (Fin (2 * a)),
        (∑ S : Finset (Fin (2 * a)), if R ∪ S = Finset.univ then f a A u R * g a A v S else 0) =
        if R.card = a then f a A u R * g a A v Rᶜ else 0 := by
      intro R
      by_cases hRc : R.card = a
      · simp only [hRc, ite_true]
        rw [Finset.sum_eq_single Rᶜ]
        · have hun : R ∪ Rᶜ = Finset.univ := Finset.union_compl R
          simp [hun]
        · intro S _ hSne
          by_cases hun : R ∪ S = Finset.univ
          · simp only [hun, ite_true]
            by_cases hg : g a A v S = 0
            · rw [hg, mul_zero]
            · exfalso
              have hSc := hcard_g S hg
              have hun_card : (R ∪ S).card = 2 * a := by rw [hun]; simp
              have hle := Finset.card_union_add_card_inter R S
              have hinter0 : (R ∩ S).card = 0 := by omega
              have hdisj : Disjoint R S := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter0)
              have hSeq : S = Rᶜ := by
                ext x
                simp only [Finset.mem_compl]
                constructor
                · intro hxS hxR
                  exact Finset.disjoint_left.mp hdisj hxR hxS
                · intro hnotR
                  have hx : x ∈ R ∪ S := by rw [hun]; exact Finset.mem_univ x
                  exact (Finset.mem_union.mp hx).resolve_left hnotR
              exact hSne hSeq
          · simp [hun]
        · intro hmem; exact absurd (Finset.mem_univ Rᶜ) hmem
      · simp only [hRc, ite_false]
        apply Finset.sum_eq_zero
        intro S _
        by_cases hun : R ∪ S = Finset.univ
        · simp only [hun, ite_true]
          by_cases hf : f a A u R = 0
          · rw [hf, zero_mul]
          · by_cases hg : g a A v S = 0
            · rw [hg, mul_zero]
            · exfalso
              have hRle := hcard_f R hf
              have hSle := hcard_g S hg
              have hun_card : (R ∪ S).card = 2 * a := by rw [hun]; simp
              have hle := Finset.card_union_le R S
              omega
        · simp [hun]
    simp_rw [houter]
    rw [← Finset.sum_filter]
    congr 1
    ext R
    simp [Finset.mem_powersetCard]
  rw [hstep3] at hstep2
  have hAmem : A ∈ (Finset.univ : Finset (Fin (2 * a))).powersetCard a := by
    simp [Finset.mem_powersetCard, hA]
  have hsplit1 :
      ∑ R ∈ (Finset.univ : Finset (Fin (2 * a))).powersetCard a, f a A u R * g a A v Rᶜ =
      f a A u A * g a A v Aᶜ +
        ∑ R ∈ ((Finset.univ : Finset (Fin (2 * a))).powersetCard a).erase A, f a A u R * g a A v Rᶜ := by
    rw [← Finset.add_sum_erase _ _ hAmem]
  have hsplit2 :
      ∑ R ∈ (Finset.univ : Finset (Fin (2 * a))).powersetCard a, u R * v Rᶜ =
      u A * v Aᶜ +
        ∑ R ∈ ((Finset.univ : Finset (Fin (2 * a))).powersetCard a).erase A, u R * v Rᶜ := by
    rw [← Finset.add_sum_erase _ _ hAmem]
  have hfA : f a A u A = 1 := by unfold f; simp
  have hgAc : g a A v Aᶜ = 1 := by unfold g; simp
  have hrest :
      ∑ R ∈ ((Finset.univ : Finset (Fin (2 * a))).powersetCard a).erase A, f a A u R * g a A v Rᶜ =
      ∑ R ∈ ((Finset.univ : Finset (Fin (2 * a))).powersetCard a).erase A, u R * v Rᶜ := by
    apply Finset.sum_congr rfl
    intro R hR
    simp only [Finset.mem_erase, Finset.mem_powersetCard] at hR
    obtain ⟨hne, _, hRc⟩ := hR
    have hnotA : ¬ R ⊆ A := fun hsub => hne (Finset.eq_of_subset_of_card_le hsub (by omega))
    have hnotAc : ¬ Rᶜ ⊆ Aᶜ := by
      intro hsub
      apply hne
      have hAR : A ⊆ R := Finset.compl_subset_compl.mp hsub
      exact (Finset.eq_of_subset_of_card_le hAR (by omega)).symm
    have hRcc : Rᶜ.card = a := by
      have := Finset.card_compl R
      simp only [Fintype.card_fin] at this
      omega
    unfold f g
    simp [hnotA, hRc, hnotAc, hRcc]
  rw [hsplit1, hfA, hgAc, mul_one, hrest] at hstep2
  rw [hsplit2, huA, zero_mul, zero_add]
  linarith

/-- Symmetric to `u_nonpos_of_inter_Ac_eq_one`: if `R.card = a` and `(R ∩ A).card = 1`,
then `0 ≤ u R` and `v R ≤ 0`. -/
theorem u_nonneg_of_inter_A_eq_one (a : ℕ) (A : Finset (Fin (2 * a)))
    (u v : Finset (Fin (2 * a)) → ℤ) (hV : Valid a A u v)
    (R : Finset (Fin (2 * a))) (hR : R.card = a) (hr : (R ∩ A).card = 1) :
    0 ≤ u R ∧ v R ≤ 0 := by
  obtain ⟨hFpos, _, hmul, hF1, _⟩ := hV R
  have hnotAc : ¬ R ⊆ Aᶜ := by
    intro hsub
    have h0 : R ∩ A = ∅ := by
      ext x
      simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro hxR hxA
      exact (Finset.mem_compl.mp (hsub hxR)) hxA
    rw [h0, Finset.card_empty] at hr
    omega
  have hFne1 : F a A u R ≠ 1 := fun h => hnotAc (hF1.mp h)
  have hFge2 : 2 ≤ F a A u R := by omega
  have hFR : F a A u R = (2 : ℤ) ^ 1 + u R := by
    simp [F, powersetCard_self_eq a R hR, hr]
  have hu : 0 ≤ u R := by omega
  have hdisj : Disjoint (R ∩ A) (R ∩ Aᶜ) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_compl.mp (Finset.mem_inter.mp hx2).2) (Finset.mem_inter.mp hx1).2
  have hun : (R ∩ A) ∪ (R ∩ Aᶜ) = R := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
  have hle_a : (R ∩ A).card ≤ R.card := Finset.card_le_card Finset.inter_subset_left
  have hs : (R ∩ Aᶜ).card = a - 1 := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hun, hR, hr] at this
    omega
  have hGR : G a A v R = (2 : ℤ) ^ (a - 1) + v R := by
    simp [G, powersetCard_self_eq a R hR, hs]
  have ha1 : 1 ≤ a := by omega
  have hpow : (2 : ℤ) ^ a = 2 * (2 : ℤ) ^ (a - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel ha1, pow_succ']
  rw [hR, hpow] at hmul
  have hv : v R ≤ 0 := by
    have hGpos := (hV R).2.1
    nlinarith
  exact ⟨hu, hv⟩

/-- For `a = 3`, every 3-set `R` satisfies `u R * v Rᶜ = 0`. -/
theorem u_mul_v_compl_eq_zero_of_a_eq_three (A : Finset (Fin (2 * 3)))
    (u v : Finset (Fin (2 * 3)) → ℤ) (hA : A.card = 3) (hV : Valid 3 A u v)
    (R : Finset (Fin (2 * 3))) (hR : R.card = 3) :
    u R * v Rᶜ = 0 := by
  have hsum := sum_u_mul_v_compl_eq_zero 3 A u v hA hV
  have hnonneg : ∀ S ∈ (Finset.univ : Finset (Fin (2 * 3))).powersetCard 3, 0 ≤ u S * v Sᶜ := by
    intro S hS
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
    have hle : (S ∩ A).card ≤ 3 := (Finset.card_le_card Finset.inter_subset_left).trans (le_of_eq hS)
    have hSc : Sᶜ.card = 3 := by
      have := Finset.card_compl S; simp only [Fintype.card_fin] at this; omega
    have hcompl_inter : (Sᶜ ∩ A).card + (S ∩ A).card = 3 := by
      have hdisj : Disjoint (Sᶜ ∩ A) (S ∩ A) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        exact (Finset.mem_compl.mp (Finset.mem_inter.mp h1).1) (Finset.mem_inter.mp h2).1
      have hun : (Sᶜ ∩ A) ∪ (S ∩ A) = A := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
      rw [← Finset.card_union_of_disjoint hdisj, hun, hA]
    interval_cases hk : (S ∩ A).card
    · have hSAc : S = Aᶜ := by
        have hsub : S ⊆ Aᶜ := by
          intro x hxS
          rw [Finset.mem_compl]
          intro hxA
          have : x ∈ S ∩ A := Finset.mem_inter.mpr ⟨hxS, hxA⟩
          have hne : (S ∩ A).Nonempty := ⟨x, this⟩
          have := Finset.card_pos.mpr hne
          omega
        exact Finset.eq_of_subset_of_card_le hsub (by have := card_compl_eq 3 A hA; omega)
      rw [hSAc, u_Ac_eq_zero 3 A u v hA hV, zero_mul]
    · have hu := (u_nonneg_of_inter_A_eq_one 3 A u v hV S hS hk).1
      have hSc_Ac : (Sᶜ ∩ Aᶜ).card = 1 := by
        have hdisj : Disjoint (Sᶜ ∩ A) (Sᶜ ∩ Aᶜ) := by
          rw [Finset.disjoint_left]; intro x h1 h2
          exact (Finset.mem_compl.mp (Finset.mem_inter.mp h2).2) (Finset.mem_inter.mp h1).2
        have hun : (Sᶜ ∩ A) ∪ (Sᶜ ∩ Aᶜ) = Sᶜ := by
          ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
        have := Finset.card_union_of_disjoint hdisj
        rw [hun, hSc] at this; omega
      have hnotA : ¬ Sᶜ ⊆ A := by
        intro hsub
        have h0 : Sᶜ ∩ Aᶜ = ∅ := by
          ext x; simp only [Finset.mem_inter, Finset.mem_compl, Finset.notMem_empty, iff_false, not_and]
          intro hx hnot; exact hnot (hsub (Finset.mem_compl.mpr hx))
        rw [h0, Finset.card_empty] at hSc_Ac; omega
      have hGge2 : 2 ≤ G 3 A v Sᶜ := by
        have hpos := (hV Sᶜ).2.1
        have hne1 : G 3 A v Sᶜ ≠ 1 := fun h => hnotA ((hV Sᶜ).2.2.2.2.mp h)
        omega
      have hGeq : G 3 A v Sᶜ = 2 + v Sᶜ := by
        simp [G, powersetCard_self_eq 3 Sᶜ hSc, hSc_Ac]
      have hv : 0 ≤ v Sᶜ := by omega
      exact mul_nonneg hu hv
    · have hS_Ac : (S ∩ Aᶜ).card = 1 := by
        have hdisj : Disjoint (S ∩ A) (S ∩ Aᶜ) := by
          rw [Finset.disjoint_left]; intro x h1 h2
          exact (Finset.mem_compl.mp (Finset.mem_inter.mp h2).2) (Finset.mem_inter.mp h1).2
        have hun : (S ∩ A) ∪ (S ∩ Aᶜ) = S := by
          ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
        have := Finset.card_union_of_disjoint hdisj
        rw [hun, hS, hk] at this; omega
      have hnotA : ¬ S ⊆ A := by
        intro hsub
        have h0 : S ∩ Aᶜ = ∅ := by
          ext x; simp only [Finset.mem_inter, Finset.mem_compl, Finset.notMem_empty, iff_false, not_and]
          intro hx hnot; exact hnot (hsub hx)
        rw [h0, Finset.card_empty] at hS_Ac; omega
      have hGge2 : 2 ≤ G 3 A v S := by
        have hpos := (hV S).2.1
        have hne1 : G 3 A v S ≠ 1 := fun h => hnotA ((hV S).2.2.2.2.mp h)
        omega
      have hFpos := (hV S).1
      have hmul := (hV S).2.2.1
      rw [hS] at hmul
      have hFeq : F 3 A u S = 4 + u S := by
        simp [F, powersetCard_self_eq 3 S hS, hk]
      have hu : u S ≤ 0 := by nlinarith
      have hScA : (Sᶜ ∩ A).card = 1 := by omega
      have hv : v Sᶜ ≤ 0 := (u_nonneg_of_inter_A_eq_one 3 A u v hV Sᶜ hSc hScA).2
      exact mul_nonneg_of_nonpos_of_nonpos hu hv
    · have hSA : S = A := by
        have hsub : S ⊆ A := by
          have : S ∩ A = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
          rw [← this]; exact Finset.inter_subset_right
        exact Finset.eq_of_subset_of_card_le hsub (by omega)
      rw [hSA, u_A_eq_zero 3 A u v hA hV, zero_mul]
  have hRmem : R ∈ (Finset.univ : Finset (Fin (2 * 3))).powersetCard 3 := by
    simp [Finset.mem_powersetCard, hR]
  exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum R hRmem

end BalancedPolyMoebius
