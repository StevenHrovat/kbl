import Mathlib

/-!
# Balanced multilinear factor rigidity at a = 6 (toward d3cc2a9dd8f7)

Toolkit brick extending bricks 2jd (a = 3), 2je (a = 4), and 2jg (a = 5) for pnp row
d3cc2a9dd8f7 (piece 4 of 4 of certified cut 584ac8c5435e, L2 t0 30p, defs none).

Given A : Finset (Fin 12) with A.card = 6 and u v : Finset (Fin 12) → ℤ
satisfying Valid 6 A u v:
- dichotomy_51_a6: for every y ∈ Aᶜ, the six (5, 1)-sets insert y (A.erase x)
  either all have (u, v) = (0, 0) or exactly three have (-16, 2) and three have (0, 0),
  proved via the linear invariant F + 8 * G on the 7-set insert y A.
- dichotomy_42_a6: for every x₀ ∈ A and distinct y₁, y₂ ∈ Aᶜ, the linear invariant
  F + 8 * G on the 7-set (A.erase x₀) ∪ {y₁, y₂} rules out (-14, 28) and (-12, 12),
  forces p = c (count of (+16, -2) equals indicator sum c), and forces n₃ ∈ {0, 3}
  (count of (-8, 4)).
- uv_51_eq_zero_a6: double-counting p = c over A gives 2 * |P₊| = |S_{y₁}| + |S_{y₂}|,
  forcing all |S_y| to have the same parity; if all |S_y| = 3 then |P₊| = 3 and the
  8-set X₈ = A ∪ {y₁, y₂} has F = 16 - 8 * M and G = 10 + 4 * M, contradicting F * G = 256.
- uv_42_eq_zero_a6: with all (5, 1)-sets zero, |P₊| = 0, so X₈ has F = 64 - 8 * M and
  G = 4 + 4 * M, forcing M ∈ {0, 7}; double-counting n₃ ∈ {0, 3} over A forces 3 ∣ 2 * M,
  ruling out M = 7 and forcing all (4, 2)-sets to be zero.
- uv_33_eq_zero_a6: on any 7-set X₇ = insert x T with T a (3, 3)-set and x ∈ A \ T,
  all three (4, 2)-subsets are zero and the four (3, 3)-subsets satisfy F * G = 128,
  which forces n₄ = n₅ = 0 (no (3, 3)-set has u > 0); applying valid_symm forces v ≤ 0
  as well, hence u T = 0 ∧ v T = 0.
- all_zero_of_a_eq_six & no_neg_u_of_a_eq_six: by valid_symm (swapping A and Aᶜ),
  all 6-sets T ⊆ Fin 12 have u T = 0 ∧ v T = 0, settling d3cc2a9dd8f7 at a = 6.

Break attempt: the same F + 2^(a-3) * G cancellation works for all 4 ≤ a ≤ 8, and
breaks locally at a = 9 (2je). Extending to a = 7, 8 and past a = 8 stays open.
Created with AI assistance.
-/

namespace BalancedPolySix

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

lemma valid_symm {a : ℕ} {A : Finset (Fin (2 * a))} {u v : Finset (Fin (2 * a)) → ℤ}
    (hV : Valid a A u v) : Valid a Aᶜ v u := by
  intro X
  obtain ⟨hF, hG, hmul, hF1, hG1⟩ := hV X
  have hF' : F a Aᶜ v X = G a A v X := rfl
  have hG' : G a Aᶜ u X = F a A u X := by simp [G, F, compl_compl]
  rw [hF', hG', mul_comm, compl_compl]
  exact ⟨hG, hF, hmul, hG1, hF1⟩

lemma card_Ac {a : ℕ} {A : Finset (Fin (2 * a))} (hA : A.card = a) : Aᶜ.card = a := by
  have := Finset.card_compl A
  simp only [Fintype.card_fin] at this
  omega

lemma card_Ac6 {A : Finset (Fin 12)} (hA : A.card = 6) : Aᶜ.card = 6 :=
  card_Ac (a := 6) hA

lemma powersetCard_self_eq {a : ℕ} (R : Finset (Fin (2 * a))) (hR : R.card = a) :
    R.powersetCard a = {R} := by
  ext S
  simp only [mem_powersetCard, mem_singleton]
  constructor
  · rintro ⟨hSR, hSc⟩; exact eq_of_subset_of_card_le hSR (by omega)
  · rintro rfl; exact ⟨Subset.rfl, hR⟩

lemma F_of_card_eq {a : ℕ} (A : Finset (Fin (2 * a))) (u : Finset (Fin (2 * a)) → ℤ)
    (R : Finset (Fin (2 * a))) (hR : R.card = a) :
    F a A u R = (2 : ℤ) ^ (R ∩ A).card + u R := by
  simp [F, powersetCard_self_eq R hR]

lemma G_of_card_eq {a : ℕ} (A : Finset (Fin (2 * a))) (v : Finset (Fin (2 * a)) → ℤ)
    (R : Finset (Fin (2 * a))) (hR : R.card = a) :
    G a A v R = (2 : ℤ) ^ (R ∩ Aᶜ).card + v R := by
  simp [G, powersetCard_self_eq R hR]

lemma u_v_A_eq_zero {a : ℕ} {A : Finset (Fin (2 * a))} {u v : Finset (Fin (2 * a)) → ℤ}
    (hA : A.card = a) (hV : Valid a A u v) : u A = 0 ∧ v A = 0 := by
  obtain ⟨_, _, hmul, _, hG1⟩ := hV A
  have hG : G a A v A = 1 := hG1.mpr Subset.rfl
  have hF : F a A u A = (2 : ℤ) ^ a := by rw [hG, mul_one, hA] at hmul; exact hmul
  rw [F_of_card_eq A u A hA, inter_self, hA] at hF
  have hAc0 : A ∩ Aᶜ = ∅ := by ext x; simp
  rw [G_of_card_eq A v A hA, hAc0, card_empty] at hG
  exact ⟨by linarith, by norm_num at hG; linarith⟩

lemma u_v_Ac_eq_zero {a : ℕ} {A : Finset (Fin (2 * a))} {u v : Finset (Fin (2 * a)) → ℤ}
    (hA : A.card = a) (hV : Valid a A u v) : u Aᶜ = 0 ∧ v Aᶜ = 0 := by
  have h := u_v_A_eq_zero (card_Ac hA) (valid_symm hV)
  exact ⟨h.2, h.1⟩

lemma card_inter_compl {α : Type*} [Fintype α] [DecidableEq α] (A R : Finset α) :
    (R ∩ A).card + (R ∩ Aᶜ).card = R.card := by
  have hd : Disjoint (R ∩ A) (R ∩ Aᶜ) := by
    rw [disjoint_left]
    intro x hx1 hx2
    exact (mem_compl.mp (mem_inter.mp hx2).2) (mem_inter.mp hx1).2
  have hu : (R ∩ A) ∪ (R ∩ Aᶜ) = R := by
    ext x; simp only [mem_union, mem_inter, mem_compl]; tauto
  rw [← card_union_of_disjoint hd, hu]

private lemma mul_eq_64_gt_one {f g : ℤ} (hf : 1 < f) (hg : 1 < g) (hfg : f * g = 64) :
    (f = 2 ∧ g = 32) ∨ (f = 4 ∧ g = 16) ∨ (f = 8 ∧ g = 8) ∨
      (f = 16 ∧ g = 4) ∨ (f = 32 ∧ g = 2) := by
  have hf_le : f ≤ 32 := by nlinarith
  interval_cases f <;> omega

private lemma mul_eq_128_gt_one {f g : ℤ} (hf : 1 < f) (hg : 1 < g) (hfg : f * g = 128) :
    (f = 2 ∧ g = 64) ∨ (f = 4 ∧ g = 32) ∨ (f = 8 ∧ g = 16) ∨
      (f = 16 ∧ g = 8) ∨ (f = 32 ∧ g = 4) ∨ (f = 64 ∧ g = 2) := by
  have hf_le : f ≤ 64 := by nlinarith
  interval_cases f <;> omega

private lemma FG_ne_one_of_pos_inter {A : Finset (Fin 12)} {u v : Finset (Fin 12) → ℤ}
    (hV : Valid 6 A u v) {X : Finset (Fin 12)} (hXA : 0 < (X ∩ A).card)
    (hXAc : 0 < (X ∩ Aᶜ).card) : 1 < F 6 A u X ∧ 1 < G 6 A v X := by
  obtain ⟨hFpos, hGpos, _, hF1, hG1⟩ := hV X
  have hFne1 : F 6 A u X ≠ 1 := by
    intro h
    have hsub : X ⊆ Aᶜ := hF1.mp h
    have : X ∩ A = ∅ := by
      ext x; simp only [mem_inter, notMem_empty, iff_false, not_and]
      intro hxX hxA; exact (mem_compl.mp (hsub hxX)) hxA
    rw [this, card_empty] at hXA; omega
  have hGne1 : G 6 A v X ≠ 1 := by
    intro h
    have hsub : X ⊆ A := hG1.mp h
    have : X ∩ Aᶜ = ∅ := by
      ext x; simp only [mem_inter, notMem_empty, iff_false, not_and]
      intro hxX hxAc; exact (mem_compl.mp hxAc) (hsub hxX)
    rw [this, card_empty] at hXAc; omega
  exact ⟨by omega, by omega⟩

lemma uv_51_values {A : Finset (Fin 12)} {u v : Finset (Fin 12) → ℤ}
    (hV : Valid 6 A u v) {R : Finset (Fin 12)} (hR : R.card = 6) (hRA : (R ∩ A).card = 5) :
    (u R = -30 ∧ v R = 30) ∨ (u R = -28 ∧ v R = 14) ∨ (u R = -24 ∧ v R = 6) ∨
      (u R = -16 ∧ v R = 2) ∨ (u R = 0 ∧ v R = 0) := by
  have hRAc : (R ∩ Aᶜ).card = 1 := by have := card_inter_compl A R; omega
  obtain ⟨hFgt1, hGgt1⟩ := FG_ne_one_of_pos_inter hV (X := R) (by omega) (by omega)
  have hmul := (hV R).2.2.1
  rw [hR] at hmul
  have hfg := mul_eq_64_gt_one hFgt1 hGgt1 (by norm_num at hmul; exact hmul)
  rw [F_of_card_eq (a := 6) A u R hR, hRA] at hfg
  rw [G_of_card_eq (a := 6) A v R hR, hRAc] at hfg
  norm_num at hfg
  rcases hfg with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; exact ⟨by linarith, by linarith⟩
  · right; left; exact ⟨by linarith, by linarith⟩
  · right; right; left; exact ⟨by linarith, by linarith⟩
  · right; right; right; left; exact ⟨by linarith, by linarith⟩
  · right; right; right; right; exact ⟨by linarith, by linarith⟩

lemma uv_42_values {A : Finset (Fin 12)} {u v : Finset (Fin 12) → ℤ}
    (hV : Valid 6 A u v) {R : Finset (Fin 12)} (hR : R.card = 6) (hRA : (R ∩ A).card = 4) :
    (u R = -14 ∧ v R = 28) ∨ (u R = -12 ∧ v R = 12) ∨ (u R = -8 ∧ v R = 4) ∨
      (u R = 0 ∧ v R = 0) ∨ (u R = 16 ∧ v R = -2) := by
  have hRAc : (R ∩ Aᶜ).card = 2 := by have := card_inter_compl A R; omega
  obtain ⟨hFgt1, hGgt1⟩ := FG_ne_one_of_pos_inter hV (X := R) (by omega) (by omega)
  have hmul := (hV R).2.2.1
  rw [hR] at hmul
  have hfg := mul_eq_64_gt_one hFgt1 hGgt1 (by norm_num at hmul; exact hmul)
  rw [F_of_card_eq (a := 6) A u R hR, hRA] at hfg
  rw [G_of_card_eq (a := 6) A v R hR, hRAc] at hfg
  norm_num at hfg
  rcases hfg with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; exact ⟨by linarith, by linarith⟩
  · right; left; exact ⟨by linarith, by linarith⟩
  · right; right; left; exact ⟨by linarith, by linarith⟩
  · right; right; right; left; exact ⟨by linarith, by linarith⟩
  · right; right; right; right; exact ⟨by linarith, by linarith⟩

lemma uv_33_values {A : Finset (Fin 12)} {u v : Finset (Fin 12) → ℤ}
    (hV : Valid 6 A u v) {R : Finset (Fin 12)} (hR : R.card = 6) (hRA : (R ∩ A).card = 3) :
    (u R = -6 ∧ v R = 24) ∨ (u R = -4 ∧ v R = 8) ∨ (u R = 0 ∧ v R = 0) ∨
      (u R = 8 ∧ v R = -4) ∨ (u R = 24 ∧ v R = -6) := by
  have hRAc : (R ∩ Aᶜ).card = 3 := by have := card_inter_compl A R; omega
  obtain ⟨hFgt1, hGgt1⟩ := FG_ne_one_of_pos_inter hV (X := R) (by omega) (by omega)
  have hmul := (hV R).2.2.1
  rw [hR] at hmul
  have hfg := mul_eq_64_gt_one hFgt1 hGgt1 (by norm_num at hmul; exact hmul)
  rw [F_of_card_eq (a := 6) A u R hR, hRA] at hfg
  rw [G_of_card_eq (a := 6) A v R hR, hRAc] at hfg
  norm_num at hfg
  rcases hfg with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; exact ⟨by linarith, by linarith⟩
  · right; left; exact ⟨by linarith, by linarith⟩
  · right; right; left; exact ⟨by linarith, by linarith⟩
  · right; right; right; left; exact ⟨by linarith, by linarith⟩
  · right; right; right; right; exact ⟨by linarith, by linarith⟩

lemma powersetCard_six_of_card_seven {α : Type*} [DecidableEq α] (X : Finset α) (hX : X.card = 7) :
    X.powersetCard 6 = X.image (fun z => X.erase z) := by
  ext R
  simp only [mem_powersetCard, mem_image]
  constructor
  · rintro ⟨hRX, hRc⟩
    have hdiff : (X \ R).card = 1 := by rw [card_sdiff_of_subset hRX, hX, hRc]
    obtain ⟨z, hz⟩ := card_eq_one.mp hdiff
    have hzX : z ∈ X := (mem_sdiff.mp (hz ▸ mem_singleton_self z)).1
    have hzR : z ∉ R := (mem_sdiff.mp (hz ▸ mem_singleton_self z)).2
    refine ⟨z, hzX, ?_⟩
    ext w
    simp only [mem_erase]
    constructor
    · rintro ⟨hwz, hwX⟩
      by_contra hwR
      have : w ∈ X \ R := mem_sdiff.mpr ⟨hwX, hwR⟩
      rw [hz, mem_singleton] at this
      exact hwz this
    · intro hwR
      exact ⟨fun h => hzR (h ▸ hwR), hRX hwR⟩
  · rintro ⟨z, hzX, rfl⟩
    exact ⟨erase_subset z X, by rw [card_erase_of_mem hzX, hX]⟩

lemma sum_powersetCard_six_of_card_seven {α : Type*} [DecidableEq α] (X : Finset α)
    (hX : X.card = 7) (f : Finset α → ℤ) :
    ∑ R ∈ X.powersetCard 6, f R = ∑ z ∈ X, f (X.erase z) := by
  rw [powersetCard_six_of_card_seven X hX, sum_image]
  intro a ha b hb hab
  dsimp only at hab
  by_contra hne
  have ha' : a ∈ X.erase b := mem_erase.mpr ⟨hne, ha⟩
  rw [← hab] at ha'
  exact (mem_erase.mp ha').1 rfl

lemma card_swap_a6 {A : Finset (Fin 12)} (hA : A.card = 6) {y : Fin 12} (hy : y ∉ A)
    {x : Fin 12} (hx : x ∈ A) :
    (insert y (A.erase x)).card = 6 ∧ ((insert y (A.erase x)) ∩ A).card = 5 := by
  have hy' : y ∉ A.erase x := fun h => hy (mem_of_mem_erase h)
  have hc : (insert y (A.erase x)).card = 6 := by
    rw [card_insert_of_notMem hy', card_erase_of_mem hx, hA]
  have hinter : (insert y (A.erase x)) ∩ A = A.erase x := by
    ext w; simp only [mem_inter, mem_insert, mem_erase]
    constructor
    · rintro ⟨rfl | ⟨hne, hw⟩, hwA⟩
      · exact (hy hwA).elim
      · exact ⟨hne, hw⟩
    · rintro ⟨hne, hw⟩
      exact ⟨Or.inr ⟨hne, hw⟩, hw⟩
  exact ⟨hc, by rw [hinter, card_erase_of_mem hx, hA]⟩


private lemma arith_51_a6 {n1 n2 n3 n4 : ℕ} (hsum : n1 + n2 + n3 + n4 ≤ 6)
    (h : (64 - 30 * (n1 : ℤ) - 28 * (n2 : ℤ) - 24 * (n3 : ℤ) - 16 * (n4 : ℤ) = 2 ∧
          2 + 30 * (n1 : ℤ) + 14 * (n2 : ℤ) + 6 * (n3 : ℤ) + 2 * (n4 : ℤ) = 64) ∨
         (64 - 30 * (n1 : ℤ) - 28 * (n2 : ℤ) - 24 * (n3 : ℤ) - 16 * (n4 : ℤ) = 4 ∧
          2 + 30 * (n1 : ℤ) + 14 * (n2 : ℤ) + 6 * (n3 : ℤ) + 2 * (n4 : ℤ) = 32) ∨
         (64 - 30 * (n1 : ℤ) - 28 * (n2 : ℤ) - 24 * (n3 : ℤ) - 16 * (n4 : ℤ) = 8 ∧
          2 + 30 * (n1 : ℤ) + 14 * (n2 : ℤ) + 6 * (n3 : ℤ) + 2 * (n4 : ℤ) = 16) ∨
         (64 - 30 * (n1 : ℤ) - 28 * (n2 : ℤ) - 24 * (n3 : ℤ) - 16 * (n4 : ℤ) = 16 ∧
          2 + 30 * (n1 : ℤ) + 14 * (n2 : ℤ) + 6 * (n3 : ℤ) + 2 * (n4 : ℤ) = 8) ∨
         (64 - 30 * (n1 : ℤ) - 28 * (n2 : ℤ) - 24 * (n3 : ℤ) - 16 * (n4 : ℤ) = 32 ∧
          2 + 30 * (n1 : ℤ) + 14 * (n2 : ℤ) + 6 * (n3 : ℤ) + 2 * (n4 : ℤ) = 4) ∨
         (64 - 30 * (n1 : ℤ) - 28 * (n2 : ℤ) - 24 * (n3 : ℤ) - 16 * (n4 : ℤ) = 64 ∧
          2 + 30 * (n1 : ℤ) + 14 * (n2 : ℤ) + 6 * (n3 : ℤ) + 2 * (n4 : ℤ) = 2)) :
    n1 = 0 ∧ n2 = 0 ∧ n3 = 0 ∧ (n4 = 0 ∨ n4 = 3) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

private lemma arith_42_a6 {c n1 n2 n3 n5 : ℕ} (hc : c ≤ 2) (hsum : n1 + n2 + n3 + n5 ≤ 5)
    (h : (32 - 16 * (c : ℤ) - 14 * (n1 : ℤ) - 12 * (n2 : ℤ) - 8 * (n3 : ℤ) + 16 * (n5 : ℤ) = 2 ∧
          4 + 2 * (c : ℤ) + 28 * (n1 : ℤ) + 12 * (n2 : ℤ) + 4 * (n3 : ℤ) - 2 * (n5 : ℤ) = 64) ∨
         (32 - 16 * (c : ℤ) - 14 * (n1 : ℤ) - 12 * (n2 : ℤ) - 8 * (n3 : ℤ) + 16 * (n5 : ℤ) = 4 ∧
          4 + 2 * (c : ℤ) + 28 * (n1 : ℤ) + 12 * (n2 : ℤ) + 4 * (n3 : ℤ) - 2 * (n5 : ℤ) = 32) ∨
         (32 - 16 * (c : ℤ) - 14 * (n1 : ℤ) - 12 * (n2 : ℤ) - 8 * (n3 : ℤ) + 16 * (n5 : ℤ) = 8 ∧
          4 + 2 * (c : ℤ) + 28 * (n1 : ℤ) + 12 * (n2 : ℤ) + 4 * (n3 : ℤ) - 2 * (n5 : ℤ) = 16) ∨
         (32 - 16 * (c : ℤ) - 14 * (n1 : ℤ) - 12 * (n2 : ℤ) - 8 * (n3 : ℤ) + 16 * (n5 : ℤ) = 16 ∧
          4 + 2 * (c : ℤ) + 28 * (n1 : ℤ) + 12 * (n2 : ℤ) + 4 * (n3 : ℤ) - 2 * (n5 : ℤ) = 8) ∨
         (32 - 16 * (c : ℤ) - 14 * (n1 : ℤ) - 12 * (n2 : ℤ) - 8 * (n3 : ℤ) + 16 * (n5 : ℤ) = 32 ∧
          4 + 2 * (c : ℤ) + 28 * (n1 : ℤ) + 12 * (n2 : ℤ) + 4 * (n3 : ℤ) - 2 * (n5 : ℤ) = 4) ∨
         (32 - 16 * (c : ℤ) - 14 * (n1 : ℤ) - 12 * (n2 : ℤ) - 8 * (n3 : ℤ) + 16 * (n5 : ℤ) = 64 ∧
          4 + 2 * (c : ℤ) + 28 * (n1 : ℤ) + 12 * (n2 : ℤ) + 4 * (n3 : ℤ) - 2 * (n5 : ℤ) = 2)) :
    n1 = 0 ∧ n2 = 0 ∧ n5 = c ∧ (n3 = 0 ∨ n3 = 3) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

private lemma arith_33_a6 {n1 n2 n4 n5 : ℕ} (hsum : n1 + n2 + n4 + n5 ≤ 4)
    (h : (16 - 6 * (n1 : ℤ) - 4 * (n2 : ℤ) + 8 * (n4 : ℤ) + 24 * (n5 : ℤ) = 2 ∧
          8 + 24 * (n1 : ℤ) + 8 * (n2 : ℤ) - 4 * (n4 : ℤ) - 6 * (n5 : ℤ) = 64) ∨
         (16 - 6 * (n1 : ℤ) - 4 * (n2 : ℤ) + 8 * (n4 : ℤ) + 24 * (n5 : ℤ) = 4 ∧
          8 + 24 * (n1 : ℤ) + 8 * (n2 : ℤ) - 4 * (n4 : ℤ) - 6 * (n5 : ℤ) = 32) ∨
         (16 - 6 * (n1 : ℤ) - 4 * (n2 : ℤ) + 8 * (n4 : ℤ) + 24 * (n5 : ℤ) = 8 ∧
          8 + 24 * (n1 : ℤ) + 8 * (n2 : ℤ) - 4 * (n4 : ℤ) - 6 * (n5 : ℤ) = 16) ∨
         (16 - 6 * (n1 : ℤ) - 4 * (n2 : ℤ) + 8 * (n4 : ℤ) + 24 * (n5 : ℤ) = 16 ∧
          8 + 24 * (n1 : ℤ) + 8 * (n2 : ℤ) - 4 * (n4 : ℤ) - 6 * (n5 : ℤ) = 8) ∨
         (16 - 6 * (n1 : ℤ) - 4 * (n2 : ℤ) + 8 * (n4 : ℤ) + 24 * (n5 : ℤ) = 32 ∧
          8 + 24 * (n1 : ℤ) + 8 * (n2 : ℤ) - 4 * (n4 : ℤ) - 6 * (n5 : ℤ) = 4) ∨
         (16 - 6 * (n1 : ℤ) - 4 * (n2 : ℤ) + 8 * (n4 : ℤ) + 24 * (n5 : ℤ) = 64 ∧
          8 + 24 * (n1 : ℤ) + 8 * (n2 : ℤ) - 4 * (n4 : ℤ) - 6 * (n5 : ℤ) = 2)) :
    n4 = 0 ∧ n5 = 0 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- Dichotomy for (5, 1)-sets at a = 6 via the invariant F + 8 * G on insert y A. -/
theorem dichotomy_51_a6 {A : Finset (Fin 12)} {u v : Finset (Fin 12) → ℤ}
    (hA : A.card = 6) (hV : Valid 6 A u v) {y : Fin 12} (hy : y ∉ A) :
    (∀ x ∈ A, (u (insert y (A.erase x)) = 0 ∧ v (insert y (A.erase x)) = 0) ∨
              (u (insert y (A.erase x)) = -16 ∧ v (insert y (A.erase x)) = 2)) ∧
    ((A.filter (fun x => u (insert y (A.erase x)) = -16)).card = 0 ∨
     (A.filter (fun x => u (insert y (A.erase x)) = -16)).card = 3) := by
  set X := insert y A
  have hXcard : X.card = 7 := by rw [card_insert_of_notMem hy, hA]
  have hXA : X ∩ A = A := by ext w; simp only [X, mem_inter, mem_insert]; tauto
  have hXAc : X ∩ Aᶜ = {y} := by
    ext w; simp only [X, mem_inter, mem_insert, mem_compl, mem_singleton]
    constructor
    · rintro ⟨rfl | hwA, hwnA⟩
      · rfl
      · exact (hwnA hwA).elim
    · rintro rfl; exact ⟨Or.inl rfl, hy⟩
  have hX_erase_y : X.erase y = A := erase_insert hy
  have hX_erase_x : ∀ x ∈ A, X.erase x = insert y (A.erase x) := by
    intro x hx
    have hne : y ≠ x := fun h => hy (h ▸ hx)
    ext w; simp only [X, mem_erase, mem_insert]
    constructor
    · rintro ⟨hwx, rfl | hwA⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hwx, hwA⟩
    · rintro (rfl | ⟨hwx, hwA⟩)
      · exact ⟨hne, Or.inl rfl⟩
      · exact ⟨hwx, Or.inr hwA⟩
  have hF_sum : ∑ R ∈ X.powersetCard 6, u R = ∑ x ∈ A, u (insert y (A.erase x)) := by
    rw [sum_powersetCard_six_of_card_seven X hXcard u, sum_insert hy, hX_erase_y,
      (u_v_A_eq_zero hA hV).1, zero_add]
    exact sum_congr rfl (fun x hx => by rw [hX_erase_x x hx])
  have hG_sum : ∑ R ∈ X.powersetCard 6, v R = ∑ x ∈ A, v (insert y (A.erase x)) := by
    rw [sum_powersetCard_six_of_card_seven X hXcard v, sum_insert hy, hX_erase_y,
      (u_v_A_eq_zero hA hV).2, zero_add]
    exact sum_congr rfl (fun x hx => by rw [hX_erase_x x hx])
  set n1 := (A.filter (fun x => u (insert y (A.erase x)) = -30)).card
  set n2 := (A.filter (fun x => u (insert y (A.erase x)) = -28)).card
  set n3 := (A.filter (fun x => u (insert y (A.erase x)) = -24)).card
  set n4 := (A.filter (fun x => u (insert y (A.erase x)) = -16)).card
  have hvals : ∀ x ∈ A,
      (u (insert y (A.erase x)) = -30 ∧ v (insert y (A.erase x)) = 30) ∨
      (u (insert y (A.erase x)) = -28 ∧ v (insert y (A.erase x)) = 14) ∨
      (u (insert y (A.erase x)) = -24 ∧ v (insert y (A.erase x)) = 6) ∨
      (u (insert y (A.erase x)) = -16 ∧ v (insert y (A.erase x)) = 2) ∨
      (u (insert y (A.erase x)) = 0 ∧ v (insert y (A.erase x)) = 0) := by
    intro x hx
    obtain ⟨hc, hca⟩ := card_swap_a6 hA hy hx
    exact uv_51_values hV hc hca
  have hu_eq : ∑ x ∈ A, u (insert y (A.erase x)) =
      -30 * (n1 : ℤ) - 28 * (n2 : ℤ) - 24 * (n3 : ℤ) - 16 * (n4 : ℤ) := by
    have hpt : ∀ x ∈ A, u (insert y (A.erase x)) =
        (if u (insert y (A.erase x)) = -30 then (-30 : ℤ) else 0) +
        (if u (insert y (A.erase x)) = -28 then (-28 : ℤ) else 0) +
        (if u (insert y (A.erase x)) = -24 then (-24 : ℤ) else 0) +
        (if u (insert y (A.erase x)) = -16 then (-16 : ℤ) else 0) := by
      intro x hx
      rcases hvals x hx with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
    rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib, sum_add_distrib]
    simp only [sum_ite, sum_const, nsmul_eq_mul, n1, n2, n3, n4]
    ring
  have hv_eq : ∑ x ∈ A, v (insert y (A.erase x)) =
      30 * (n1 : ℤ) + 14 * (n2 : ℤ) + 6 * (n3 : ℤ) + 2 * (n4 : ℤ) := by
    have hpt : ∀ x ∈ A, v (insert y (A.erase x)) =
        (if u (insert y (A.erase x)) = -30 then (30 : ℤ) else 0) +
        (if u (insert y (A.erase x)) = -28 then (14 : ℤ) else 0) +
        (if u (insert y (A.erase x)) = -24 then (6 : ℤ) else 0) +
        (if u (insert y (A.erase x)) = -16 then (2 : ℤ) else 0) := by
      intro x hx
      rcases hvals x hx with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [hu, hv]
    rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib, sum_add_distrib]
    simp only [sum_ite, sum_const, nsmul_eq_mul, n1, n2, n3, n4]
    ring
  have hsum_le : n1 + n2 + n3 + n4 ≤ 6 := by
    have hle : ∑ x ∈ A, ((if u (insert y (A.erase x)) = -30 then 1 else 0) +
        (if u (insert y (A.erase x)) = -28 then 1 else 0) +
        (if u (insert y (A.erase x)) = -24 then 1 else 0) +
        (if u (insert y (A.erase x)) = -16 then 1 else 0)) ≤ ∑ _x ∈ A, 1 := by
      refine sum_le_sum (fun x hx => ?_)
      rcases hvals x hx with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
    simp only [sum_add_distrib, ← card_filter, sum_const, smul_eq_mul, mul_one, hA] at hle
    exact hle
  have hFX : F 6 A u X = 64 - 30 * (n1 : ℤ) - 28 * (n2 : ℤ) - 24 * (n3 : ℤ) - 16 * (n4 : ℤ) := by
    rw [F, hXA, hA, hF_sum, hu_eq]; norm_num; ring
  have hGX : G 6 A v X = 2 + 30 * (n1 : ℤ) + 14 * (n2 : ℤ) + 6 * (n3 : ℤ) + 2 * (n4 : ℤ) := by
    rw [G, hXAc, card_singleton, hG_sum, hv_eq]; norm_num; ring
  obtain ⟨hFgt1, hGgt1⟩ := FG_ne_one_of_pos_inter hV (X := X) (by rw [hXA, hA]; omega)
    (by rw [hXAc, card_singleton]; omega)
  have hmul := (hV X).2.2.1
  rw [hXcard] at hmul
  have hfg := mul_eq_128_gt_one hFgt1 hGgt1 (by norm_num at hmul; exact hmul)
  rw [hFX, hGX] at hfg
  have hkill : n1 = 0 ∧ n2 = 0 ∧ n3 = 0 ∧ (n4 = 0 ∨ n4 = 3) := arith_51_a6 hsum_le hfg
  obtain ⟨hn1, hn2, hn3, hn4⟩ := hkill
  refine ⟨fun x hx => ?_, hn4⟩
  rcases hvals x hx with ⟨hu, _⟩ | ⟨hu, _⟩ | ⟨hu, _⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exfalso; have : 0 < n1 := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hu⟩⟩; omega
  · exfalso; have : 0 < n2 := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hu⟩⟩; omega
  · exfalso; have : 0 < n3 := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hu⟩⟩; omega
  · exact Or.inr ⟨hu, hv⟩
  · exact Or.inl ⟨hu, hv⟩

lemma card_swap2_a6 {A : Finset (Fin 12)} (hA : A.card = 6)
    {y₁ y₂ : Fin 12} (hy₁ : y₁ ∉ A) (hy₂ : y₂ ∉ A) (hyne : y₁ ≠ y₂)
    {x₀ x : Fin 12} (hx₀ : x₀ ∈ A) (hx : x ∈ A.erase x₀) :
    (insert y₁ (insert y₂ ((A.erase x₀).erase x))).card = 6 ∧
      ((insert y₁ (insert y₂ ((A.erase x₀).erase x))) ∩ A).card = 4 := by
  have hB : ((A.erase x₀).erase x).card = 4 := by
    rw [card_erase_of_mem hx, card_erase_of_mem hx₀, hA]
  have hy₂' : y₂ ∉ (A.erase x₀).erase x := fun h =>
    hy₂ (mem_of_mem_erase (mem_of_mem_erase h))
  have hy₁' : y₁ ∉ insert y₂ ((A.erase x₀).erase x) := by
    simp only [mem_insert, not_or]
    exact ⟨hyne, fun h => hy₁ (mem_of_mem_erase (mem_of_mem_erase h))⟩
  have hc : (insert y₁ (insert y₂ ((A.erase x₀).erase x))).card = 6 := by
    rw [card_insert_of_notMem hy₁', card_insert_of_notMem hy₂', hB]
  have hinter : (insert y₁ (insert y₂ ((A.erase x₀).erase x))) ∩ A = (A.erase x₀).erase x := by
    ext w; simp only [mem_inter, mem_insert]
    constructor
    · rintro ⟨rfl | rfl | hw, hwA⟩
      · exact (hy₁ hwA).elim
      · exact (hy₂ hwA).elim
      · exact hw
    · intro hw
      exact ⟨Or.inr (Or.inr hw), mem_of_mem_erase (mem_of_mem_erase hw)⟩
  exact ⟨hc, by rw [hinter, hB]⟩

/-- Dichotomy for (4, 2)-sets at a = 6 on X = (A.erase x₀) ∪ {y₁, y₂}. -/
theorem dichotomy_42_a6 {A : Finset (Fin 12)} {u v : Finset (Fin 12) → ℤ}
    (hA : A.card = 6) (hV : Valid 6 A u v)
    {y₁ y₂ : Fin 12} (hy₁ : y₁ ∉ A) (hy₂ : y₂ ∉ A) (hyne : y₁ ≠ y₂)
    {x₀ : Fin 12} (hx₀ : x₀ ∈ A) :
    (∀ x ∈ A.erase x₀,
      (u (insert y₁ (insert y₂ ((A.erase x₀).erase x))) = -8 ∧
       v (insert y₁ (insert y₂ ((A.erase x₀).erase x))) = 4) ∨
      (u (insert y₁ (insert y₂ ((A.erase x₀).erase x))) = 0 ∧
       v (insert y₁ (insert y₂ ((A.erase x₀).erase x))) = 0) ∨
      (u (insert y₁ (insert y₂ ((A.erase x₀).erase x))) = 16 ∧
       v (insert y₁ (insert y₂ ((A.erase x₀).erase x))) = -2)) ∧
    ((A.erase x₀).filter (fun x => u (insert y₁ (insert y₂ ((A.erase x₀).erase x))) = 16)).card =
      (if u (insert y₁ (A.erase x₀)) = -16 then 1 else 0) +
      (if u (insert y₂ (A.erase x₀)) = -16 then 1 else 0) ∧
    (((A.erase x₀).filter (fun x => u (insert y₁ (insert y₂ ((A.erase x₀).erase x))) = -8)).card = 0 ∨
     ((A.erase x₀).filter (fun x => u (insert y₁ (insert y₂ ((A.erase x₀).erase x))) = -8)).card = 3) := by
  set B := A.erase x₀
  have hBcard : B.card = 5 := by rw [card_erase_of_mem hx₀, hA]
  have hy₁B : y₁ ∉ B := fun h => hy₁ (mem_of_mem_erase h)
  have hy₂B : y₂ ∉ B := fun h => hy₂ (mem_of_mem_erase h)
  set X := insert y₁ (insert y₂ B)
  have hy₁n : y₁ ∉ insert y₂ B := by simp only [mem_insert, not_or]; exact ⟨hyne, hy₁B⟩
  have hXcard : X.card = 7 := by rw [card_insert_of_notMem hy₁n, card_insert_of_notMem hy₂B, hBcard]
  have hXA : X ∩ A = B := by
    ext w; simp only [X, B, mem_inter, mem_insert, mem_erase]
    constructor
    · rintro ⟨rfl | rfl | ⟨hwne, hwA⟩, hwA'⟩
      · exact (hy₁ hwA').elim
      · exact (hy₂ hwA').elim
      · exact ⟨hwne, hwA⟩
    · rintro ⟨hwne, hwA⟩
      exact ⟨Or.inr (Or.inr ⟨hwne, hwA⟩), hwA⟩
  have hXAc : X ∩ Aᶜ = {y₁, y₂} := by
    ext w; simp only [X, B, mem_inter, mem_insert, mem_compl, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | hwB, hwnA⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hwnA (mem_of_mem_erase hwB)).elim
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hy₁⟩
      · exact ⟨Or.inr (Or.inl rfl), hy₂⟩
  have hXAc_card : (X ∩ Aᶜ).card = 2 := by rw [hXAc, card_pair hyne]
  have hX_erase_y1 : X.erase y₁ = insert y₂ B := erase_insert hy₁n
  have hX_erase_y2 : X.erase y₂ = insert y₁ B := by
    ext w; simp only [X, mem_erase, mem_insert]
    constructor
    · rintro ⟨hw2, rfl | rfl | hwB⟩
      · exact Or.inl rfl
      · exact (hw2 rfl).elim
      · exact Or.inr hwB
    · rintro (rfl | hwB)
      · exact ⟨hyne, Or.inl rfl⟩
      · exact ⟨fun h => hy₂B (h ▸ hwB), Or.inr (Or.inr hwB)⟩
  have hX_erase_x : ∀ x ∈ B, X.erase x = insert y₁ (insert y₂ (B.erase x)) := by
    intro x hx
    have h1 : y₁ ≠ x := fun h => hy₁B (h ▸ hx)
    have h2 : y₂ ≠ x := fun h => hy₂B (h ▸ hx)
    ext w; simp only [X, mem_erase, mem_insert]
    constructor
    · rintro ⟨hwx, rfl | rfl | hwB⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨hwx, hwB⟩)
    · rintro (rfl | rfl | ⟨hwx, hwB⟩)
      · exact ⟨h1, Or.inl rfl⟩
      · exact ⟨h2, Or.inr (Or.inl rfl)⟩
      · exact ⟨hwx, Or.inr (Or.inr hwB)⟩
  have hsum_X : ∀ f : Finset (Fin 12) → ℤ,
      ∑ R ∈ X.powersetCard 6, f R =
        f (insert y₂ B) + f (insert y₁ B) + ∑ x ∈ B, f (insert y₁ (insert y₂ (B.erase x))) := by
    intro f
    rw [sum_powersetCard_six_of_card_seven X hXcard f, sum_insert hy₁n, sum_insert hy₂B,
      hX_erase_y1, hX_erase_y2, add_assoc]
    congr 1; congr 1
    exact sum_congr rfl (fun x hx => by rw [hX_erase_x x hx])
  have h51_1 := (dichotomy_51_a6 hA hV hy₁).1 x₀ hx₀
  have h51_2 := (dichotomy_51_a6 hA hV hy₂).1 x₀ hx₀
  set c : ℕ := (if u (insert y₁ B) = -16 then 1 else 0) +
               (if u (insert y₂ B) = -16 then 1 else 0)
  have hc_le : c ≤ 2 := by dsimp only [c]; split_ifs <;> omega
  have hu51 : u (insert y₂ B) + u (insert y₁ B) = -16 * (c : ℤ) := by
    dsimp only [c]
    rcases h51_1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases h51_2 with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
      simp [B, h1, h2]
  have hv51 : v (insert y₂ B) + v (insert y₁ B) = 2 * (c : ℤ) := by
    dsimp only [c]
    rcases h51_1 with ⟨h1, hv1⟩ | ⟨h1, hv1⟩ <;> rcases h51_2 with ⟨h2, hv2⟩ | ⟨h2, hv2⟩ <;>
      simp [B, h1, hv1, h2, hv2]
  set n1 := (B.filter (fun x => u (insert y₁ (insert y₂ (B.erase x))) = -14)).card
  set n2 := (B.filter (fun x => u (insert y₁ (insert y₂ (B.erase x))) = -12)).card
  set n3 := (B.filter (fun x => u (insert y₁ (insert y₂ (B.erase x))) = -8)).card
  set n5 := (B.filter (fun x => u (insert y₁ (insert y₂ (B.erase x))) = 16)).card
  have hvals : ∀ x ∈ B,
      (u (insert y₁ (insert y₂ (B.erase x))) = -14 ∧ v (insert y₁ (insert y₂ (B.erase x))) = 28) ∨
      (u (insert y₁ (insert y₂ (B.erase x))) = -12 ∧ v (insert y₁ (insert y₂ (B.erase x))) = 12) ∨
      (u (insert y₁ (insert y₂ (B.erase x))) = -8 ∧ v (insert y₁ (insert y₂ (B.erase x))) = 4) ∨
      (u (insert y₁ (insert y₂ (B.erase x))) = 0 ∧ v (insert y₁ (insert y₂ (B.erase x))) = 0) ∨
      (u (insert y₁ (insert y₂ (B.erase x))) = 16 ∧ v (insert y₁ (insert y₂ (B.erase x))) = -2) := by
    intro x hx
    obtain ⟨hc, hca⟩ := card_swap2_a6 hA hy₁ hy₂ hyne hx₀ hx
    exact uv_42_values hV hc hca
  have hu_B : ∑ x ∈ B, u (insert y₁ (insert y₂ (B.erase x))) =
      -14 * (n1 : ℤ) - 12 * (n2 : ℤ) - 8 * (n3 : ℤ) + 16 * (n5 : ℤ) := by
    have hpt : ∀ x ∈ B, u (insert y₁ (insert y₂ (B.erase x))) =
        (if u (insert y₁ (insert y₂ (B.erase x))) = -14 then (-14 : ℤ) else 0) +
        (if u (insert y₁ (insert y₂ (B.erase x))) = -12 then (-12 : ℤ) else 0) +
        (if u (insert y₁ (insert y₂ (B.erase x))) = -8 then (-8 : ℤ) else 0) +
        (if u (insert y₁ (insert y₂ (B.erase x))) = 16 then (16 : ℤ) else 0) := by
      intro x hx
      rcases hvals x hx with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
    rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib, sum_add_distrib]
    simp only [sum_ite, sum_const, nsmul_eq_mul, n1, n2, n3, n5]
    ring
  have hv_B : ∑ x ∈ B, v (insert y₁ (insert y₂ (B.erase x))) =
      28 * (n1 : ℤ) + 12 * (n2 : ℤ) + 4 * (n3 : ℤ) - 2 * (n5 : ℤ) := by
    have hpt : ∀ x ∈ B, v (insert y₁ (insert y₂ (B.erase x))) =
        (if u (insert y₁ (insert y₂ (B.erase x))) = -14 then (28 : ℤ) else 0) +
        (if u (insert y₁ (insert y₂ (B.erase x))) = -12 then (12 : ℤ) else 0) +
        (if u (insert y₁ (insert y₂ (B.erase x))) = -8 then (4 : ℤ) else 0) +
        (if u (insert y₁ (insert y₂ (B.erase x))) = 16 then (-2 : ℤ) else 0) := by
      intro x hx
      rcases hvals x hx with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [hu, hv]
    rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib, sum_add_distrib]
    simp only [sum_ite, sum_const, nsmul_eq_mul, n1, n2, n3, n5]
    ring
  have hsum_le : n1 + n2 + n3 + n5 ≤ 5 := by
    have hle : ∑ x ∈ B, ((if u (insert y₁ (insert y₂ (B.erase x))) = -14 then 1 else 0) +
        (if u (insert y₁ (insert y₂ (B.erase x))) = -12 then 1 else 0) +
        (if u (insert y₁ (insert y₂ (B.erase x))) = -8 then 1 else 0) +
        (if u (insert y₁ (insert y₂ (B.erase x))) = 16 then 1 else 0)) ≤ ∑ _x ∈ B, 1 := by
      refine sum_le_sum (fun x hx => ?_)
      rcases hvals x hx with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
    simp only [sum_add_distrib, ← card_filter, sum_const, smul_eq_mul, mul_one, hBcard] at hle
    exact hle
  have hFX : F 6 A u X = 32 - 16 * (c : ℤ) - 14 * (n1 : ℤ) - 12 * (n2 : ℤ) -
      8 * (n3 : ℤ) + 16 * (n5 : ℤ) := by
    rw [F, hXA, hBcard, hsum_X u, hu51, hu_B]; norm_num; ring
  have hGX : G 6 A v X = 4 + 2 * (c : ℤ) + 28 * (n1 : ℤ) + 12 * (n2 : ℤ) +
      4 * (n3 : ℤ) - 2 * (n5 : ℤ) := by
    rw [G, hXAc_card, hsum_X v, hv51, hv_B]; norm_num; ring
  obtain ⟨hFgt1, hGgt1⟩ := FG_ne_one_of_pos_inter hV (X := X) (by rw [hXA, hBcard]; omega)
    (by rw [hXAc_card]; omega)
  have hmul := (hV X).2.2.1
  rw [hXcard] at hmul
  have hfg := mul_eq_128_gt_one hFgt1 hGgt1 (by norm_num at hmul; exact hmul)
  rw [hFX, hGX] at hfg
  have hkill : n1 = 0 ∧ n2 = 0 ∧ n5 = c ∧ (n3 = 0 ∨ n3 = 3) := arith_42_a6 hc_le hsum_le hfg
  obtain ⟨hn1, hn2, hn5, hn3⟩ := hkill
  refine ⟨fun x hx => ?_, hn5, hn3⟩
  rcases hvals x hx with ⟨hu, _⟩ | ⟨hu, _⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exfalso; have : 0 < n1 := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hu⟩⟩; omega
  · exfalso; have : 0 < n2 := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hu⟩⟩; omega
  · exact Or.inl ⟨hu, hv⟩
  · exact Or.inr (Or.inl ⟨hu, hv⟩)
  · exact Or.inr (Or.inr ⟨hu, hv⟩)

lemma sum_pair_indicator {α : Type*} [DecidableEq α] (A : Finset α)
    (P : Finset α → Prop) [DecidablePred P] :
    ∑ x₀ ∈ A, ((A.erase x₀).filter (fun x => P {x₀, x})).card =
      2 * ((A.powersetCard 2).filter P).card := by
  have hlhs : ∑ x₀ ∈ A, ((A.erase x₀).filter (fun x => P {x₀, x})).card =
      ∑ x₀ ∈ A, ∑ x ∈ A.erase x₀, if P {x₀, x} then 1 else 0 := by
    refine sum_congr rfl (fun x₀ _ => ?_)
    rw [card_filter]
  have hrhs : 2 * ((A.powersetCard 2).filter P).card =
      ∑ e ∈ (A.powersetCard 2).filter P, e.card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl (fun e he => ?_)
    exact (mem_powersetCard.mp (mem_filter.mp he).1).2.symm
  rw [hlhs, hrhs]
  have h1 : ∑ e ∈ (A.powersetCard 2).filter P, e.card =
      ∑ e ∈ A.powersetCard 2, ∑ x₀ ∈ A, if x₀ ∈ e ∧ P e then 1 else 0 := by
    rw [sum_filter]
    refine sum_congr rfl (fun e he => ?_)
    by_cases hP : P e
    · simp only [hP, and_true, ↓reduceIte]
      have hsub : e ⊆ A := (mem_powersetCard.mp he).1
      rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub]
    · simp [hP]
  rw [h1, sum_comm]
  refine sum_congr rfl (fun x₀ hx₀ => ?_)
  have hbij : ∑ x ∈ A.erase x₀, (if P {x₀, x} then 1 else 0) =
      ∑ e ∈ (A.erase x₀).image (fun x => ({x₀, x} : Finset α)), if P e then 1 else 0 := by
    rw [sum_image]
    intro a ha b hb hab
    dsimp only at hab
    have hna : a ≠ x₀ := (mem_erase.mp ha).1
    have ha_in : a ∈ ({x₀, b} : Finset α) := hab ▸ mem_insert_of_mem (mem_singleton_self a)
    simp only [mem_insert, mem_singleton] at ha_in
    rcases ha_in with rfl | rfl
    · exact (hna rfl).elim
    · rfl
  rw [hbij]
  have himg : (A.erase x₀).image (fun x => ({x₀, x} : Finset α)) =
      (A.powersetCard 2).filter (fun e => x₀ ∈ e) := by
    ext e
    simp only [mem_image, mem_erase, mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨x, ⟨hneq, hxA⟩, rfl⟩
      refine ⟨⟨?_, card_pair hneq.symm⟩, mem_insert_self x₀ {x}⟩
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    · rintro ⟨⟨heA, hec⟩, hx₀e⟩
      have hc1 : (e.erase x₀).card = 1 := by rw [card_erase_of_mem hx₀e, hec]
      obtain ⟨x, hx⟩ := card_eq_one.mp hc1
      have hxe : x ∈ e.erase x₀ := hx ▸ mem_singleton_self x
      refine ⟨x, ⟨(mem_erase.mp hxe).1, heA (mem_of_mem_erase hxe)⟩, ?_⟩
      ext w
      simp only [mem_insert, mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · exact hx₀e
        · exact mem_of_mem_erase hxe
      · intro hwe
        by_cases hw : w = x₀
        · exact Or.inl hw
        · right
          have : w ∈ e.erase x₀ := mem_erase.mpr ⟨hw, hwe⟩
          rw [hx, mem_singleton] at this
          exact this
  rw [himg, sum_filter]
  refine sum_congr rfl (fun e _ => ?_)
  by_cases h1 : x₀ ∈ e <;> by_cases h2 : P e <;> simp [h1, h2]

lemma sdiff_pair_eq_erase {α : Type*} [DecidableEq α] (A : Finset α) (x₀ x : α) :
    A \ ({x₀, x} : Finset α) = (A.erase x₀).erase x := by
  ext w; simp only [mem_sdiff, mem_insert, mem_singleton, mem_erase]; tauto

lemma sum_powersetCard_six_of_A_union_two {A : Finset (Fin 12)} (hA : A.card = 6)
    {y₁ y₂ : Fin 12} (hy₁ : y₁ ∉ A) (hy₂ : y₂ ∉ A) (hyne : y₁ ≠ y₂)
    (f : Finset (Fin 12) → ℤ) :
    ∑ R ∈ (insert y₁ (insert y₂ A)).powersetCard 6, f R =
      f A +
      ∑ x ∈ A, f (insert y₁ (A.erase x)) +
      ∑ x ∈ A, f (insert y₂ (A.erase x)) +
      ∑ e ∈ A.powersetCard 2, f (insert y₁ (insert y₂ (A \ e))) := by
  set X := insert y₁ (insert y₂ A)
  set P0 : Finset (Finset (Fin 12)) := {A}
  set P1 : Finset (Finset (Fin 12)) := A.image (fun x => insert y₁ (A.erase x))
  set P2 : Finset (Finset (Fin 12)) := A.image (fun x => insert y₂ (A.erase x))
  set P3 : Finset (Finset (Fin 12)) := (A.powersetCard 2).image (fun e => insert y₁ (insert y₂ (A \ e)))
  have hmem : ∀ R, R ∈ X.powersetCard 6 ↔ R ∈ P0 ∨ R ∈ P1 ∨ R ∈ P2 ∨ R ∈ P3 := by
    intro R
    simp only [mem_powersetCard, P0, P1, P2, P3, mem_singleton, mem_image]
    constructor
    · rintro ⟨hRX, hRc⟩
      by_cases hy1R : y₁ ∈ R <;> by_cases hy2R : y₂ ∈ R
      · right; right; right
        have hRsplit : R = insert y₁ (insert y₂ (R ∩ A)) := by
          ext w; simp only [mem_insert, mem_inter]
          constructor
          · intro hwR
            have hwX := hRX hwR
            simp only [X, mem_insert] at hwX
            rcases hwX with rfl | rfl | hwA
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr ⟨hwR, hwA⟩)
          · rintro (rfl | rfl | ⟨hwR, _⟩) <;> assumption
        have hy2nRA : y₂ ∉ R ∩ A := fun h => hy₂ (mem_inter.mp h).2
        have hy1nRA : y₁ ∉ insert y₂ (R ∩ A) := by
          simp only [mem_insert, not_or]
          exact ⟨hyne, fun h => hy₁ (mem_inter.mp h).2⟩
        have hRAcard : (R ∩ A).card = 4 := by
          have := hRc
          rw [hRsplit, card_insert_of_notMem hy1nRA, card_insert_of_notMem hy2nRA] at this
          omega
        refine ⟨A \ (R ∩ A), ⟨sdiff_subset, ?_⟩, ?_⟩
        · rw [card_sdiff_of_subset inter_subset_right, hA, hRAcard]
        · rw [Finset.sdiff_sdiff_eq_self inter_subset_right, ← hRsplit]
      · right; left
        have hRsplit : R = insert y₁ (R ∩ A) := by
          ext w; simp only [mem_insert, mem_inter]
          constructor
          · intro hwR
            have hwX := hRX hwR
            simp only [X, mem_insert] at hwX
            rcases hwX with rfl | rfl | hwA
            · exact Or.inl rfl
            · exact (hy2R hwR).elim
            · exact Or.inr ⟨hwR, hwA⟩
          · rintro (rfl | ⟨hwR, _⟩) <;> assumption
        have hy1nRA : y₁ ∉ R ∩ A := fun h => hy₁ (mem_inter.mp h).2
        have hRAcard : (R ∩ A).card = 5 := by
          have := hRc
          rw [hRsplit, card_insert_of_notMem hy1nRA] at this
          omega
        have hdiff : (A \ (R ∩ A)).card = 1 := by
          rw [card_sdiff_of_subset inter_subset_right, hA, hRAcard]
        obtain ⟨x, hx⟩ := card_eq_one.mp hdiff
        have hxA : x ∈ A := (mem_sdiff.mp (hx ▸ mem_singleton_self x)).1
        have hxn : x ∉ R ∩ A := (mem_sdiff.mp (hx ▸ mem_singleton_self x)).2
        refine ⟨x, hxA, ?_⟩
        have hRAeq : A.erase x = R ∩ A := by
          ext w; simp only [mem_erase, mem_inter]
          constructor
          · rintro ⟨hwx, hwA⟩
            by_contra hwn
            have : w ∈ A \ (R ∩ A) := mem_sdiff.mpr ⟨hwA, fun h => hwn (mem_inter.mp h)⟩
            rw [hx, mem_singleton] at this; exact hwx this
          · rintro ⟨hwR, hwA⟩
            exact ⟨fun h => hxn (h ▸ mem_inter.mpr ⟨hwR, hwA⟩), hwA⟩
        rw [hRAeq, ← hRsplit]
      · right; right; left
        have hRsplit : R = insert y₂ (R ∩ A) := by
          ext w; simp only [mem_insert, mem_inter]
          constructor
          · intro hwR
            have hwX := hRX hwR
            simp only [X, mem_insert] at hwX
            rcases hwX with rfl | rfl | hwA
            · exact (hy1R hwR).elim
            · exact Or.inl rfl
            · exact Or.inr ⟨hwR, hwA⟩
          · rintro (rfl | ⟨hwR, _⟩) <;> assumption
        have hy2nRA : y₂ ∉ R ∩ A := fun h => hy₂ (mem_inter.mp h).2
        have hRAcard : (R ∩ A).card = 5 := by
          have := hRc
          rw [hRsplit, card_insert_of_notMem hy2nRA] at this
          omega
        have hdiff : (A \ (R ∩ A)).card = 1 := by
          rw [card_sdiff_of_subset inter_subset_right, hA, hRAcard]
        obtain ⟨x, hx⟩ := card_eq_one.mp hdiff
        have hxA : x ∈ A := (mem_sdiff.mp (hx ▸ mem_singleton_self x)).1
        have hxn : x ∉ R ∩ A := (mem_sdiff.mp (hx ▸ mem_singleton_self x)).2
        refine ⟨x, hxA, ?_⟩
        have hRAeq : A.erase x = R ∩ A := by
          ext w; simp only [mem_erase, mem_inter]
          constructor
          · rintro ⟨hwx, hwA⟩
            by_contra hwn
            have : w ∈ A \ (R ∩ A) := mem_sdiff.mpr ⟨hwA, fun h => hwn (mem_inter.mp h)⟩
            rw [hx, mem_singleton] at this; exact hwx this
          · rintro ⟨hwR, hwA⟩
            exact ⟨fun h => hxn (h ▸ mem_inter.mpr ⟨hwR, hwA⟩), hwA⟩
        rw [hRAeq, ← hRsplit]
      · left
        have hRA : R ⊆ A := by
          intro w hwR
          have hwX := hRX hwR
          simp only [X, mem_insert] at hwX
          rcases hwX with rfl | rfl | hwA
          · exact (hy1R hwR).elim
          · exact (hy2R hwR).elim
          · exact hwA
        exact eq_of_subset_of_card_le hRA (by omega)
    · rintro (rfl | ⟨x, hxA, rfl⟩ | ⟨x, hxA, rfl⟩ | ⟨e, ⟨heA, hec⟩, rfl⟩)
      · refine ⟨fun w hw => mem_insert_of_mem (mem_insert_of_mem hw), hA⟩
      · refine ⟨?_, (card_swap_a6 hA hy₁ hxA).1⟩
        intro w hw; simp only [mem_insert, mem_erase] at hw
        rcases hw with rfl | ⟨_, hwA⟩
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_insert_of_mem hwA)
      · refine ⟨?_, (card_swap_a6 hA hy₂ hxA).1⟩
        intro w hw; simp only [mem_insert, mem_erase] at hw
        rcases hw with rfl | ⟨_, hwA⟩
        · exact mem_insert_of_mem (mem_insert_self _ A)
        · exact mem_insert_of_mem (mem_insert_of_mem hwA)
      · have hy2n : y₂ ∉ A \ e := fun h => hy₂ (mem_sdiff.mp h).1
        have hy1n : y₁ ∉ insert y₂ (A \ e) := by
          simp only [mem_insert, not_or]; exact ⟨hyne, fun h => hy₁ (mem_sdiff.mp h).1⟩
        refine ⟨?_, ?_⟩
        · intro w hw; simp only [mem_insert, mem_sdiff] at hw
          rcases hw with rfl | rfl | ⟨hwA, _⟩
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_insert_self _ A)
          · exact mem_insert_of_mem (mem_insert_of_mem hwA)
        · rw [card_insert_of_notMem hy1n, card_insert_of_notMem hy2n,
            card_sdiff_of_subset heA, hA, hec]
  have hunion : X.powersetCard 6 = P0 ∪ P1 ∪ P2 ∪ P3 := by
    ext R; simp only [hmem, mem_union]; tauto
  have hP0_1 : Disjoint P0 P1 := by
    rw [disjoint_left]; intro R h0 h1
    simp only [P0, P1, mem_singleton, mem_image] at h0 h1
    obtain ⟨x, _, hx⟩ := h1
    have : y₁ ∈ A := by rw [← h0, ← hx]; exact mem_insert_self _ _
    exact hy₁ this
  have hP01_2 : Disjoint (P0 ∪ P1) P2 := by
    rw [disjoint_left]; intro R h01 h2
    simp only [P0, P1, P2, mem_union, mem_singleton, mem_image] at h01 h2
    obtain ⟨x, _, hx⟩ := h2
    have hy2R : y₂ ∈ R := by rw [← hx]; exact mem_insert_self y₂ _
    rcases h01 with rfl | ⟨z, _, hz⟩
    · exact hy₂ hy2R
    · rw [← hz, mem_insert] at hy2R
      rcases hy2R with h | h
      · exact hyne h.symm
      · exact hy₂ (mem_of_mem_erase h)
  have hP012_3 : Disjoint (P0 ∪ P1 ∪ P2) P3 := by
    rw [disjoint_left]; intro R h012 h3
    simp only [P0, P1, P2, P3, mem_union, mem_singleton, mem_image] at h012 h3
    obtain ⟨e, _, he⟩ := h3
    have hy1R : y₁ ∈ R := by rw [← he]; exact mem_insert_self _ _
    have hy2R : y₂ ∈ R := by rw [← he]; exact mem_insert_of_mem (mem_insert_self y₂ _)
    rcases h012 with (rfl | ⟨z, _, hz⟩) | ⟨z, _, hz⟩
    · exact hy₁ hy1R
    · rw [← hz, mem_insert] at hy2R
      rcases hy2R with h | h
      · exact hyne h.symm
      · exact hy₂ (mem_of_mem_erase h)
    · rw [← hz, mem_insert] at hy1R
      rcases hy1R with h | h
      · exact hyne h
      · exact hy₁ (mem_of_mem_erase h)
  rw [hunion, sum_union hP012_3, sum_union hP01_2, sum_union hP0_1, sum_singleton]
  have hP1 : ∑ R ∈ P1, f R = ∑ x ∈ A, f (insert y₁ (A.erase x)) := by
    rw [sum_image]
    intro a ha b hb hab
    dsimp only at hab
    by_contra hne
    have : a ∈ insert y₁ (A.erase b) := mem_insert_of_mem (mem_erase.mpr ⟨hne, ha⟩)
    rw [← hab, mem_insert] at this
    rcases this with rfl | h
    · exact hy₁ ha
    · exact (mem_erase.mp h).1 rfl
  have hP2 : ∑ R ∈ P2, f R = ∑ x ∈ A, f (insert y₂ (A.erase x)) := by
    rw [sum_image]
    intro a ha b hb hab
    dsimp only at hab
    by_contra hne
    have : a ∈ insert y₂ (A.erase b) := mem_insert_of_mem (mem_erase.mpr ⟨hne, ha⟩)
    rw [← hab, mem_insert] at this
    rcases this with rfl | h
    · exact hy₂ ha
    · exact (mem_erase.mp h).1 rfl
  have hP3 : ∑ R ∈ P3, f R = ∑ e ∈ A.powersetCard 2, f (insert y₁ (insert y₂ (A \ e))) := by
    rw [sum_image]
    intro e1 he1 e2 he2 hab
    dsimp only at hab
    have h1 : e1 ⊆ A := (mem_powersetCard.mp he1).1
    have h2 : e2 ⊆ A := (mem_powersetCard.mp he2).1
    have hdiff : A \ e1 = A \ e2 := by
      ext w
      have hw1 : w ∈ insert y₁ (insert y₂ (A \ e1)) ↔ w ∈ insert y₁ (insert y₂ (A \ e2)) := by
        rw [hab]
      simp only [mem_insert, mem_sdiff] at hw1 ⊢
      constructor
      · rintro ⟨hwA, hwn1⟩
        have := hw1.mp (Or.inr (Or.inr ⟨hwA, hwn1⟩))
        rcases this with rfl | rfl | h
        · exact (hy₁ hwA).elim
        · exact (hy₂ hwA).elim
        · exact h
      · rintro ⟨hwA, hwn2⟩
        have := hw1.mpr (Or.inr (Or.inr ⟨hwA, hwn2⟩))
        rcases this with rfl | rfl | h
        · exact (hy₁ hwA).elim
        · exact (hy₂ hwA).elim
        · exact h
    have := congrArg (fun S => A \ S) hdiff
    rwa [Finset.sdiff_sdiff_eq_self h1, Finset.sdiff_sdiff_eq_self h2] at this
  rw [hP1, hP2, hP3]

/-- All (5, 1)-sets at a = 6 have u = 0 and v = 0. -/
theorem uv_51_eq_zero_a6 {A : Finset (Fin 12)} {u v : Finset (Fin 12) → ℤ}
    (hA : A.card = 6) (hV : Valid 6 A u v) {y : Fin 12} (hy : y ∉ A) {x : Fin 12} (hx : x ∈ A) :
    u (insert y (A.erase x)) = 0 ∧ v (insert y (A.erase x)) = 0 := by
  have h51y := dichotomy_51_a6 hA hV hy
  rcases h51y.1 x hx with h0 | h16
  · exact h0
  · exfalso
    set Sy := A.filter (fun z => u (insert y (A.erase z)) = -16)
    have hSy3 : Sy.card = 3 := by
      have hpos : 0 < Sy.card := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, h16.1⟩⟩
      rcases h51y.2 with h0 | h3
      · omega
      · exact h3
    have hAc6 : Aᶜ.card = 6 := card_Ac6 hA
    have hne : (Aᶜ.erase y).Nonempty := by
      rw [← card_pos, card_erase_of_mem (mem_compl.mpr hy), hAc6]; omega
    obtain ⟨y₂, hy₂e⟩ := hne
    have hyne : y ≠ y₂ := (mem_erase.mp hy₂e).1.symm
    have hy₂ : y₂ ∉ A := mem_compl.mp (mem_of_mem_erase hy₂e)
    have h51y2 := dichotomy_51_a6 hA hV hy₂
    set Sy2 := A.filter (fun z => u (insert y₂ (A.erase z)) = -16)
    set R2 := fun e : Finset (Fin 12) => insert y (insert y₂ (A \ e))
    set Pplus := (A.powersetCard 2).filter (fun e => u (R2 e) = 16)
    set Pneg := (A.powersetCard 2).filter (fun e => u (R2 e) = -8)
    have hdc : 2 * Pplus.card = Sy.card + Sy2.card := by
      rw [← sum_pair_indicator A (fun e => u (R2 e) = 16)]
      have hsum : ∑ x₀ ∈ A, ((A.erase x₀).filter (fun z => u (R2 {x₀, z}) = 16)).card =
          ∑ x₀ ∈ A, ((if u (insert y (A.erase x₀)) = -16 then 1 else 0) +
                     (if u (insert y₂ (A.erase x₀)) = -16 then 1 else 0)) := by
        refine sum_congr rfl (fun x₀ hx₀ => ?_)
        have h42 := (dichotomy_42_a6 hA hV hy hy₂ hyne hx₀).2.1
        have heq : (A.erase x₀).filter (fun z => u (R2 {x₀, z}) = 16) =
            (A.erase x₀).filter (fun z => u (insert y (insert y₂ ((A.erase x₀).erase z))) = 16) := by
          refine filter_congr (fun z _ => ?_)
          simp only [R2, sdiff_pair_eq_erase]
        rw [heq]
        exact h42
      rw [hsum, sum_add_distrib, ← card_filter, ← card_filter]
    have hSy2_3 : Sy2.card = 3 := by
      rcases h51y2.2 with h0 | h3 <;> omega
    have hPplus3 : Pplus.card = 3 := by omega
    set X₈ := insert y (insert y₂ A)
    have hy₁n : y ∉ insert y₂ A := by simp only [mem_insert, not_or]; exact ⟨hyne, hy⟩
    have hX₈card : X₈.card = 8 := by
      rw [card_insert_of_notMem hy₁n, card_insert_of_notMem hy₂, hA]
    have hX₈A : X₈ ∩ A = A := by ext w; simp only [X₈, mem_inter, mem_insert]; tauto
    have hX₈Ac : X₈ ∩ Aᶜ = {y, y₂} := by
      ext w; simp only [X₈, mem_inter, mem_insert, mem_compl, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | hwA, hwnA⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hwnA hwA).elim
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hy⟩
        · exact ⟨Or.inr (Or.inl rfl), hy₂⟩
    have hX₈Ac_card : (X₈ ∩ Aᶜ).card = 2 := by rw [hX₈Ac, card_pair hyne]
    have hsum_y1_u : ∑ z ∈ A, u (insert y (A.erase z)) = -16 * (Sy.card : ℤ) := by
      have hpt : ∀ z ∈ A, u (insert y (A.erase z)) =
          if u (insert y (A.erase z)) = -16 then (-16 : ℤ) else 0 := by
        intro z hz; rcases h51y.1 z hz with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
      rw [sum_congr rfl hpt, sum_ite, sum_const, sum_const_zero, add_zero, nsmul_eq_mul]
      ring
    have hsum_y1_v : ∑ z ∈ A, v (insert y (A.erase z)) = 2 * (Sy.card : ℤ) := by
      have hpt : ∀ z ∈ A, v (insert y (A.erase z)) =
          if u (insert y (A.erase z)) = -16 then (2 : ℤ) else 0 := by
        intro z hz; rcases h51y.1 z hz with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [hu, hv]
      rw [sum_congr rfl hpt, sum_ite, sum_const, sum_const_zero, add_zero, nsmul_eq_mul]
      ring
    have hsum_y2_u : ∑ z ∈ A, u (insert y₂ (A.erase z)) = -16 * (Sy2.card : ℤ) := by
      have hpt : ∀ z ∈ A, u (insert y₂ (A.erase z)) =
          if u (insert y₂ (A.erase z)) = -16 then (-16 : ℤ) else 0 := by
        intro z hz; rcases h51y2.1 z hz with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
      rw [sum_congr rfl hpt, sum_ite, sum_const, sum_const_zero, add_zero, nsmul_eq_mul]
      ring
    have hsum_y2_v : ∑ z ∈ A, v (insert y₂ (A.erase z)) = 2 * (Sy2.card : ℤ) := by
      have hpt : ∀ z ∈ A, v (insert y₂ (A.erase z)) =
          if u (insert y₂ (A.erase z)) = -16 then (2 : ℤ) else 0 := by
        intro z hz; rcases h51y2.1 z hz with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [hu, hv]
      rw [sum_congr rfl hpt, sum_ite, sum_const, sum_const_zero, add_zero, nsmul_eq_mul]
      ring
    have h42_vals : ∀ e ∈ A.powersetCard 2,
        (u (R2 e) = -8 ∧ v (R2 e) = 4) ∨ (u (R2 e) = 0 ∧ v (R2 e) = 0) ∨
        (u (R2 e) = 16 ∧ v (R2 e) = -2) := by
      intro e he
      obtain ⟨heA, hec⟩ := mem_powersetCard.mp he
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hec
      have haA : a ∈ A := heA (mem_insert_self a {b})
      have hbA : b ∈ A := heA (mem_insert_of_mem (mem_singleton_self b))
      have hb_er : b ∈ A.erase a := mem_erase.mpr ⟨hab.symm, hbA⟩
      have h := (dichotomy_42_a6 hA hV hy hy₂ hyne haA).1 b hb_er
      simpa only [R2, sdiff_pair_eq_erase] using h
    have hsum_e_u : ∑ e ∈ A.powersetCard 2, u (R2 e) =
        16 * (Pplus.card : ℤ) - 8 * (Pneg.card : ℤ) := by
      have hpt : ∀ e ∈ A.powersetCard 2, u (R2 e) =
          (if u (R2 e) = 16 then (16 : ℤ) else 0) +
          (if u (R2 e) = -8 then (-8 : ℤ) else 0) := by
        intro e he; rcases h42_vals e he with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
      rw [sum_congr rfl hpt, sum_add_distrib]
      simp only [sum_ite, sum_const, nsmul_eq_mul, Pplus, Pneg]
      ring
    have hsum_e_v : ∑ e ∈ A.powersetCard 2, v (R2 e) =
        -2 * (Pplus.card : ℤ) + 4 * (Pneg.card : ℤ) := by
      have hpt : ∀ e ∈ A.powersetCard 2, v (R2 e) =
          (if u (R2 e) = 16 then (-2 : ℤ) else 0) +
          (if u (R2 e) = -8 then (4 : ℤ) else 0) := by
        intro e he; rcases h42_vals e he with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [hu, hv]
      rw [sum_congr rfl hpt, sum_add_distrib]
      simp only [sum_ite, sum_const, nsmul_eq_mul, Pplus, Pneg]
      ring
    have hFX₈ : F 6 A u X₈ = 16 - 8 * (Pneg.card : ℤ) := by
      rw [F, hX₈A, hA, sum_powersetCard_six_of_A_union_two hA hy hy₂ hyne u,
        (u_v_A_eq_zero hA hV).1, zero_add, hsum_y1_u, hsum_y2_u, hsum_e_u,
        hSy3, hSy2_3, hPplus3]
      norm_num; ring
    have hGX₈ : G 6 A v X₈ = 10 + 4 * (Pneg.card : ℤ) := by
      rw [G, hX₈Ac_card, sum_powersetCard_six_of_A_union_two hA hy hy₂ hyne v,
        (u_v_A_eq_zero hA hV).2, zero_add, hsum_y1_v, hsum_y2_v, hsum_e_v,
        hSy3, hSy2_3, hPplus3]
      norm_num; ring
    obtain ⟨hFpos, _, hmul, _, _⟩ := hV X₈
    rw [hFX₈] at hFpos
    rw [hX₈card, hFX₈, hGX₈] at hmul
    have hM_lt : Pneg.card < 2 := by omega
    interval_cases hM : Pneg.card <;> norm_num at hmul

/-- All (4, 2)-sets at a = 6 have u = 0 and v = 0. -/
theorem uv_42_eq_zero_a6 {A : Finset (Fin 12)} {u v : Finset (Fin 12) → ℤ}
    (hA : A.card = 6) (hV : Valid 6 A u v)
    {y₁ y₂ : Fin 12} (hy₁ : y₁ ∉ A) (hy₂ : y₂ ∉ A) (hyne : y₁ ≠ y₂)
    {e : Finset (Fin 12)} (he : e ∈ A.powersetCard 2) :
    u (insert y₁ (insert y₂ (A \ e))) = 0 ∧ v (insert y₁ (insert y₂ (A \ e))) = 0 := by
  set R2 := fun s : Finset (Fin 12) => insert y₁ (insert y₂ (A \ s))
  set Pplus := (A.powersetCard 2).filter (fun s => u (R2 s) = 16)
  set Pneg := (A.powersetCard 2).filter (fun s => u (R2 s) = -8)
  have h51_zero : ∀ y ∉ A, ∀ x ∈ A, u (insert y (A.erase x)) = 0 ∧ v (insert y (A.erase x)) = 0 :=
    fun y hy x hx => uv_51_eq_zero_a6 hA hV hy hx
  have hPplus0 : Pplus.card = 0 := by
    have hdc : 2 * Pplus.card = 0 := by
      rw [← sum_pair_indicator A (fun s => u (R2 s) = 16)]
      refine sum_eq_zero (fun x₀ hx₀ => ?_)
      have h42 := (dichotomy_42_a6 hA hV hy₁ hy₂ hyne hx₀).2.1
      have heq : (A.erase x₀).filter (fun z => u (R2 {x₀, z}) = 16) =
          (A.erase x₀).filter (fun z => u (insert y₁ (insert y₂ ((A.erase x₀).erase z))) = 16) := by
        refine filter_congr (fun z _ => ?_)
        simp only [R2, sdiff_pair_eq_erase]
      rw [heq, h42, (h51_zero y₁ hy₁ x₀ hx₀).1, (h51_zero y₂ hy₂ x₀ hx₀).1]
      simp
    omega
  have h42_vals : ∀ s ∈ A.powersetCard 2,
      (u (R2 s) = -8 ∧ v (R2 s) = 4) ∨ (u (R2 s) = 0 ∧ v (R2 s) = 0) := by
    intro s hs
    obtain ⟨hsA, hsc⟩ := mem_powersetCard.mp hs
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hsc
    have haA : a ∈ A := hsA (mem_insert_self a {b})
    have hbA : b ∈ A := hsA (mem_insert_of_mem (mem_singleton_self b))
    have hb_er : b ∈ A.erase a := mem_erase.mpr ⟨hab.symm, hbA⟩
    have h := (dichotomy_42_a6 hA hV hy₁ hy₂ hyne haA).1 b hb_er
    simp only [R2, sdiff_pair_eq_erase]
    rcases h with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr h2
    · exfalso
      have hmem : ({a, b} : Finset (Fin 12)) ∈ Pplus := by
        refine mem_filter.mpr ⟨hs, ?_⟩
        simpa only [R2, sdiff_pair_eq_erase] using h3.1
      have : 0 < Pplus.card := card_pos.mpr ⟨{a, b}, hmem⟩
      omega
  set X₈ := insert y₁ (insert y₂ A)
  have hy₁n : y₁ ∉ insert y₂ A := by simp only [mem_insert, not_or]; exact ⟨hyne, hy₁⟩
  have hX₈card : X₈.card = 8 := by
    rw [card_insert_of_notMem hy₁n, card_insert_of_notMem hy₂, hA]
  have hX₈A : X₈ ∩ A = A := by ext w; simp only [X₈, mem_inter, mem_insert]; tauto
  have hX₈Ac : X₈ ∩ Aᶜ = {y₁, y₂} := by
    ext w; simp only [X₈, mem_inter, mem_insert, mem_compl, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | hwA, hwnA⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hwnA hwA).elim
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hy₁⟩
      · exact ⟨Or.inr (Or.inl rfl), hy₂⟩
  have hX₈Ac_card : (X₈ ∩ Aᶜ).card = 2 := by rw [hX₈Ac, card_pair hyne]
  have hsum_e_u : ∑ s ∈ A.powersetCard 2, u (R2 s) = -8 * (Pneg.card : ℤ) := by
    have hpt : ∀ s ∈ A.powersetCard 2, u (R2 s) =
        if u (R2 s) = -8 then (-8 : ℤ) else 0 := by
      intro s hs; rcases h42_vals s hs with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
    rw [sum_congr rfl hpt, sum_ite, sum_const, sum_const_zero, add_zero, nsmul_eq_mul]
    ring
  have hsum_e_v : ∑ s ∈ A.powersetCard 2, v (R2 s) = 4 * (Pneg.card : ℤ) := by
    have hpt : ∀ s ∈ A.powersetCard 2, v (R2 s) =
        if u (R2 s) = -8 then (4 : ℤ) else 0 := by
      intro s hs; rcases h42_vals s hs with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [hu, hv]
    rw [sum_congr rfl hpt, sum_ite, sum_const, sum_const_zero, add_zero, nsmul_eq_mul]
    ring
  have hFX₈ : F 6 A u X₈ = 64 - 8 * (Pneg.card : ℤ) := by
    rw [F, hX₈A, hA, sum_powersetCard_six_of_A_union_two hA hy₁ hy₂ hyne u,
      (u_v_A_eq_zero hA hV).1, zero_add]
    have h1 : ∑ x ∈ A, u (insert y₁ (A.erase x)) = 0 :=
      sum_eq_zero (fun x hx => (h51_zero y₁ hy₁ x hx).1)
    have h2 : ∑ x ∈ A, u (insert y₂ (A.erase x)) = 0 :=
      sum_eq_zero (fun x hx => (h51_zero y₂ hy₂ x hx).1)
    rw [h1, h2, add_zero, zero_add, hsum_e_u]; norm_num; ring
  have hGX₈ : G 6 A v X₈ = 4 + 4 * (Pneg.card : ℤ) := by
    rw [G, hX₈Ac_card, sum_powersetCard_six_of_A_union_two hA hy₁ hy₂ hyne v,
      (u_v_A_eq_zero hA hV).2, zero_add]
    have h1 : ∑ x ∈ A, v (insert y₁ (A.erase x)) = 0 :=
      sum_eq_zero (fun x hx => (h51_zero y₁ hy₁ x hx).2)
    have h2 : ∑ x ∈ A, v (insert y₂ (A.erase x)) = 0 :=
      sum_eq_zero (fun x hx => (h51_zero y₂ hy₂ x hx).2)
    rw [h1, h2, add_zero, zero_add, hsum_e_v]; norm_num
  obtain ⟨hFpos, _, hmul, _, _⟩ := hV X₈
  rw [hFX₈] at hFpos
  rw [hX₈card, hFX₈, hGX₈] at hmul
  have hM_cases : Pneg.card = 0 ∨ Pneg.card = 7 := by
    have hM_lt : Pneg.card < 8 := by omega
    interval_cases hM : Pneg.card <;> norm_num at hmul <;> omega
  have h3div : 3 ∣ 2 * Pneg.card := by
    rw [← sum_pair_indicator A (fun s => u (R2 s) = -8)]
    refine Finset.dvd_sum (fun x₀ hx₀ => ?_)
    have h42 := (dichotomy_42_a6 hA hV hy₁ hy₂ hyne hx₀).2.2
    have heq : (A.erase x₀).filter (fun z => u (R2 {x₀, z}) = -8) =
        (A.erase x₀).filter (fun z => u (insert y₁ (insert y₂ ((A.erase x₀).erase z))) = -8) := by
      refine filter_congr (fun z _ => ?_)
      simp only [R2, sdiff_pair_eq_erase]
    rw [heq]
    rcases h42 with h0 | h3
    · rw [h0]; exact dvd_zero 3
    · rw [h3]
  have hM0 : Pneg.card = 0 := by
    rcases hM_cases with h0 | h7
    · exact h0
    · rw [h7] at h3div; omega
  rcases h42_vals e he with ⟨hu, _⟩ | h0
  · exfalso
    have : 0 < Pneg.card := card_pos.mpr ⟨e, mem_filter.mpr ⟨he, hu⟩⟩
    omega
  · exact h0

/-- Any 6-set R with |R ∩ A| = 4 has u R = 0 ∧ v R = 0. -/
lemma uv_42_of_card_eq_zero_a6 {A : Finset (Fin 12)} {u v : Finset (Fin 12) → ℤ}
    (hA : A.card = 6) (hV : Valid 6 A u v) {R : Finset (Fin 12)}
    (hR : R.card = 6) (hRA : (R ∩ A).card = 4) : u R = 0 ∧ v R = 0 := by
  have hRAc : (R ∩ Aᶜ).card = 2 := by have := card_inter_compl A R; omega
  obtain ⟨y₁, y₂, hyne, hy⟩ := card_eq_two.mp hRAc
  have hy₁R : y₁ ∈ R := (mem_inter.mp (hy ▸ mem_insert_self y₁ {y₂})).1
  have hy₁nA : y₁ ∉ A := mem_compl.mp (mem_inter.mp (hy ▸ mem_insert_self y₁ {y₂})).2
  have hy₂R : y₂ ∈ R := (mem_inter.mp (hy ▸ mem_insert_of_mem (mem_singleton_self y₂))).1
  have hy₂nA : y₂ ∉ A := mem_compl.mp (mem_inter.mp (hy ▸ mem_insert_of_mem (mem_singleton_self y₂))).2
  set e := A \ (R ∩ A)
  have he : e ∈ A.powersetCard 2 :=
    mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset inter_subset_right, hA, hRA]⟩
  have hReq : R = insert y₁ (insert y₂ (A \ e)) := by
    rw [show A \ e = R ∩ A from Finset.sdiff_sdiff_eq_self inter_subset_right]
    ext w; simp only [mem_insert, mem_inter]
    constructor
    · intro hwR
      by_cases hwA : w ∈ A
      · exact Or.inr (Or.inr ⟨hwR, hwA⟩)
      · have : w ∈ R ∩ Aᶜ := mem_inter.mpr ⟨hwR, mem_compl.mpr hwA⟩
        rw [hy, mem_insert, mem_singleton] at this
        rcases this with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
    · rintro (rfl | rfl | ⟨hwR, _⟩) <;> assumption
  rw [hReq]
  exact uv_42_eq_zero_a6 hA hV hy₁nA hy₂nA hyne he

/-- For every (3, 3)-set T at a = 6, u T ≤ 0 (proved on X₇ = insert x T with x ∈ A \ T). -/
lemma uv_33_u_le_zero_a6 {A : Finset (Fin 12)} {u v : Finset (Fin 12) → ℤ}
    (hA : A.card = 6) (hV : Valid 6 A u v) {T : Finset (Fin 12)}
    (hT : T.card = 6) (hTA : (T ∩ A).card = 3) : u T ≤ 0 := by
  have hdiff : (A \ (T ∩ A)).card = 3 := by
    rw [card_sdiff_of_subset inter_subset_right, hA, hTA]
  have hne : (A \ (T ∩ A)).Nonempty := card_pos.mp (by omega)
  obtain ⟨x, hx⟩ := hne
  have hxA : x ∈ A := (mem_sdiff.mp hx).1
  have hxnT : x ∉ T := fun h => (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨h, hxA⟩)
  set X := insert x T
  have hXcard : X.card = 7 := by rw [card_insert_of_notMem hxnT, hT]
  have hXA : X ∩ A = insert x (T ∩ A) := by
    ext w; simp only [X, mem_inter, mem_insert]
    constructor
    · rintro ⟨rfl | hwT, hwA⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hwT, hwA⟩
    · rintro (rfl | ⟨hwT, hwA⟩)
      · exact ⟨Or.inl rfl, hxA⟩
      · exact ⟨Or.inr hwT, hwA⟩
  have hxnTA : x ∉ T ∩ A := fun h => hxnT (mem_inter.mp h).1
  have hXAcard : (X ∩ A).card = 4 := by rw [hXA, card_insert_of_notMem hxnTA, hTA]
  have hXAccard : (X ∩ Aᶜ).card = 3 := by have := card_inter_compl A X; omega
  have hXsplit : X = (X ∩ A) ∪ (X ∩ Aᶜ) := by
    ext w; simp only [mem_union, mem_inter, mem_compl]; tauto
  have hXdisj : Disjoint (X ∩ A) (X ∩ Aᶜ) := by
    rw [disjoint_left]; intro w h1 h2
    exact (mem_compl.mp (mem_inter.mp h2).2) (mem_inter.mp h1).2
  have hAc_zero : ∀ z ∈ X ∩ Aᶜ, u (X.erase z) = 0 ∧ v (X.erase z) = 0 := by
    intro z hz
    have hzX : z ∈ X := (mem_inter.mp hz).1
    have hznA : z ∉ A := mem_compl.mp (mem_inter.mp hz).2
    have hc : (X.erase z).card = 6 := by rw [card_erase_of_mem hzX, hXcard]
    have hinter : (X.erase z) ∩ A = X ∩ A := by
      ext w; simp only [mem_inter, mem_erase]
      constructor
      · rintro ⟨⟨_, hwX⟩, hwA⟩; exact ⟨hwX, hwA⟩
      · rintro ⟨hwX, hwA⟩; exact ⟨⟨fun h => hznA (h ▸ hwA), hwX⟩, hwA⟩
    exact uv_42_of_card_eq_zero_a6 hA hV hc (by rw [hinter, hXAcard])
  have hA_vals : ∀ z ∈ X ∩ A,
      (u (X.erase z) = -6 ∧ v (X.erase z) = 24) ∨
      (u (X.erase z) = -4 ∧ v (X.erase z) = 8) ∨
      (u (X.erase z) = 0 ∧ v (X.erase z) = 0) ∨
      (u (X.erase z) = 8 ∧ v (X.erase z) = -4) ∨
      (u (X.erase z) = 24 ∧ v (X.erase z) = -6) := by
    intro z hz
    have hzX : z ∈ X := (mem_inter.mp hz).1
    have hzA : z ∈ A := (mem_inter.mp hz).2
    have hc : (X.erase z).card = 6 := by rw [card_erase_of_mem hzX, hXcard]
    have hinter : (X.erase z) ∩ A = (X ∩ A).erase z := by
      ext w; simp only [mem_inter, mem_erase]; tauto
    have hca : ((X.erase z) ∩ A).card = 3 := by
      rw [hinter, card_erase_of_mem (mem_inter.mpr ⟨hzX, hzA⟩), hXAcard]
    exact uv_33_values hV hc hca
  have hsum_u : ∑ R ∈ X.powersetCard 6, u R = ∑ z ∈ X ∩ A, u (X.erase z) := by
    rw [sum_powersetCard_six_of_card_seven X hXcard u]
    have h0 : ∑ z ∈ X ∩ Aᶜ, u (X.erase z) = 0 := sum_eq_zero (fun z hz => (hAc_zero z hz).1)
    have hu := sum_union hXdisj (f := fun z => u (X.erase z))
    rw [← hXsplit, h0, add_zero] at hu
    exact hu
  have hsum_v : ∑ R ∈ X.powersetCard 6, v R = ∑ z ∈ X ∩ A, v (X.erase z) := by
    rw [sum_powersetCard_six_of_card_seven X hXcard v]
    have h0 : ∑ z ∈ X ∩ Aᶜ, v (X.erase z) = 0 := sum_eq_zero (fun z hz => (hAc_zero z hz).2)
    have hv := sum_union hXdisj (f := fun z => v (X.erase z))
    rw [← hXsplit, h0, add_zero] at hv
    exact hv
  set S := X ∩ A
  set n1 := (S.filter (fun z => u (X.erase z) = -6)).card
  set n2 := (S.filter (fun z => u (X.erase z) = -4)).card
  set n4 := (S.filter (fun z => u (X.erase z) = 8)).card
  set n5 := (S.filter (fun z => u (X.erase z) = 24)).card
  have hu_eq : ∑ z ∈ S, u (X.erase z) =
      -6 * (n1 : ℤ) - 4 * (n2 : ℤ) + 8 * (n4 : ℤ) + 24 * (n5 : ℤ) := by
    have hpt : ∀ z ∈ S, u (X.erase z) =
        (if u (X.erase z) = -6 then (-6 : ℤ) else 0) +
        (if u (X.erase z) = -4 then (-4 : ℤ) else 0) +
        (if u (X.erase z) = 8 then (8 : ℤ) else 0) +
        (if u (X.erase z) = 24 then (24 : ℤ) else 0) := by
      intro z hz
      rcases hA_vals z hz with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
    rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib, sum_add_distrib]
    simp only [sum_ite, sum_const, nsmul_eq_mul, n1, n2, n4, n5]
    ring
  have hv_eq : ∑ z ∈ S, v (X.erase z) =
      24 * (n1 : ℤ) + 8 * (n2 : ℤ) - 4 * (n4 : ℤ) - 6 * (n5 : ℤ) := by
    have hpt : ∀ z ∈ S, v (X.erase z) =
        (if u (X.erase z) = -6 then (24 : ℤ) else 0) +
        (if u (X.erase z) = -4 then (8 : ℤ) else 0) +
        (if u (X.erase z) = 8 then (-4 : ℤ) else 0) +
        (if u (X.erase z) = 24 then (-6 : ℤ) else 0) := by
      intro z hz
      rcases hA_vals z hz with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [hu, hv]
    rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib, sum_add_distrib]
    simp only [sum_ite, sum_const, nsmul_eq_mul, n1, n2, n4, n5]
    ring
  have hsum_le : n1 + n2 + n4 + n5 ≤ 4 := by
    have hle : ∑ z ∈ S, ((if u (X.erase z) = -6 then 1 else 0) +
        (if u (X.erase z) = -4 then 1 else 0) +
        (if u (X.erase z) = 8 then 1 else 0) +
        (if u (X.erase z) = 24 then 1 else 0)) ≤ ∑ _z ∈ S, 1 := by
      refine sum_le_sum (fun z hz => ?_)
      rcases hA_vals z hz with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
    simp only [sum_add_distrib, ← card_filter, sum_const, smul_eq_mul, mul_one, hXAcard] at hle
    exact hle
  have hFX : F 6 A u X = 16 - 6 * (n1 : ℤ) - 4 * (n2 : ℤ) + 8 * (n4 : ℤ) + 24 * (n5 : ℤ) := by
    rw [F, hXAcard, hsum_u, hu_eq]; norm_num; ring
  have hGX : G 6 A v X = 8 + 24 * (n1 : ℤ) + 8 * (n2 : ℤ) - 4 * (n4 : ℤ) - 6 * (n5 : ℤ) := by
    rw [G, hXAccard, hsum_v, hv_eq]; norm_num; ring
  obtain ⟨hFgt1, hGgt1⟩ := FG_ne_one_of_pos_inter hV (X := X) (by rw [hXAcard]; omega) (by rw [hXAccard]; omega)
  have hmul := (hV X).2.2.1
  rw [hXcard] at hmul
  have hfg := mul_eq_128_gt_one hFgt1 hGgt1 (by norm_num at hmul; exact hmul)
  rw [hFX, hGX] at hfg
  have hkill : n4 = 0 ∧ n5 = 0 := arith_33_a6 hsum_le hfg
  have hxS : x ∈ S := mem_inter.mpr ⟨mem_insert_self x T, hxA⟩
  have hXer : X.erase x = T := erase_insert hxnT
  rcases hA_vals x hxS with ⟨hu, _⟩ | ⟨hu, _⟩ | ⟨hu, _⟩ | ⟨hu, _⟩ | ⟨hu, _⟩
  · rw [hXer] at hu; omega
  · rw [hXer] at hu; omega
  · rw [hXer] at hu; omega
  · exfalso; have : 0 < n4 := card_pos.mpr ⟨x, mem_filter.mpr ⟨hxS, hu⟩⟩; omega
  · exfalso; have : 0 < n5 := card_pos.mpr ⟨x, mem_filter.mpr ⟨hxS, hu⟩⟩; omega

/-- All (3, 3)-sets at a = 6 have u = 0 and v = 0 (by uv_33_u_le_zero_a6 and valid_symm). -/
theorem uv_33_eq_zero_a6 {A : Finset (Fin 12)} {u v : Finset (Fin 12) → ℤ}
    (hA : A.card = 6) (hV : Valid 6 A u v) {T : Finset (Fin 12)}
    (hT : T.card = 6) (hTA : (T ∩ A).card = 3) : u T = 0 ∧ v T = 0 := by
  have hu_le : u T ≤ 0 := uv_33_u_le_zero_a6 hA hV hT hTA
  have hTAc : (T ∩ Aᶜ).card = 3 := by have := card_inter_compl A T; omega
  have hv_le : v T ≤ 0 := uv_33_u_le_zero_a6 (card_Ac6 hA) (valid_symm hV) hT hTAc
  rcases uv_33_values hV hT hTA with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    omega

/-- Complete rigidity at a = 6: every 6-set T ⊆ Fin 12 has u T = 0 ∧ v T = 0. -/
theorem all_zero_of_a_eq_six {A : Finset (Fin 12)} {u v : Finset (Fin 12) → ℤ}
    (hA : A.card = 6) (hV : Valid 6 A u v) {T : Finset (Fin 12)} (hT : T.card = 6) :
    u T = 0 ∧ v T = 0 := by
  have hle : (T ∩ A).card ≤ 6 := by
    calc (T ∩ A).card ≤ T.card := card_le_card inter_subset_left
    _ = 6 := hT
  have hsum : (T ∩ A).card + (T ∩ Aᶜ).card = 6 := by
    rw [card_inter_compl, hT]
  have hAc6 : Aᶜ.card = 6 := card_Ac6 hA
  have hV' : Valid 6 Aᶜ v u := valid_symm hV
  interval_cases hk : (T ∩ A).card
  · -- k = 0: T = Aᶜ
    have hsub : T ⊆ Aᶜ := by
      intro x hxT
      rw [mem_compl]
      intro hxA
      have : 0 < (T ∩ A).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨hxT, hxA⟩⟩
      omega
    have hTeq : T = Aᶜ := eq_of_subset_of_card_le hsub (by omega)
    rw [hTeq]; exact u_v_Ac_eq_zero hA hV
  · -- k = 1: (1, 5)-set, symmetric to (5, 1)-set
    have hTAc : (T ∩ Aᶜ).card = 5 := by omega
    obtain ⟨x, hx⟩ := card_eq_one.mp hk
    have hxT : x ∈ T := (mem_inter.mp (hx ▸ mem_singleton_self x)).1
    have hxA : x ∈ A := (mem_inter.mp (hx ▸ mem_singleton_self x)).2
    have hxnAc : x ∉ Aᶜ := by simpa using hxA
    have hdiff : (Aᶜ \ (T ∩ Aᶜ)).card = 1 := by
      rw [card_sdiff_of_subset inter_subset_right, hAc6, hTAc]
    obtain ⟨y, hy⟩ := card_eq_one.mp hdiff
    have hyAc : y ∈ Aᶜ := (mem_sdiff.mp (hy ▸ mem_singleton_self y)).1
    have hynTAc : y ∉ T ∩ Aᶜ := (mem_sdiff.mp (hy ▸ mem_singleton_self y)).2
    have hTeq : T = insert x (Aᶜ.erase y) := by
      ext w; simp only [mem_insert, mem_erase]
      constructor
      · intro hwT
        by_cases hwA : w ∈ A
        · left
          have : w ∈ T ∩ A := mem_inter.mpr ⟨hwT, hwA⟩
          rw [hx, mem_singleton] at this; exact this
        · right
          have hwAc : w ∈ Aᶜ := mem_compl.mpr hwA
          exact ⟨fun h => hynTAc (h ▸ mem_inter.mpr ⟨hwT, hwAc⟩), hwAc⟩
      · rintro (rfl | ⟨hwy, hwAc⟩)
        · exact hxT
        · by_contra hwnT
          have : w ∈ Aᶜ \ (T ∩ Aᶜ) := mem_sdiff.mpr ⟨hwAc, fun h => hwnT (mem_inter.mp h).1⟩
          rw [hy, mem_singleton] at this; exact hwy this
    rw [hTeq]
    have h := uv_51_eq_zero_a6 hAc6 hV' hxnAc hyAc
    exact ⟨h.2, h.1⟩
  · -- k = 2: (2, 4)-set, symmetric to (4, 2)-set
    have hTAc : (T ∩ Aᶜ).card = 4 := by omega
    have h := uv_42_of_card_eq_zero_a6 hAc6 hV' hT hTAc
    exact ⟨h.2, h.1⟩
  · -- k = 3: (3, 3)-set
    exact uv_33_eq_zero_a6 hA hV hT hk
  · -- k = 4: (4, 2)-set
    exact uv_42_of_card_eq_zero_a6 hA hV hT hk
  · -- k = 5: (5, 1)-set
    have hTAc : (T ∩ Aᶜ).card = 1 := by omega
    obtain ⟨y, hy⟩ := card_eq_one.mp hTAc
    have hyT : y ∈ T := (mem_inter.mp (hy ▸ mem_singleton_self y)).1
    have hynA : y ∉ A := mem_compl.mp (mem_inter.mp (hy ▸ mem_singleton_self y)).2
    have hdiff : (A \ (T ∩ A)).card = 1 := by rw [card_sdiff_of_subset inter_subset_right, hA, hk]
    obtain ⟨x, hx⟩ := card_eq_one.mp hdiff
    have hxA : x ∈ A := (mem_sdiff.mp (hx ▸ mem_singleton_self x)).1
    have hxnTA : x ∉ T ∩ A := (mem_sdiff.mp (hx ▸ mem_singleton_self x)).2
    have hTeq : T = insert y (A.erase x) := by
      ext w; simp only [mem_insert, mem_erase]
      constructor
      · intro hwT
        by_cases hwA : w ∈ A
        · right; exact ⟨fun h => hxnTA (h ▸ mem_inter.mpr ⟨hwT, hwA⟩), hwA⟩
        · left
          have : w ∈ T ∩ Aᶜ := mem_inter.mpr ⟨hwT, mem_compl.mpr hwA⟩
          rw [hy, mem_singleton] at this; exact this
      · rintro (rfl | ⟨hwx, hwA⟩)
        · exact hyT
        · by_contra hwnT
          have : w ∈ A \ (T ∩ A) := mem_sdiff.mpr ⟨hwA, fun h => hwnT (mem_inter.mp h).1⟩
          rw [hx, mem_singleton] at this; exact hwx this
    rw [hTeq]
    exact uv_51_eq_zero_a6 hA hV hynA hxA
  · -- k = 6: T = A
    have hsub : T ⊆ A := by
      intro x hxT
      by_contra hxnA
      have : 0 < (T ∩ Aᶜ).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨hxT, mem_compl.mpr hxnA⟩⟩
      omega
    have hTeq : T = A := eq_of_subset_of_card_le hsub (by omega)
    rw [hTeq]; exact u_v_A_eq_zero hA hV

/-- Complete proof of pnp row d3cc2a9dd8f7 for a = 6. -/
theorem no_neg_u_of_a_eq_six (A : Finset (Fin 12)) (u v : Finset (Fin 12) → ℤ)
    (hA : A.card = 6) (hV : Valid 6 A u v) :
    ∀ T : Finset (Fin 12), T.card = 6 → ¬ T ⊆ A → u T < 0 → False := by
  intro T hT _ hneg
  have h := (all_zero_of_a_eq_six hA hV hT).1
  omega

end BalancedPolySix
