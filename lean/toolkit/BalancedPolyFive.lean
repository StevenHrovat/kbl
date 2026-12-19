import Mathlib

/-!
# Balanced multilinear factor rigidity at a = 5 (toward d3cc2a9dd8f7)

Toolkit brick 2jf extending bricks 2jd (a = 3) and 2je (a = 4) for pnp row
d3cc2a9dd8f7 (piece 4 of 4 of certified cut 584ac8c5435e, L2 t0 30p, defs none).

Given A : Finset (Fin 10) with A.card = 5 and u v : Finset (Fin 10) → ℤ
satisfying Valid 5 A u v:
- dichotomy_41_a5: for every y ∈ Aᶜ, the five (4, 1)-sets insert y (A.erase x)
  either all have (u, v) = (0, 0) or exactly three have (-8, 2) and two have (0, 0),
  proved via the linear invariant F + 4 * G on the 6-set insert y A.
- dichotomy_32_a5: for every x₀ ∈ A and distinct y₁, y₂ ∈ Aᶜ, the linear invariant
  F + 4 * G = 32 + 12 * n₁ + 42 * n₂ on the 6-set (A.erase x₀) ∪ {y₁, y₂} rules out
  (u, v) = (-6, 12), forces p = c (count of (+8, -2) equals indicator sum c), and
  forces n₁ ∈ {0, 3} (count of (-4, 4)).
- uv_41_eq_zero_a5: double-counting p = c over A gives 2 * |P₊| = |S_{y₁}| + |S_{y₂}|,
  forcing all |S_y| to have the same parity; if all |S_y| = 3 then |P₊| = 3 and the
  7-set X₇ = A ∪ {y₁, y₂} has F = 8 - 4 * M and G = 10 + 4 * M, contradicting F * G = 128.
- uv_32_eq_zero_a5: with all (4, 1)-sets zero, |P₊| = 0, so X₇ has F = 32 - 4 * M and
  G = 4 + 4 * M, forcing M ∈ {0, 7}; double-counting n₁ ∈ {0, 3} over A forces 3 ∣ 2 * M,
  ruling out M = 7 and forcing all (3, 2)-sets to be zero.
- all_zero_of_a_eq_five & no_neg_u_of_a_eq_five: by valid_symm (swapping A and Aᶜ),
  all 5-sets T ⊆ Fin 10 have u T = 0 ∧ v T = 0, settling d3cc2a9dd8f7 at a = 5.

Break attempt: the same F + 2^(a-3) * G cancellation works for all 4 ≤ a ≤ 8 (giving
u = v = 0 on (a-1, 1) and (a-2, 2) sets), and breaks locally at a = 9 (2je). Extending
past a = 8 (and handling higher k for a ≥ 6) stays open.
Created with AI assistance.
-/

namespace BalancedPolyFive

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

lemma card_Ac5 {A : Finset (Fin 10)} (hA : A.card = 5) : Aᶜ.card = 5 :=
  card_Ac (a := 5) hA

lemma powersetCard_self_eq {a : ℕ} (R : Finset (Fin (2 * a))) (hR : R.card = a) :
    R.powersetCard a = {R} := by
  ext S
  simp only [mem_powersetCard, mem_singleton]
  exact ⟨fun ⟨hSR, hSc⟩ => eq_of_subset_of_card_le hSR (by omega),
    fun h => by subst h; exact ⟨Subset.rfl, hR⟩⟩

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
  rw [hG, mul_one, F_of_card_eq A u A hA, inter_self, hA] at hmul
  have hAAc : A ∩ Aᶜ = ∅ := by ext x; simp
  rw [G_of_card_eq A v A hA, hAAc, card_empty, pow_zero] at hG
  exact ⟨by linarith, by linarith⟩

lemma u_v_Ac_eq_zero {a : ℕ} {A : Finset (Fin (2 * a))} {u v : Finset (Fin (2 * a)) → ℤ}
    (hA : A.card = a) (hV : Valid a A u v) : u Aᶜ = 0 ∧ v Aᶜ = 0 := by
  have h := u_v_A_eq_zero (card_Ac hA) (valid_symm hV)
  exact ⟨h.2, h.1⟩

lemma card_inter_compl {α : Type*} [Fintype α] [DecidableEq α] (A R : Finset α) :
    (R ∩ A).card + (R ∩ Aᶜ).card = R.card := by
  have hd : Disjoint (R ∩ A) (R ∩ Aᶜ) := by
    rw [disjoint_left]
    intro x h1 h2
    exact (mem_compl.mp (mem_inter.mp h2).2) (mem_inter.mp h1).2
  have hu : (R ∩ A) ∪ (R ∩ Aᶜ) = R := by
    ext x; simp only [mem_union, mem_inter, mem_compl]; tauto
  rw [← card_union_of_disjoint hd, hu]

private lemma mul_eq_32_gt_one {f g : ℤ} (hf : 1 < f) (hg : 1 < g) (hfg : f * g = 32) :
    (f = 2 ∧ g = 16) ∨ (f = 4 ∧ g = 8) ∨ (f = 8 ∧ g = 4) ∨ (f = 16 ∧ g = 2) := by
  have hf_le : f ≤ 16 := by nlinarith
  interval_cases f <;> omega

private lemma mul_eq_64_gt_one {f g : ℤ} (hf : 1 < f) (hg : 1 < g) (hfg : f * g = 64) :
    (f = 2 ∧ g = 32) ∨ (f = 4 ∧ g = 16) ∨ (f = 8 ∧ g = 8) ∨
      (f = 16 ∧ g = 4) ∨ (f = 32 ∧ g = 2) := by
  have hf_le : f ≤ 32 := by nlinarith
  interval_cases f <;> omega

lemma uv_41_values {A : Finset (Fin 10)} {u v : Finset (Fin 10) → ℤ}
    (hV : Valid 5 A u v) {R : Finset (Fin 10)} (hR : R.card = 5) (hRA : (R ∩ A).card = 4) :
    (u R = -14 ∧ v R = 14) ∨ (u R = -12 ∧ v R = 6) ∨
      (u R = -8 ∧ v R = 2) ∨ (u R = 0 ∧ v R = 0) := by
  have hRAc : (R ∩ Aᶜ).card = 1 := by have := card_inter_compl A R; omega
  obtain ⟨hFpos, hGpos, hmul, hF1, hG1⟩ := hV R
  have hFne1 : F 5 A u R ≠ 1 := by
    intro h
    have hsub : R ⊆ Aᶜ := hF1.mp h
    have : R ∩ A = ∅ := by
      ext x; simp only [mem_inter, notMem_empty, iff_false, not_and]
      intro hxR hxA; exact (mem_compl.mp (hsub hxR)) hxA
    rw [this, card_empty] at hRA; omega
  have hGne1 : G 5 A v R ≠ 1 := by
    intro h
    have hsub : R ⊆ A := hG1.mp h
    have : R ∩ Aᶜ = ∅ := by
      ext x; simp only [mem_inter, notMem_empty, iff_false, not_and]
      intro hxR hxAc; exact (mem_compl.mp hxAc) (hsub hxR)
    rw [this, card_empty] at hRAc; omega
  rw [hR] at hmul
  have hfg := mul_eq_32_gt_one (f := F 5 A u R) (g := G 5 A v R) (by omega) (by omega) (by norm_num at hmul; exact hmul)
  rw [F_of_card_eq (a := 5) A u R hR, hRA] at hfg
  rw [G_of_card_eq (a := 5) A v R hR, hRAc] at hfg
  norm_num at hfg
  rcases hfg with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; exact ⟨by linarith, by linarith⟩
  · right; left; exact ⟨by linarith, by linarith⟩
  · right; right; left; exact ⟨by linarith, by linarith⟩
  · right; right; right; exact ⟨by linarith, by linarith⟩

lemma uv_32_values {A : Finset (Fin 10)} {u v : Finset (Fin 10) → ℤ}
    (hV : Valid 5 A u v) {R : Finset (Fin 10)} (hR : R.card = 5) (hRA : (R ∩ A).card = 3) :
    (u R = -6 ∧ v R = 12) ∨ (u R = -4 ∧ v R = 4) ∨
      (u R = 0 ∧ v R = 0) ∨ (u R = 8 ∧ v R = -2) := by
  have hRAc : (R ∩ Aᶜ).card = 2 := by have := card_inter_compl A R; omega
  obtain ⟨hFpos, hGpos, hmul, hF1, hG1⟩ := hV R
  have hFne1 : F 5 A u R ≠ 1 := by
    intro h
    have hsub : R ⊆ Aᶜ := hF1.mp h
    have : R ∩ A = ∅ := by
      ext x; simp only [mem_inter, notMem_empty, iff_false, not_and]
      intro hxR hxA; exact (mem_compl.mp (hsub hxR)) hxA
    rw [this, card_empty] at hRA; omega
  have hGne1 : G 5 A v R ≠ 1 := by
    intro h
    have hsub : R ⊆ A := hG1.mp h
    have : R ∩ Aᶜ = ∅ := by
      ext x; simp only [mem_inter, notMem_empty, iff_false, not_and]
      intro hxR hxAc; exact (mem_compl.mp hxAc) (hsub hxR)
    rw [this, card_empty] at hRAc; omega
  rw [hR] at hmul
  have hfg := mul_eq_32_gt_one (f := F 5 A u R) (g := G 5 A v R) (by omega) (by omega) (by norm_num at hmul; exact hmul)
  rw [F_of_card_eq (a := 5) A u R hR, hRA] at hfg
  rw [G_of_card_eq (a := 5) A v R hR, hRAc] at hfg
  norm_num at hfg
  rcases hfg with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; exact ⟨by linarith, by linarith⟩
  · right; left; exact ⟨by linarith, by linarith⟩
  · right; right; left; exact ⟨by linarith, by linarith⟩
  · right; right; right; exact ⟨by linarith, by linarith⟩

lemma powersetCard_five_of_card_six {α : Type*} [DecidableEq α] (X : Finset α) (hX : X.card = 6) :
    X.powersetCard 5 = X.image (fun z => X.erase z) := by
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

lemma sum_powersetCard_five_of_card_six {α : Type*} [DecidableEq α] (X : Finset α)
    (hX : X.card = 6) (f : Finset α → ℤ) :
    ∑ R ∈ X.powersetCard 5, f R = ∑ z ∈ X, f (X.erase z) := by
  rw [powersetCard_five_of_card_six X hX, sum_image]
  intro a ha b hb hab
  dsimp only at hab
  by_contra hne
  have ha' : a ∈ X.erase b := mem_erase.mpr ⟨hne, ha⟩
  rw [← hab] at ha'
  exact (mem_erase.mp ha').1 rfl

lemma card_swap_a5 {A : Finset (Fin 10)} (hA : A.card = 5) {y : Fin 10} (hy : y ∉ A)
    {x : Fin 10} (hx : x ∈ A) :
    (insert y (A.erase x)).card = 5 ∧ ((insert y (A.erase x)) ∩ A).card = 4 := by
  have hy' : y ∉ A.erase x := fun h => hy (mem_of_mem_erase h)
  have hc : (insert y (A.erase x)).card = 5 := by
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

/-- Dichotomy for (4, 1)-sets at a = 5 via the invariant F + 4 * G on insert y A. -/
theorem dichotomy_41_a5 {A : Finset (Fin 10)} {u v : Finset (Fin 10) → ℤ}
    (hA : A.card = 5) (hV : Valid 5 A u v) {y : Fin 10} (hy : y ∉ A) :
    (∀ x ∈ A, (u (insert y (A.erase x)) = 0 ∧ v (insert y (A.erase x)) = 0) ∨
              (u (insert y (A.erase x)) = -8 ∧ v (insert y (A.erase x)) = 2)) ∧
    ((A.filter (fun x => u (insert y (A.erase x)) = -8)).card = 0 ∨
     (A.filter (fun x => u (insert y (A.erase x)) = -8)).card = 3) := by
  set X := insert y A
  have hXcard : X.card = 6 := by rw [card_insert_of_notMem hy, hA]
  have hXA : X ∩ A = A := by
    ext w; simp only [X, mem_inter, mem_insert]; tauto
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
  have hF_sum : ∑ R ∈ X.powersetCard 5, u R = ∑ x ∈ A, u (insert y (A.erase x)) := by
    rw [sum_powersetCard_five_of_card_six X hXcard u, sum_insert hy, hX_erase_y,
      (u_v_A_eq_zero hA hV).1, zero_add]
    exact sum_congr rfl (fun x hx => by rw [hX_erase_x x hx])
  have hG_sum : ∑ R ∈ X.powersetCard 5, v R = ∑ x ∈ A, v (insert y (A.erase x)) := by
    rw [sum_powersetCard_five_of_card_six X hXcard v, sum_insert hy, hX_erase_y,
      (u_v_A_eq_zero hA hV).2, zero_add]
    exact sum_congr rfl (fun x hx => by rw [hX_erase_x x hx])
  set n1 := (A.filter (fun x => u (insert y (A.erase x)) = -8)).card
  set n2 := (A.filter (fun x => u (insert y (A.erase x)) = -12)).card
  set n3 := (A.filter (fun x => u (insert y (A.erase x)) = -14)).card
  have hvals : ∀ x ∈ A,
      (u (insert y (A.erase x)) = -14 ∧ v (insert y (A.erase x)) = 14) ∨
      (u (insert y (A.erase x)) = -12 ∧ v (insert y (A.erase x)) = 6) ∨
      (u (insert y (A.erase x)) = -8 ∧ v (insert y (A.erase x)) = 2) ∨
      (u (insert y (A.erase x)) = 0 ∧ v (insert y (A.erase x)) = 0) := by
    intro x hx
    obtain ⟨hc, hca⟩ := card_swap_a5 hA hy hx
    exact uv_41_values hV hc hca
  have hu_eq : ∑ x ∈ A, u (insert y (A.erase x)) =
      -8 * (n1 : ℤ) - 12 * (n2 : ℤ) - 14 * (n3 : ℤ) := by
    have hpt : ∀ x ∈ A, u (insert y (A.erase x)) =
        (if u (insert y (A.erase x)) = -8 then (-8 : ℤ) else 0) +
        (if u (insert y (A.erase x)) = -12 then (-12 : ℤ) else 0) +
        (if u (insert y (A.erase x)) = -14 then (-14 : ℤ) else 0) := by
      intro x hx
      rcases hvals x hx with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
    rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib]
    simp only [sum_ite, sum_const, nsmul_eq_mul, n1, n2, n3]
    ring
  have hv_eq : ∑ x ∈ A, v (insert y (A.erase x)) =
      2 * (n1 : ℤ) + 6 * (n2 : ℤ) + 14 * (n3 : ℤ) := by
    have hpt : ∀ x ∈ A, v (insert y (A.erase x)) =
        (if u (insert y (A.erase x)) = -8 then (2 : ℤ) else 0) +
        (if u (insert y (A.erase x)) = -12 then (6 : ℤ) else 0) +
        (if u (insert y (A.erase x)) = -14 then (14 : ℤ) else 0) := by
      intro x hx
      rcases hvals x hx with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [hu, hv]
    rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib]
    simp only [sum_ite, sum_const, nsmul_eq_mul, n1, n2, n3]
    ring
  have hcnt : n1 + n2 + n3 ≤ 5 := by
    have hdisj12 : Disjoint
        (A.filter (fun x => u (insert y (A.erase x)) = -8))
        (A.filter (fun x => u (insert y (A.erase x)) = -12)) := by
      rw [disjoint_filter]; intro x _ h1 h2; omega
    have hdisj123 : Disjoint
        ((A.filter (fun x => u (insert y (A.erase x)) = -8)) ∪
          (A.filter (fun x => u (insert y (A.erase x)) = -12)))
        (A.filter (fun x => u (insert y (A.erase x)) = -14)) := by
      rw [disjoint_left]; intro x hx1 hx2
      simp only [mem_union, mem_filter] at hx1 hx2
      rcases hx1 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    have hsub : ((A.filter (fun x => u (insert y (A.erase x)) = -8)) ∪
          (A.filter (fun x => u (insert y (A.erase x)) = -12))) ∪
          (A.filter (fun x => u (insert y (A.erase x)) = -14)) ⊆ A := by
      intro x hx; simp only [mem_union, mem_filter] at hx; tauto
    have := card_le_card hsub
    rw [card_union_of_disjoint hdisj123, card_union_of_disjoint hdisj12, hA] at this
    exact this
  obtain ⟨hFpos, hGpos, hmul, hF1, hG1⟩ := hV X
  have hFne1 : F 5 A u X ≠ 1 := by
    intro h
    have hsub : X ⊆ Aᶜ := hF1.mp h
    have hne : A.Nonempty := card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := hne
    exact (mem_compl.mp (hsub (mem_insert_of_mem hx))) hx
  have hGne1 : G 5 A v X ≠ 1 := by
    intro h
    have hsub : X ⊆ A := hG1.mp h
    exact hy (hsub (mem_insert_self y A))
  rw [hXcard] at hmul
  have hfg := mul_eq_64_gt_one (f := F 5 A u X) (g := G 5 A v X) (by omega) (by omega) (by norm_num at hmul; exact hmul)
  have hFX : F 5 A u X = 32 - 8 * (n1 : ℤ) - 12 * (n2 : ℤ) - 14 * (n3 : ℤ) := by
    simp only [F, hXA, hA, hF_sum, hu_eq]; norm_num; ring
  have hGX : G 5 A v X = 2 + 2 * (n1 : ℤ) + 6 * (n2 : ℤ) + 14 * (n3 : ℤ) := by
    simp only [G, hXAc, card_singleton, hG_sum, hv_eq]; norm_num; ring
  have hinv : F 5 A u X + 4 * G 5 A v X = 40 + 12 * (n2 : ℤ) + 42 * (n3 : ℤ) := by
    rw [hFX, hGX]; ring
  have hn23 : n2 = 0 ∧ n3 = 0 ∧ (n1 = 0 ∨ n1 = 3) := by
    rcases hfg with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  obtain ⟨hn2, hn3, hn1⟩ := hn23
  refine ⟨?_, hn1⟩
  intro x hx
  rcases hvals x hx with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exfalso
    have hmem : x ∈ A.filter (fun z => u (insert y (A.erase z)) = -14) := mem_filter.mpr ⟨hx, hu⟩
    have : 0 < n3 := card_pos.mpr ⟨x, hmem⟩
    omega
  · exfalso
    have hmem : x ∈ A.filter (fun z => u (insert y (A.erase z)) = -12) := mem_filter.mpr ⟨hx, hu⟩
    have : 0 < n2 := card_pos.mpr ⟨x, hmem⟩
    omega
  · exact Or.inr ⟨hu, hv⟩
  · exact Or.inl ⟨hu, hv⟩

lemma card_swap2_a5 {A : Finset (Fin 10)} (hA : A.card = 5)
    {y₁ y₂ : Fin 10} (hy₁ : y₁ ∉ A) (hy₂ : y₂ ∉ A) (hyne : y₁ ≠ y₂)
    {x₀ x : Fin 10} (hx₀ : x₀ ∈ A) (hx : x ∈ A.erase x₀) :
    (insert y₁ (insert y₂ ((A.erase x₀).erase x))).card = 5 ∧
    ((insert y₁ (insert y₂ ((A.erase x₀).erase x))) ∩ A).card = 3 := by
  have h1 : y₂ ∉ (A.erase x₀).erase x := fun h => hy₂ (mem_of_mem_erase (mem_of_mem_erase h))
  have h2 : y₁ ∉ insert y₂ ((A.erase x₀).erase x) := by
    simp only [mem_insert, not_or]
    exact ⟨hyne, fun h => hy₁ (mem_of_mem_erase (mem_of_mem_erase h))⟩
  have hc : (insert y₁ (insert y₂ ((A.erase x₀).erase x))).card = 5 := by
    rw [card_insert_of_notMem h2, card_insert_of_notMem h1, card_erase_of_mem hx,
      card_erase_of_mem hx₀, hA]
  have hinter : (insert y₁ (insert y₂ ((A.erase x₀).erase x))) ∩ A = (A.erase x₀).erase x := by
    ext w; simp only [mem_inter, mem_insert, mem_erase]
    constructor
    · rintro ⟨rfl | rfl | h, hwA⟩
      · exact (hy₁ hwA).elim
      · exact (hy₂ hwA).elim
      · exact h
    · rintro h
      exact ⟨Or.inr (Or.inr h), h.2.2⟩
  exact ⟨hc, by rw [hinter, card_erase_of_mem hx, card_erase_of_mem hx₀, hA]⟩

/-- Dichotomy for (3, 2)-sets at a = 5 via F + 4 * G on X = (A.erase x₀) ∪ {y₁, y₂}. -/
theorem dichotomy_32_a5 {A : Finset (Fin 10)} {u v : Finset (Fin 10) → ℤ}
    (hA : A.card = 5) (hV : Valid 5 A u v)
    {y₁ y₂ : Fin 10} (hy₁ : y₁ ∉ A) (hy₂ : y₂ ∉ A) (hyne : y₁ ≠ y₂)
    {x₀ : Fin 10} (hx₀ : x₀ ∈ A) :
    let R := fun x => insert y₁ (insert y₂ ((A.erase x₀).erase x))
    let c : ℕ := (if u (insert y₁ (A.erase x₀)) = -8 then 1 else 0) +
                 (if u (insert y₂ (A.erase x₀)) = -8 then 1 else 0)
    (∀ x ∈ A.erase x₀, (u (R x) = -4 ∧ v (R x) = 4) ∨
                        (u (R x) = 0 ∧ v (R x) = 0) ∨
                        (u (R x) = 8 ∧ v (R x) = -2)) ∧
    ((A.erase x₀).filter (fun x => u (R x) = 8)).card = c ∧
    (((A.erase x₀).filter (fun x => u (R x) = -4)).card = 0 ∨
     ((A.erase x₀).filter (fun x => u (R x) = -4)).card = 3) := by
  intro R c
  set A' := A.erase x₀
  set X := insert y₁ (insert y₂ A')
  have hy₂A' : y₂ ∉ A' := fun h => hy₂ (mem_of_mem_erase h)
  have hy₁A' : y₁ ∉ insert y₂ A' := by
    simp only [mem_insert, not_or]; exact ⟨hyne, fun h => hy₁ (mem_of_mem_erase h)⟩
  have hA'card : A'.card = 4 := by rw [card_erase_of_mem hx₀, hA]
  have hXcard : X.card = 6 := by
    rw [card_insert_of_notMem hy₁A', card_insert_of_notMem hy₂A', hA'card]
  have hXA : X ∩ A = A' := by
    ext w; simp only [X, A', mem_inter, mem_insert, mem_erase]
    constructor
    · rintro ⟨rfl | rfl | h, hwA⟩
      · exact (hy₁ hwA).elim
      · exact (hy₂ hwA).elim
      · exact h
    · rintro h; exact ⟨Or.inr (Or.inr h), h.2⟩
  have hXAc : X ∩ Aᶜ = {y₁, y₂} := by
    ext w; simp only [X, A', mem_inter, mem_insert, mem_compl, mem_erase, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | ⟨_, hwA⟩, hwnA⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hwnA hwA).elim
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hy₁⟩
      · exact ⟨Or.inr (Or.inl rfl), hy₂⟩
  have hXAc_card : (X ∩ Aᶜ).card = 2 := by rw [hXAc, card_pair hyne]
  have hX_erase_y1 : X.erase y₁ = insert y₂ A' := erase_insert hy₁A'
  have hX_erase_y2 : X.erase y₂ = insert y₁ A' := by
    ext w; simp only [X, mem_erase, mem_insert]
    constructor
    · rintro ⟨hwy2, rfl | rfl | h⟩
      · exact Or.inl rfl
      · exact (hwy2 rfl).elim
      · exact Or.inr h
    · rintro (rfl | h)
      · exact ⟨hyne, Or.inl rfl⟩
      · exact ⟨fun hw => hy₂A' (hw ▸ h), Or.inr (Or.inr h)⟩
  have hX_erase_x : ∀ x ∈ A', X.erase x = R x := by
    intro x hx
    have h1 : y₁ ≠ x := fun h => hy₁ (h ▸ mem_of_mem_erase hx)
    have h2 : y₂ ≠ x := fun h => hy₂ (h ▸ mem_of_mem_erase hx)
    ext w; simp only [X, R, A', mem_erase, mem_insert]
    constructor
    · rintro ⟨hwx, rfl | rfl | h⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨hwx, h⟩)
    · rintro (rfl | rfl | ⟨hwx, h⟩)
      · exact ⟨h1, Or.inl rfl⟩
      · exact ⟨h2, Or.inr (Or.inl rfl)⟩
      · exact ⟨hwx, Or.inr (Or.inr h)⟩
  have hsum_u : ∑ S ∈ X.powersetCard 5, u S =
      u (insert y₂ A') + u (insert y₁ A') + ∑ x ∈ A', u (R x) := by
    rw [sum_powersetCard_five_of_card_six X hXcard u, sum_insert hy₁A', sum_insert hy₂A',
      hX_erase_y1, hX_erase_y2, add_assoc]
    congr 2
    exact sum_congr rfl (fun x hx => by rw [hX_erase_x x hx])
  have hsum_v : ∑ S ∈ X.powersetCard 5, v S =
      v (insert y₂ A') + v (insert y₁ A') + ∑ x ∈ A', v (R x) := by
    rw [sum_powersetCard_five_of_card_six X hXcard v, sum_insert hy₁A', sum_insert hy₂A',
      hX_erase_y1, hX_erase_y2, add_assoc]
    congr 2
    exact sum_congr rfl (fun x hx => by rw [hX_erase_x x hx])
  have h41_1 := (dichotomy_41_a5 hA hV hy₁).1 x₀ hx₀
  have h41_2 := (dichotomy_41_a5 hA hV hy₂).1 x₀ hx₀
  have hc_u : u (insert y₂ A') + u (insert y₁ A') = -8 * (c : ℤ) := by
    simp only [c, A']
    rcases h41_1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases h41_2 with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
      simp [h1, h2]
  have hc_v : v (insert y₂ A') + v (insert y₁ A') = 2 * (c : ℤ) := by
    simp only [c, A']
    rcases h41_1 with ⟨h1, hv1⟩ | ⟨h1, hv1⟩ <;> rcases h41_2 with ⟨h2, hv2⟩ | ⟨h2, hv2⟩ <;>
      simp [h1, h2, hv1, hv2]
  have hvals : ∀ x ∈ A',
      (u (R x) = -6 ∧ v (R x) = 12) ∨ (u (R x) = -4 ∧ v (R x) = 4) ∨
      (u (R x) = 0 ∧ v (R x) = 0) ∨ (u (R x) = 8 ∧ v (R x) = -2) := by
    intro x hx
    obtain ⟨hc, hca⟩ := card_swap2_a5 hA hy₁ hy₂ hyne hx₀ hx
    exact uv_32_values hV hc hca
  set p := (A'.filter (fun x => u (R x) = 8)).card
  set n1 := (A'.filter (fun x => u (R x) = -4)).card
  set n2 := (A'.filter (fun x => u (R x) = -6)).card
  have hu_R : ∑ x ∈ A', u (R x) = 8 * (p : ℤ) - 4 * (n1 : ℤ) - 6 * (n2 : ℤ) := by
    have hpt : ∀ x ∈ A', u (R x) =
        (if u (R x) = 8 then (8 : ℤ) else 0) +
        (if u (R x) = -4 then (-4 : ℤ) else 0) +
        (if u (R x) = -6 then (-6 : ℤ) else 0) := by
      intro x hx
      rcases hvals x hx with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
    rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib]
    simp only [sum_ite, sum_const, nsmul_eq_mul, p, n1, n2]
    ring
  have hv_R : ∑ x ∈ A', v (R x) = -2 * (p : ℤ) + 4 * (n1 : ℤ) + 12 * (n2 : ℤ) := by
    have hpt : ∀ x ∈ A', v (R x) =
        (if u (R x) = 8 then (-2 : ℤ) else 0) +
        (if u (R x) = -4 then (4 : ℤ) else 0) +
        (if u (R x) = -6 then (12 : ℤ) else 0) := by
      intro x hx
      rcases hvals x hx with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [hu, hv]
    rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib]
    simp only [sum_ite, sum_const, nsmul_eq_mul, p, n1, n2]
    ring
  obtain ⟨hFpos, hGpos, hmul, hF1, hG1⟩ := hV X
  have hFne1 : F 5 A u X ≠ 1 := by
    intro h
    have hsub : X ⊆ Aᶜ := hF1.mp h
    have hne : A'.Nonempty := card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := hne
    exact (mem_compl.mp (hsub (mem_insert_of_mem (mem_insert_of_mem hx)))) (mem_of_mem_erase hx)
  have hGne1 : G 5 A v X ≠ 1 := by
    intro h
    have hsub : X ⊆ A := hG1.mp h
    exact hy₁ (hsub (mem_insert_self y₁ _))
  rw [hXcard] at hmul
  have hfg := mul_eq_64_gt_one (f := F 5 A u X) (g := G 5 A v X) (by omega) (by omega) (by norm_num at hmul; exact hmul)
  have hFX : F 5 A u X = 16 - 8 * (c : ℤ) + 8 * (p : ℤ) - 4 * (n1 : ℤ) - 6 * (n2 : ℤ) := by
    simp only [F, hXA, hA'card, hsum_u, hc_u, hu_R]; norm_num; ring
  have hGX : G 5 A v X = 4 + 2 * (c : ℤ) - 2 * (p : ℤ) + 4 * (n1 : ℤ) + 12 * (n2 : ℤ) := by
    simp only [G, hXAc_card, hsum_v, hc_v, hv_R]; norm_num; ring
  have hinv : F 5 A u X + 4 * G 5 A v X = 32 + 12 * (n1 : ℤ) + 42 * (n2 : ℤ) := by
    rw [hFX, hGX]; ring
  have hres : n2 = 0 ∧ p = c ∧ (n1 = 0 ∨ n1 = 3) := by
    rcases hfg with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  obtain ⟨hn2, hpc, hn1⟩ := hres
  refine ⟨?_, hpc, hn1⟩
  intro x hx
  rcases hvals x hx with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exfalso
    have hmem : x ∈ A'.filter (fun z => u (R z) = -6) := mem_filter.mpr ⟨hx, hu⟩
    have : 0 < n2 := card_pos.mpr ⟨x, hmem⟩
    omega
  · exact Or.inl ⟨hu, hv⟩
  · exact Or.inr (Or.inl ⟨hu, hv⟩)
  · exact Or.inr (Or.inr ⟨hu, hv⟩)

/-- Double-counting pairs in A: summing the degree of each vertex x₀ ∈ A gives 2 * |E|. -/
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
    have hnb : b ≠ x₀ := (mem_erase.mp hb).1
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

lemma sum_powersetCard_five_of_A_union_two {A : Finset (Fin 10)} (hA : A.card = 5)
    {y₁ y₂ : Fin 10} (hy₁ : y₁ ∉ A) (hy₂ : y₂ ∉ A) (hyne : y₁ ≠ y₂)
    (f : Finset (Fin 10) → ℤ) :
    ∑ R ∈ (insert y₁ (insert y₂ A)).powersetCard 5, f R =
      f A +
      ∑ x ∈ A, f (insert y₁ (A.erase x)) +
      ∑ x ∈ A, f (insert y₂ (A.erase x)) +
      ∑ e ∈ A.powersetCard 2, f (insert y₁ (insert y₂ (A \ e))) := by
  set X := insert y₁ (insert y₂ A)
  set P0 : Finset (Finset (Fin 10)) := {A}
  set P1 : Finset (Finset (Fin 10)) := A.image (fun x => insert y₁ (A.erase x))
  set P2 : Finset (Finset (Fin 10)) := A.image (fun x => insert y₂ (A.erase x))
  set P3 : Finset (Finset (Fin 10)) := (A.powersetCard 2).image (fun e => insert y₁ (insert y₂ (A \ e)))
  have hmem : ∀ R, R ∈ X.powersetCard 5 ↔ R ∈ P0 ∨ R ∈ P1 ∨ R ∈ P2 ∨ R ∈ P3 := by
    intro R
    simp only [mem_powersetCard, P0, P1, P2, P3, mem_singleton, mem_image]
    constructor
    · rintro ⟨hRX, hRc⟩
      by_cases hy1R : y₁ ∈ R <;> by_cases hy2R : y₂ ∈ R
      · right; right; right
        have hRAsub : R ∩ A ⊆ A := inter_subset_right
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
        have hRAcard : (R ∩ A).card = 3 := by
          have := congr_arg Finset.card hRsplit
          rw [hRc, card_insert_of_notMem hy1nRA, card_insert_of_notMem hy2nRA] at this
          omega
        refine ⟨A \ (R ∩ A), ⟨sdiff_subset, by rw [card_sdiff_of_subset hRAsub, hA, hRAcard]⟩, ?_⟩
        have hsdiff : A \ (A \ (R ∩ A)) = R ∩ A := Finset.sdiff_sdiff_eq_self hRAsub
        rw [hsdiff, ← hRsplit]
      · right; left
        have hRAsub : R ∩ A ⊆ A := inter_subset_right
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
        have hRAcard : (R ∩ A).card = 4 := by
          have := congr_arg Finset.card hRsplit
          rw [hRc, card_insert_of_notMem hy1nRA] at this
          omega
        have hdiff : (A \ (R ∩ A)).card = 1 := by rw [card_sdiff_of_subset hRAsub, hA, hRAcard]
        obtain ⟨x, hx⟩ := card_eq_one.mp hdiff
        have hxA : x ∈ A := (mem_sdiff.mp (hx ▸ mem_singleton_self x)).1
        have hxnRA : x ∉ R ∩ A := (mem_sdiff.mp (hx ▸ mem_singleton_self x)).2
        refine ⟨x, hxA, ?_⟩
        have hRAeq : A.erase x = R ∩ A := by
          ext w; simp only [mem_erase]
          constructor
          · rintro ⟨hwx, hwA⟩
            by_contra hwn
            have : w ∈ A \ (R ∩ A) := mem_sdiff.mpr ⟨hwA, hwn⟩
            rw [hx, mem_singleton] at this
            exact hwx this
          · intro hwRA
            exact ⟨fun h => hxnRA (h ▸ hwRA), hRAsub hwRA⟩
        rw [hRAeq, ← hRsplit]
      · right; right; left
        have hRAsub : R ∩ A ⊆ A := inter_subset_right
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
        have hRAcard : (R ∩ A).card = 4 := by
          have := congr_arg Finset.card hRsplit
          rw [hRc, card_insert_of_notMem hy2nRA] at this
          omega
        have hdiff : (A \ (R ∩ A)).card = 1 := by rw [card_sdiff_of_subset hRAsub, hA, hRAcard]
        obtain ⟨x, hx⟩ := card_eq_one.mp hdiff
        have hxA : x ∈ A := (mem_sdiff.mp (hx ▸ mem_singleton_self x)).1
        have hxnRA : x ∉ R ∩ A := (mem_sdiff.mp (hx ▸ mem_singleton_self x)).2
        refine ⟨x, hxA, ?_⟩
        have hRAeq : A.erase x = R ∩ A := by
          ext w; simp only [mem_erase]
          constructor
          · rintro ⟨hwx, hwA⟩
            by_contra hwn
            have : w ∈ A \ (R ∩ A) := mem_sdiff.mpr ⟨hwA, hwn⟩
            rw [hx, mem_singleton] at this
            exact hwx this
          · intro hwRA
            exact ⟨fun h => hxnRA (h ▸ hwRA), hRAsub hwRA⟩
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
    · rintro (rfl | ⟨x, hxA, rfl⟩ | ⟨x, hxA, rfl⟩ | ⟨e, he, rfl⟩)
      · exact ⟨fun w hw => mem_insert_of_mem (mem_insert_of_mem hw), hA⟩
      · refine ⟨?_, (card_swap_a5 hA hy₁ hxA).1⟩
        intro w hw; simp only [mem_insert, mem_erase] at hw
        rcases hw with rfl | ⟨_, hwA⟩
        · exact mem_insert_self w _
        · exact mem_insert_of_mem (mem_insert_of_mem hwA)
      · refine ⟨?_, (card_swap_a5 hA hy₂ hxA).1⟩
        intro w hw; simp only [mem_insert, mem_erase] at hw
        rcases hw with rfl | ⟨_, hwA⟩
        · exact mem_insert_of_mem (mem_insert_self w A)
        · exact mem_insert_of_mem (mem_insert_of_mem hwA)
      · obtain ⟨heA, hec⟩ := he
        have hy2n : y₂ ∉ A \ e := fun h => hy₂ (mem_sdiff.mp h).1
        have hy1n : y₁ ∉ insert y₂ (A \ e) := by
          simp only [mem_insert, not_or]
          exact ⟨hyne, fun h => hy₁ (mem_sdiff.mp h).1⟩
        refine ⟨?_, ?_⟩
        · intro w hw; simp only [mem_insert, mem_sdiff] at hw
          rcases hw with rfl | rfl | ⟨hwA, _⟩
          · exact mem_insert_self w _
          · exact mem_insert_of_mem (mem_insert_self w A)
          · exact mem_insert_of_mem (mem_insert_of_mem hwA)
        · rw [card_insert_of_notMem hy1n, card_insert_of_notMem hy2n, card_sdiff_of_subset heA, hA, hec]
  have hunion : X.powersetCard 5 = ((P0 ∪ P1) ∪ P2) ∪ P3 := by
    ext R; simp only [mem_union, hmem]; tauto
  have hP0_1 : Disjoint P0 P1 := by
    rw [disjoint_left]; intro R h0 h1
    simp only [P0, P1, mem_singleton, mem_image] at h0 h1
    obtain ⟨x, _, hR⟩ := h1
    rw [h0] at hR
    exact hy₁ (hR ▸ mem_insert_self y₁ _)
  have hP01_2 : Disjoint (P0 ∪ P1) P2 := by
    rw [disjoint_left]; intro R h01 h2
    simp only [P0, P1, P2, mem_union, mem_singleton, mem_image] at h01 h2
    obtain ⟨x2, _, rfl⟩ := h2
    rcases h01 with h0 | ⟨x1, _, h1⟩
    · exact hy₂ (h0 ▸ mem_insert_self y₂ _)
    · have hy2in : y₂ ∈ insert y₁ (A.erase x1) := h1 ▸ mem_insert_self y₂ _
      simp only [mem_insert, mem_erase] at hy2in
      rcases hy2in with h | ⟨_, h⟩
      · exact hyne h.symm
      · exact hy₂ h
  have hP012_3 : Disjoint ((P0 ∪ P1) ∪ P2) P3 := by
    rw [disjoint_left]; intro R h012 h3
    simp only [P0, P1, P2, P3, mem_union, mem_singleton, mem_image] at h012 h3
    obtain ⟨e, _, rfl⟩ := h3
    rcases h012 with (h0 | ⟨x1, _, h1⟩) | ⟨x2, _, h2⟩
    · exact hy₁ (h0 ▸ mem_insert_self y₁ _)
    · have hy2in : y₂ ∈ insert y₁ (A.erase x1) :=
        h1 ▸ mem_insert_of_mem (mem_insert_self y₂ _)
      simp only [mem_insert, mem_erase] at hy2in
      rcases hy2in with h | ⟨_, h⟩
      · exact hyne h.symm
      · exact hy₂ h
    · have hy1in : y₁ ∈ insert y₂ (A.erase x2) := h2 ▸ mem_insert_self y₁ _
      simp only [mem_insert, mem_erase] at hy1in
      rcases hy1in with h | ⟨_, h⟩
      · exact hyne h
      · exact hy₁ h
  rw [hunion, sum_union hP012_3, sum_union hP01_2, sum_union hP0_1]
  simp only [P0, sum_singleton]
  have hP1 : ∑ R ∈ P1, f R = ∑ x ∈ A, f (insert y₁ (A.erase x)) := by
    rw [sum_image]
    intro a ha b hb hab
    dsimp only at hab
    by_contra hne
    have ha_in : a ∈ insert y₁ (A.erase b) := mem_insert_of_mem (mem_erase.mpr ⟨hne, ha⟩)
    rw [← hab] at ha_in
    simp only [mem_insert, mem_erase] at ha_in
    rcases ha_in with rfl | ⟨h, _⟩
    · exact hy₁ ha
    · exact h rfl
  have hP2 : ∑ R ∈ P2, f R = ∑ x ∈ A, f (insert y₂ (A.erase x)) := by
    rw [sum_image]
    intro a ha b hb hab
    dsimp only at hab
    by_contra hne
    have ha_in : a ∈ insert y₂ (A.erase b) := mem_insert_of_mem (mem_erase.mpr ⟨hne, ha⟩)
    rw [← hab] at ha_in
    simp only [mem_insert, mem_erase] at ha_in
    rcases ha_in with rfl | ⟨h, _⟩
    · exact hy₂ ha
    · exact h rfl
  have hP3 : ∑ R ∈ P3, f R = ∑ e ∈ A.powersetCard 2, f (insert y₁ (insert y₂ (A \ e))) := by
    rw [sum_image]
    intro e1 he1 e2 he2 hab
    dsimp only at hab
    have h1A : e1 ⊆ A := (mem_powersetCard.mp he1).1
    have h2A : e2 ⊆ A := (mem_powersetCard.mp he2).1
    have hdiff : A \ e1 = A \ e2 := by
      ext w
      constructor
      · intro hw
        have hwA := (mem_sdiff.mp hw).1
        have hwin : w ∈ insert y₁ (insert y₂ (A \ e2)) :=
          hab ▸ mem_insert_of_mem (mem_insert_of_mem hw)
        simp only [mem_insert] at hwin
        rcases hwin with rfl | rfl | h
        · exact (hy₁ hwA).elim
        · exact (hy₂ hwA).elim
        · exact h
      · intro hw
        have hwA := (mem_sdiff.mp hw).1
        have hwin : w ∈ insert y₁ (insert y₂ (A \ e1)) :=
          hab.symm ▸ mem_insert_of_mem (mem_insert_of_mem hw)
        simp only [mem_insert] at hwin
        rcases hwin with rfl | rfl | h
        · exact (hy₁ hwA).elim
        · exact (hy₂ hwA).elim
        · exact h
    have := congr_arg (fun s => A \ s) hdiff
    rwa [Finset.sdiff_sdiff_eq_self h1A, Finset.sdiff_sdiff_eq_self h2A] at this
  rw [hP1, hP2, hP3]

/-- All (4, 1)-sets at a = 5 have u = 0 and v = 0. -/
theorem uv_41_eq_zero_a5 {A : Finset (Fin 10)} {u v : Finset (Fin 10) → ℤ}
    (hA : A.card = 5) (hV : Valid 5 A u v) {y : Fin 10} (hy : y ∉ A) {x : Fin 10} (hx : x ∈ A) :
    u (insert y (A.erase x)) = 0 ∧ v (insert y (A.erase x)) = 0 := by
  have h41y := dichotomy_41_a5 hA hV hy
  rcases h41y.1 x hx with h0 | h8
  · exact h0
  · exfalso
    set Sy := A.filter (fun z => u (insert y (A.erase z)) = -8)
    have hSy3 : Sy.card = 3 := by
      have hpos : 0 < Sy.card := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, h8.1⟩⟩
      rcases h41y.2 with h0 | h3
      · omega
      · exact h3
    have hAc5 : Aᶜ.card = 5 := card_Ac5 hA
    have hne : (Aᶜ.erase y).Nonempty := by
      rw [← card_pos, card_erase_of_mem (mem_compl.mpr hy), hAc5]; omega
    obtain ⟨y₂, hy₂e⟩ := hne
    have hyne : y ≠ y₂ := (mem_erase.mp hy₂e).1.symm
    have hy₂ : y₂ ∉ A := mem_compl.mp (mem_of_mem_erase hy₂e)
    have h41y2 := dichotomy_41_a5 hA hV hy₂
    set Sy2 := A.filter (fun z => u (insert y₂ (A.erase z)) = -8)
    set R2 := fun e : Finset (Fin 10) => insert y (insert y₂ (A \ e))
    set Pplus := (A.powersetCard 2).filter (fun e => u (R2 e) = 8)
    set Pneg := (A.powersetCard 2).filter (fun e => u (R2 e) = -4)
    have hdc : 2 * Pplus.card = Sy.card + Sy2.card := by
      rw [← sum_pair_indicator A (fun e => u (R2 e) = 8)]
      have hsum : ∑ x₀ ∈ A, ((A.erase x₀).filter (fun z => u (R2 {x₀, z}) = 8)).card =
          ∑ x₀ ∈ A, ((if u (insert y (A.erase x₀)) = -8 then 1 else 0) +
                     (if u (insert y₂ (A.erase x₀)) = -8 then 1 else 0)) := by
        refine sum_congr rfl (fun x₀ hx₀ => ?_)
        have h32 := (dichotomy_32_a5 hA hV hy hy₂ hyne hx₀).2.1
        have heq : (A.erase x₀).filter (fun z => u (R2 {x₀, z}) = 8) =
            (A.erase x₀).filter (fun z => u (insert y (insert y₂ ((A.erase x₀).erase z))) = 8) := by
          refine filter_congr (fun z _ => ?_)
          simp only [R2, sdiff_pair_eq_erase]
        rw [heq]
        exact h32
      rw [hsum, sum_add_distrib, ← card_filter, ← card_filter]
    have hSy2_3 : Sy2.card = 3 := by
      rcases h41y2.2 with h0 | h3 <;> omega
    have hPplus3 : Pplus.card = 3 := by omega
    -- Now evaluate F and G on the 7-set X₇ = insert y (insert y₂ A)
    set X₇ := insert y (insert y₂ A)
    have hy₁n : y ∉ insert y₂ A := by simp only [mem_insert, not_or]; exact ⟨hyne, hy⟩
    have hX₇card : X₇.card = 7 := by
      rw [card_insert_of_notMem hy₁n, card_insert_of_notMem hy₂, hA]
    have hX₇A : X₇ ∩ A = A := by
      ext w; simp only [X₇, mem_inter, mem_insert]; tauto
    have hX₇Ac : X₇ ∩ Aᶜ = {y, y₂} := by
      ext w; simp only [X₇, mem_inter, mem_insert, mem_compl, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | hwA, hwnA⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hwnA hwA).elim
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hy⟩
        · exact ⟨Or.inr (Or.inl rfl), hy₂⟩
    have hX₇Ac_card : (X₇ ∩ Aᶜ).card = 2 := by rw [hX₇Ac, card_pair hyne]
    have hsum_y1_u : ∑ z ∈ A, u (insert y (A.erase z)) = -8 * (Sy.card : ℤ) := by
      have hpt : ∀ z ∈ A, u (insert y (A.erase z)) =
          if u (insert y (A.erase z)) = -8 then (-8 : ℤ) else 0 := by
        intro z hz; rcases h41y.1 z hz with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
      rw [sum_congr rfl hpt, sum_ite, sum_const, sum_const_zero, add_zero, nsmul_eq_mul]
      ring
    have hsum_y1_v : ∑ z ∈ A, v (insert y (A.erase z)) = 2 * (Sy.card : ℤ) := by
      have hpt : ∀ z ∈ A, v (insert y (A.erase z)) =
          if u (insert y (A.erase z)) = -8 then (2 : ℤ) else 0 := by
        intro z hz; rcases h41y.1 z hz with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [hu, hv]
      rw [sum_congr rfl hpt, sum_ite, sum_const, sum_const_zero, add_zero, nsmul_eq_mul]
      ring
    have hsum_y2_u : ∑ z ∈ A, u (insert y₂ (A.erase z)) = -8 * (Sy2.card : ℤ) := by
      have hpt : ∀ z ∈ A, u (insert y₂ (A.erase z)) =
          if u (insert y₂ (A.erase z)) = -8 then (-8 : ℤ) else 0 := by
        intro z hz; rcases h41y2.1 z hz with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
      rw [sum_congr rfl hpt, sum_ite, sum_const, sum_const_zero, add_zero, nsmul_eq_mul]
      ring
    have hsum_y2_v : ∑ z ∈ A, v (insert y₂ (A.erase z)) = 2 * (Sy2.card : ℤ) := by
      have hpt : ∀ z ∈ A, v (insert y₂ (A.erase z)) =
          if u (insert y₂ (A.erase z)) = -8 then (2 : ℤ) else 0 := by
        intro z hz; rcases h41y2.1 z hz with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [hu, hv]
      rw [sum_congr rfl hpt, sum_ite, sum_const, sum_const_zero, add_zero, nsmul_eq_mul]
      ring
    have hR2vals : ∀ e ∈ A.powersetCard 2,
        (u (R2 e) = -4 ∧ v (R2 e) = 4) ∨ (u (R2 e) = 0 ∧ v (R2 e) = 0) ∨
        (u (R2 e) = 8 ∧ v (R2 e) = -2) := by
      intro e he
      obtain ⟨heA, hec⟩ := mem_powersetCard.mp he
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hec
      have haA : a ∈ A := heA (mem_insert_self a {b})
      have hbA : b ∈ A.erase a := mem_erase.mpr ⟨hab.symm, heA (mem_insert_of_mem (mem_singleton_self b))⟩
      have h := (dichotomy_32_a5 hA hV hy hy₂ hyne haA).1 b hbA
      simpa only [R2, sdiff_pair_eq_erase] using h
    have hsum_e_u : ∑ e ∈ A.powersetCard 2, u (R2 e) =
        8 * (Pplus.card : ℤ) - 4 * (Pneg.card : ℤ) := by
      have hpt : ∀ e ∈ A.powersetCard 2, u (R2 e) =
          (if u (R2 e) = 8 then (8 : ℤ) else 0) +
          (if u (R2 e) = -4 then (-4 : ℤ) else 0) := by
        intro e he; rcases hR2vals e he with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
      rw [sum_congr rfl hpt, sum_add_distrib]
      simp only [sum_ite, sum_const, nsmul_eq_mul, Pplus, Pneg]
      ring
    have hsum_e_v : ∑ e ∈ A.powersetCard 2, v (R2 e) =
        -2 * (Pplus.card : ℤ) + 4 * (Pneg.card : ℤ) := by
      have hpt : ∀ e ∈ A.powersetCard 2, v (R2 e) =
          (if u (R2 e) = 8 then (-2 : ℤ) else 0) +
          (if u (R2 e) = -4 then (4 : ℤ) else 0) := by
        intro e he; rcases hR2vals e he with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [hu, hv]
      rw [sum_congr rfl hpt, sum_add_distrib]
      simp only [sum_ite, sum_const, nsmul_eq_mul, Pplus, Pneg]
      ring
    obtain ⟨hFpos, hGpos, hmul, _, _⟩ := hV X₇
    have hFX₇ : F 5 A u X₇ = 8 - 4 * (Pneg.card : ℤ) := by
      simp only [F, hX₇A, hA]
      rw [sum_powersetCard_five_of_A_union_two hA hy hy₂ hyne u,
        (u_v_A_eq_zero hA hV).1, hsum_y1_u, hsum_y2_u, hsum_e_u, hSy3, hSy2_3, hPplus3]
      norm_num; ring
    have hGX₇ : G 5 A v X₇ = 10 + 4 * (Pneg.card : ℤ) := by
      simp only [G, hX₇Ac_card]
      rw [sum_powersetCard_five_of_A_union_two hA hy hy₂ hyne v,
        (u_v_A_eq_zero hA hV).2, hsum_y1_v, hsum_y2_v, hsum_e_v, hSy3, hSy2_3, hPplus3]
      norm_num; ring
    rw [hFX₇] at hFpos
    rw [hFX₇, hGX₇, hX₇card] at hmul
    norm_num at hmul
    have hMle : Pneg.card ≤ 1 := by omega
    interval_cases hM : Pneg.card <;> simp_all

/-- All (3, 2)-sets at a = 5 have u = 0 and v = 0. -/
theorem uv_32_eq_zero_a5 {A : Finset (Fin 10)} {u v : Finset (Fin 10) → ℤ}
    (hA : A.card = 5) (hV : Valid 5 A u v)
    {y₁ y₂ : Fin 10} (hy₁ : y₁ ∉ A) (hy₂ : y₂ ∉ A) (hyne : y₁ ≠ y₂)
    {e : Finset (Fin 10)} (he : e ∈ A.powersetCard 2) :
    u (insert y₁ (insert y₂ (A \ e))) = 0 ∧ v (insert y₁ (insert y₂ (A \ e))) = 0 := by
  set R2 := fun s : Finset (Fin 10) => insert y₁ (insert y₂ (A \ s))
  set Pplus := (A.powersetCard 2).filter (fun s => u (R2 s) = 8)
  set Pneg := (A.powersetCard 2).filter (fun s => u (R2 s) = -4)
  have h41_zero_1 : ∀ z ∈ A, u (insert y₁ (A.erase z)) = 0 ∧ v (insert y₁ (A.erase z)) = 0 :=
    fun z hz => uv_41_eq_zero_a5 hA hV hy₁ hz
  have h41_zero_2 : ∀ z ∈ A, u (insert y₂ (A.erase z)) = 0 ∧ v (insert y₂ (A.erase z)) = 0 :=
    fun z hz => uv_41_eq_zero_a5 hA hV hy₂ hz
  have hPplus0 : Pplus.card = 0 := by
    have hdc := sum_pair_indicator A (fun s => u (R2 s) = 8)
    have hsum0 : ∑ x₀ ∈ A, ((A.erase x₀).filter (fun z => u (R2 {x₀, z}) = 8)).card = 0 := by
      refine sum_eq_zero (fun x₀ hx₀ => ?_)
      have h32 := (dichotomy_32_a5 hA hV hy₁ hy₂ hyne hx₀).2.1
      have heq : (A.erase x₀).filter (fun z => u (R2 {x₀, z}) = 8) =
          (A.erase x₀).filter (fun z => u (insert y₁ (insert y₂ ((A.erase x₀).erase z))) = 8) := by
        refine filter_congr (fun z _ => ?_); simp only [R2, sdiff_pair_eq_erase]
      rw [heq, h32, (h41_zero_1 x₀ hx₀).1, (h41_zero_2 x₀ hx₀).1]
      norm_num
    change _ = 2 * Pplus.card at hdc
    rw [hsum0] at hdc
    omega
  have hR2vals : ∀ s ∈ A.powersetCard 2,
      (u (R2 s) = -4 ∧ v (R2 s) = 4) ∨ (u (R2 s) = 0 ∧ v (R2 s) = 0) ∨
      (u (R2 s) = 8 ∧ v (R2 s) = -2) := by
    intro s hs
    obtain ⟨hsA, hsc⟩ := mem_powersetCard.mp hs
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hsc
    have haA : a ∈ A := hsA (mem_insert_self a {b})
    have hbA : b ∈ A.erase a := mem_erase.mpr ⟨hab.symm, hsA (mem_insert_of_mem (mem_singleton_self b))⟩
    have h := (dichotomy_32_a5 hA hV hy₁ hy₂ hyne haA).1 b hbA
    simpa only [R2, sdiff_pair_eq_erase] using h
  -- Evaluate F and G on X₇ = insert y₁ (insert y₂ A)
  set X₇ := insert y₁ (insert y₂ A)
  have hy₁n : y₁ ∉ insert y₂ A := by simp only [mem_insert, not_or]; exact ⟨hyne, hy₁⟩
  have hX₇card : X₇.card = 7 := by
    rw [card_insert_of_notMem hy₁n, card_insert_of_notMem hy₂, hA]
  have hX₇A : X₇ ∩ A = A := by ext w; simp only [X₇, mem_inter, mem_insert]; tauto
  have hX₇Ac : X₇ ∩ Aᶜ = {y₁, y₂} := by
    ext w; simp only [X₇, mem_inter, mem_insert, mem_compl, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | hwA, hwnA⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hwnA hwA).elim
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hy₁⟩
      · exact ⟨Or.inr (Or.inl rfl), hy₂⟩
  have hX₇Ac_card : (X₇ ∩ Aᶜ).card = 2 := by rw [hX₇Ac, card_pair hyne]
  have hsum_e_u : ∑ s ∈ A.powersetCard 2, u (R2 s) = -4 * (Pneg.card : ℤ) := by
    have hpt : ∀ s ∈ A.powersetCard 2, u (R2 s) =
        (if u (R2 s) = 8 then (8 : ℤ) else 0) +
        (if u (R2 s) = -4 then (-4 : ℤ) else 0) := by
      intro s hs; rcases hR2vals s hs with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
    rw [sum_congr rfl hpt, sum_add_distrib]
    simp only [sum_ite, sum_const, nsmul_eq_mul, Pplus, Pneg]
    rw [hPplus0]; ring
  have hsum_e_v : ∑ s ∈ A.powersetCard 2, v (R2 s) = 4 * (Pneg.card : ℤ) := by
    have hpt : ∀ s ∈ A.powersetCard 2, v (R2 s) =
        (if u (R2 s) = 8 then (-2 : ℤ) else 0) +
        (if u (R2 s) = -4 then (4 : ℤ) else 0) := by
      intro s hs; rcases hR2vals s hs with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [hu, hv]
    rw [sum_congr rfl hpt, sum_add_distrib]
    simp only [sum_ite, sum_const, nsmul_eq_mul, Pplus, Pneg]
    rw [hPplus0]; ring
  obtain ⟨hFpos, _, hmul, _, _⟩ := hV X₇
  have hFX₇ : F 5 A u X₇ = 32 - 4 * (Pneg.card : ℤ) := by
    simp only [F, hX₇A, hA]
    rw [sum_powersetCard_five_of_A_union_two hA hy₁ hy₂ hyne u,
      (u_v_A_eq_zero hA hV).1,
      sum_eq_zero (fun z hz => (h41_zero_1 z hz).1),
      sum_eq_zero (fun z hz => (h41_zero_2 z hz).1), hsum_e_u]
    norm_num; ring
  have hGX₇ : G 5 A v X₇ = 4 + 4 * (Pneg.card : ℤ) := by
    simp only [G, hX₇Ac_card]
    rw [sum_powersetCard_five_of_A_union_two hA hy₁ hy₂ hyne v,
      (u_v_A_eq_zero hA hV).2,
      sum_eq_zero (fun z hz => (h41_zero_1 z hz).2),
      sum_eq_zero (fun z hz => (h41_zero_2 z hz).2), hsum_e_v]
    norm_num
  rw [hFX₇] at hFpos
  rw [hFX₇, hGX₇, hX₇card] at hmul
  norm_num at hmul
  have hM07 : Pneg.card = 0 ∨ Pneg.card = 7 := by
    have hle : Pneg.card ≤ 7 := by omega
    interval_cases hM : Pneg.card <;> simp_all
  -- Double-counting n₁ ∈ {0, 3} over A forces 3 ∣ 2 * Pneg.card, ruling out 7.
  have hdvd : 3 ∣ 2 * Pneg.card := by
    rw [← sum_pair_indicator A (fun s => u (R2 s) = -4)]
    refine Finset.dvd_sum (fun x₀ hx₀ => ?_)
    have h32 := (dichotomy_32_a5 hA hV hy₁ hy₂ hyne hx₀).2.2
    have heq : (A.erase x₀).filter (fun z => u (R2 {x₀, z}) = -4) =
        (A.erase x₀).filter (fun z => u (insert y₁ (insert y₂ ((A.erase x₀).erase z))) = -4) := by
      refine filter_congr (fun z _ => ?_); simp only [R2, sdiff_pair_eq_erase]
    rw [heq]
    rcases h32 with h0 | h3
    · rw [h0]; exact dvd_zero 3
    · rw [h3]
  have hPneg0 : Pneg.card = 0 := by
    rcases hM07 with h0 | h7
    · exact h0
    · rw [h7] at hdvd; omega
  rcases hR2vals e he with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exfalso
    have : 0 < Pneg.card := card_pos.mpr ⟨e, mem_filter.mpr ⟨he, hu⟩⟩
    omega
  · exact ⟨hu, hv⟩
  · exfalso
    have : 0 < Pplus.card := card_pos.mpr ⟨e, mem_filter.mpr ⟨he, hu⟩⟩
    omega

/-- Complete rigidity at a = 5: every 5-set T ⊆ Fin 10 has u T = 0 ∧ v T = 0. -/
theorem all_zero_of_a_eq_five {A : Finset (Fin 10)} {u v : Finset (Fin 10) → ℤ}
    (hA : A.card = 5) (hV : Valid 5 A u v) {T : Finset (Fin 10)} (hT : T.card = 5) :
    u T = 0 ∧ v T = 0 := by
  have hle : (T ∩ A).card ≤ 5 := by
    calc (T ∩ A).card ≤ T.card := card_le_card inter_subset_left
    _ = 5 := hT
  have hsum : (T ∩ A).card + (T ∩ Aᶜ).card = 5 := by
    rw [card_inter_compl, hT]
  have hAc5 : Aᶜ.card = 5 := card_Ac5 hA
  have hV' : Valid 5 Aᶜ v u := valid_symm hV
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
  · -- k = 1: (1, 4)-set, symmetric to (4, 1)-set
    have hTAc : (T ∩ Aᶜ).card = 4 := by omega
    obtain ⟨x, hx⟩ := card_eq_one.mp hk
    have hxT : x ∈ T := (mem_inter.mp (hx ▸ mem_singleton_self x)).1
    have hxA : x ∈ A := (mem_inter.mp (hx ▸ mem_singleton_self x)).2
    have hxnAc : x ∉ Aᶜ := by simpa using hxA
    have hdiff : (Aᶜ \ (T ∩ Aᶜ)).card = 1 := by
      rw [card_sdiff_of_subset inter_subset_right, hAc5, hTAc]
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
    have h := uv_41_eq_zero_a5 hAc5 hV' hxnAc hyAc
    exact ⟨h.2, h.1⟩
  · -- k = 2: (2, 3)-set, symmetric to (3, 2)-set
    have hTAc : (T ∩ Aᶜ).card = 3 := by omega
    obtain ⟨x₁, x₂, hxne, hx⟩ := card_eq_two.mp hk
    have hx₁T : x₁ ∈ T := (mem_inter.mp (hx ▸ mem_insert_self x₁ {x₂})).1
    have hx₁A : x₁ ∈ A := (mem_inter.mp (hx ▸ mem_insert_self x₁ {x₂})).2
    have hx₂T : x₂ ∈ T := (mem_inter.mp (hx ▸ mem_insert_of_mem (mem_singleton_self x₂))).1
    have hx₂A : x₂ ∈ A := (mem_inter.mp (hx ▸ mem_insert_of_mem (mem_singleton_self x₂))).2
    have hx₁nAc : x₁ ∉ Aᶜ := by simpa using hx₁A
    have hx₂nAc : x₂ ∉ Aᶜ := by simpa using hx₂A
    set e := Aᶜ \ (T ∩ Aᶜ)
    have he : e ∈ Aᶜ.powersetCard 2 :=
      mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset inter_subset_right, hAc5, hTAc]⟩
    have hTeq : T = insert x₁ (insert x₂ (Aᶜ \ e)) := by
      rw [show Aᶜ \ e = T ∩ Aᶜ from Finset.sdiff_sdiff_eq_self inter_subset_right]
      ext w; simp only [mem_insert, mem_inter]
      constructor
      · intro hwT
        by_cases hwA : w ∈ A
        · have : w ∈ T ∩ A := mem_inter.mpr ⟨hwT, hwA⟩
          rw [hx, mem_insert, mem_singleton] at this
          rcases this with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨hwT, mem_compl.mpr hwA⟩)
      · rintro (rfl | rfl | ⟨hwT, _⟩) <;> assumption
    rw [hTeq]
    have h := uv_32_eq_zero_a5 hAc5 hV' hx₁nAc hx₂nAc hxne he
    exact ⟨h.2, h.1⟩
  · -- k = 3: (3, 2)-set
    have hTAc : (T ∩ Aᶜ).card = 2 := by omega
    obtain ⟨y₁, y₂, hyne, hy⟩ := card_eq_two.mp hTAc
    have hy₁T : y₁ ∈ T := (mem_inter.mp (hy ▸ mem_insert_self y₁ {y₂})).1
    have hy₁nA : y₁ ∉ A := mem_compl.mp (mem_inter.mp (hy ▸ mem_insert_self y₁ {y₂})).2
    have hy₂T : y₂ ∈ T := (mem_inter.mp (hy ▸ mem_insert_of_mem (mem_singleton_self y₂))).1
    have hy₂nA : y₂ ∉ A := mem_compl.mp (mem_inter.mp (hy ▸ mem_insert_of_mem (mem_singleton_self y₂))).2
    set e := A \ (T ∩ A)
    have he : e ∈ A.powersetCard 2 :=
      mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset inter_subset_right, hA, hk]⟩
    have hTeq : T = insert y₁ (insert y₂ (A \ e)) := by
      rw [show A \ e = T ∩ A from Finset.sdiff_sdiff_eq_self inter_subset_right]
      ext w; simp only [mem_insert, mem_inter]
      constructor
      · intro hwT
        by_cases hwA : w ∈ A
        · exact Or.inr (Or.inr ⟨hwT, hwA⟩)
        · have : w ∈ T ∩ Aᶜ := mem_inter.mpr ⟨hwT, mem_compl.mpr hwA⟩
          rw [hy, mem_insert, mem_singleton] at this
          rcases this with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
      · rintro (rfl | rfl | ⟨hwT, _⟩) <;> assumption
    rw [hTeq]
    exact uv_32_eq_zero_a5 hA hV hy₁nA hy₂nA hyne he
  · -- k = 4: (4, 1)-set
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
    exact uv_41_eq_zero_a5 hA hV hynA hxA
  · -- k = 5: T = A
    have hsub : T ⊆ A := by
      intro x hxT
      by_contra hxnA
      have : 0 < (T ∩ Aᶜ).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨hxT, mem_compl.mpr hxnA⟩⟩
      omega
    have hTeq : T = A := eq_of_subset_of_card_le hsub (by omega)
    rw [hTeq]; exact u_v_A_eq_zero hA hV

/-- Complete proof of pnp row d3cc2a9dd8f7 for a = 5. -/
theorem no_neg_u_of_a_eq_five (A : Finset (Fin 10)) (u v : Finset (Fin 10) → ℤ)
    (hA : A.card = 5) (hV : Valid 5 A u v) :
    ∀ T : Finset (Fin 10), T.card = 5 → ¬ T ⊆ A → u T < 0 → False := by
  intro T hT _ hneg
  have h := (all_zero_of_a_eq_five hA hV hT).1
  omega

end BalancedPolyFive
