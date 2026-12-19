import Mathlib

/-!
# Balanced multilinear factor rigidity at a = 4 and (a-2, 2) linear cancellation (toward d3cc2a9dd8f7)

Toolkit brick 2je extending brick 2jd (BalancedPolyDichotomy.lean, a = 3) for pnp row
d3cc2a9dd8f7 (piece 4 of 4 of certified cut 584ac8c5435e, L2 t0 30p, defs none).

Given A : Finset (Fin (2 * a)) with A.card = a and u v : Finset (Fin (2 * a)) → ℤ
satisfying Valid a A u v:
- linear_cancel_pair (all a ≥ 4): for every x₀ ∈ A and y₁ ≠ y₂ ∈ Aᶜ, the linear
  combination 2 * F X + 2^(a-2) * G X on the (a+1)-set X = (A.erase x₀) ∪ {y₁, y₂}
  cancels (p - c) identically whenever every (a-1, 1)-set has (u, v) ∈ {(0, 0), (-2^(a-2), 2)}.
- dichotomy_31_a4: at a = 4, for every y ∈ Aᶜ, the four (3, 1)-sets insert y (A.erase x)
  either all have (u, v) = (0, 0) or exactly three have (-4, 2) and one has (0, 0).
- dichotomy_22_a4: at a = 4, on every 5-set (A.erase x₀) ∪ {y₁, y₂}, the number of
  +4-valued (2, 2)-subsets equals c = 1[x₀ ∈ S_{y₁}] + 1[x₀ ∈ S_{y₂}], and when c ≥ 1
  there are no -2-valued (2, 2)-subsets.
- all_zero_of_a_eq_four: at a = 4, ∀ T, T.card = 4 → u T = 0 ∧ v T = 0.
- no_neg_u_of_a_eq_four: complete proof of pnp row d3cc2a9dd8f7 for a = 4.

Break attempt: at a = 9, the local (a+1)-set (A.erase x₀) ∪ {y₁, y₂} arithmetic admits
d = p - c = 2 with |N| = 6 (k = 4, F = 16, G = 64), so p = c does not follow from
single-(a+1)-set arithmetic alone for a ≥ 9; at a = 4 it holds unconditionally and
combined with double counting on A and the 6-set A ∪ {y₁, y₂} forces u = v = 0 everywhere.
Created with AI assistance.
-/

namespace BalancedPolyFour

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

lemma card_Ac4 {A : Finset (Fin 8)} (hA : A.card = 4) : Aᶜ.card = 4 :=
  card_Ac (a := 4) hA

/-- General a ≥ 4 algebraic cancellation identity for (p - c) in 2 * F + 2^(a-2) * G. -/
theorem linear_cancel_pair (a : ℕ) (ha : 4 ≤ a) (c p : ℤ) (su sv : ℤ) :
    2 * ((2 : ℤ) ^ (a - 1) + (p - c) * (2 : ℤ) ^ (a - 2) - su) +
      (2 : ℤ) ^ (a - 2) * (4 + 2 * (c - p) + sv) =
      (2 : ℤ) ^ (a + 1) + ((2 : ℤ) ^ (a - 2) * sv - 2 * su) := by
  have h1 : (2 : ℤ) * (2 : ℤ) ^ (a - 1) = (2 : ℤ) ^ a := by
    rw [mul_comm, ← pow_succ]
    congr 1; omega
  have h2 : (2 : ℤ) ^ (a - 2) * 4 = (2 : ℤ) ^ a := by
    have : (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
    rw [this, ← pow_add]
    congr 1; omega
  have h3 : (2 : ℤ) ^ (a + 1) = (2 : ℤ) ^ a + (2 : ℤ) ^ a := by
    rw [pow_succ]; ring
  linarith

lemma powersetCard_self_eq {a : ℕ} (R : Finset (Fin (2 * a))) (hR : R.card = a) :
    R.powersetCard a = {R} := by
  ext S
  simp only [mem_powersetCard, mem_singleton]
  exact ⟨fun ⟨hSR, hSc⟩ => eq_of_subset_of_card_le hSR (by omega), fun h => by subst h; exact ⟨Subset.rfl, hR⟩⟩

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

/-- Possible (F, G) factorizations of 16 with F > 1 and G > 1. -/
private lemma mul_eq_sixteen_gt_one {f g : ℤ} (hf : 1 < f) (hg : 1 < g) (hfg : f * g = 16) :
    (f = 2 ∧ g = 8) ∨ (f = 4 ∧ g = 4) ∨ (f = 8 ∧ g = 2) := by
  have hf_le : f ≤ 8 := by nlinarith
  interval_cases f <;> omega

lemma card_inter_compl {α : Type*} [Fintype α] [DecidableEq α] (A R : Finset α) :
    (R ∩ A).card + (R ∩ Aᶜ).card = R.card := by
  have hd : Disjoint (R ∩ A) (R ∩ Aᶜ) := by
    rw [disjoint_left]
    intro x h1 h2
    exact (mem_compl.mp (mem_inter.mp h2).2) (mem_inter.mp h1).2
  have hu : (R ∩ A) ∪ (R ∩ Aᶜ) = R := by
    ext x; simp only [mem_union, mem_inter, mem_compl]; tauto
  rw [← card_union_of_disjoint hd, hu]

/-- At a = 4, every (3, 1)-set has (u, v) ∈ {(-6, 6), (-4, 2), (0, 0)}. -/
lemma uv_31_values {A : Finset (Fin 8)} {u v : Finset (Fin 8) → ℤ}
    (hV : Valid 4 A u v) {R : Finset (Fin 8)} (hR : R.card = 4) (hRA : (R ∩ A).card = 3) :
    (u R = -6 ∧ v R = 6) ∨ (u R = -4 ∧ v R = 2) ∨ (u R = 0 ∧ v R = 0) := by
  obtain ⟨hFp, hGp, hmul, hF1, hG1⟩ := hV R
  have hRAc : (R ∩ Aᶜ).card = 1 := by have := card_inter_compl A R; omega
  have hnotA : ¬ R ⊆ A := by
    intro h; rw [inter_eq_left.mpr h] at hRA; omega
  have hnotAc : ¬ R ⊆ Aᶜ := by
    intro h; rw [inter_eq_left.mpr h] at hRAc; omega
  have hFne : F 4 A u R ≠ 1 := mt hF1.mp hnotAc
  have hGne : G 4 A v R ≠ 1 := mt hG1.mp hnotA
  rw [hR] at hmul
  have hcases := mul_eq_sixteen_gt_one (f := F 4 A u R) (g := G 4 A v R) (by omega) (by omega) (by norm_num at hmul; exact hmul)
  have hFeq : F 4 A u R = 2 ^ (R ∩ A).card + u R := F_of_card_eq (a := 4) A u R hR
  have hGeq : G 4 A v R = 2 ^ (R ∩ Aᶜ).card + v R := G_of_card_eq (a := 4) A v R hR
  rw [hFeq, hGeq, hRA, hRAc] at hcases
  norm_num at hcases
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; omega
  · right; left; omega
  · right; right; omega

/-- At a = 4, every (2, 2)-set has (u, v) ∈ {(-2, 4), (0, 0), (4, -2)}. -/
lemma uv_22_values {A : Finset (Fin 8)} {u v : Finset (Fin 8) → ℤ}
    (hV : Valid 4 A u v) {Q : Finset (Fin 8)} (hQ : Q.card = 4) (hQA : (Q ∩ A).card = 2) :
    (u Q = -2 ∧ v Q = 4) ∨ (u Q = 0 ∧ v Q = 0) ∨ (u Q = 4 ∧ v Q = -2) := by
  obtain ⟨hFp, hGp, hmul, hF1, hG1⟩ := hV Q
  have hQAc : (Q ∩ Aᶜ).card = 2 := by have := card_inter_compl A Q; omega
  have hnotA : ¬ Q ⊆ A := by
    intro h; rw [inter_eq_left.mpr h] at hQA; omega
  have hnotAc : ¬ Q ⊆ Aᶜ := by
    intro h; rw [inter_eq_left.mpr h] at hQAc; omega
  have hFne : F 4 A u Q ≠ 1 := mt hF1.mp hnotAc
  have hGne : G 4 A v Q ≠ 1 := mt hG1.mp hnotA
  rw [hQ] at hmul
  have hcases := mul_eq_sixteen_gt_one (f := F 4 A u Q) (g := G 4 A v Q) (by omega) (by omega) (by norm_num at hmul; exact hmul)
  have hFeq : F 4 A u Q = 2 ^ (Q ∩ A).card + u Q := F_of_card_eq (a := 4) A u Q hQ
  have hGeq : G 4 A v Q = 2 ^ (Q ∩ Aᶜ).card + v Q := G_of_card_eq (a := 4) A v Q hQ
  rw [hFeq, hGeq, hQA, hQAc] at hcases
  norm_num at hcases
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; omega
  · right; left; omega
  · right; right; omega

/-- Pure arithmetic solver for the 5-set insert y A at a = 4. -/
private lemma arith_31_a4 (n6 n4 n0 : ℕ) (hsum : n6 + n4 + n0 = 4)
    (hF : 0 < 16 - 6 * (n6 : ℤ) - 4 * (n4 : ℤ))
    (hG : 0 < 2 + 6 * (n6 : ℤ) + 2 * (n4 : ℤ))
    (hmul : (16 - 6 * (n6 : ℤ) - 4 * (n4 : ℤ)) * (2 + 6 * (n6 : ℤ) + 2 * (n4 : ℤ)) = 32) :
    (n6 = 0 ∧ n4 = 0) ∨ (n6 = 0 ∧ n4 = 3) := by
  have h6 : n6 ≤ 4 := by omega
  have h4 : n4 ≤ 4 := by omega
  interval_cases n6 <;> interval_cases n4 <;> omega

/-- Pure arithmetic solver for the 5-set (A \ {x₀}) ∪ {y₁, y₂} at a = 4. -/
private lemma arith_22_a4 (c nneg npos nzero : ℕ) (hc : c ≤ 2) (hsum : nneg + npos + nzero = 3)
    (hF : 0 < 8 - 4 * (c : ℤ) - 2 * (nneg : ℤ) + 4 * (npos : ℤ))
    (hG : 0 < 4 + 2 * (c : ℤ) + 4 * (nneg : ℤ) - 2 * (npos : ℤ))
    (hmul : (8 - 4 * (c : ℤ) - 2 * (nneg : ℤ) + 4 * (npos : ℤ)) *
            (4 + 2 * (c : ℤ) + 4 * (nneg : ℤ) - 2 * (npos : ℤ)) = 32) :
    npos = c ∧ (c = 0 → nneg = 0 ∨ nneg = 3) ∧ (1 ≤ c → nneg = 0) := by
  have h1 : nneg ≤ 3 := by omega
  have h2 : npos ≤ 3 := by omega
  interval_cases c <;> interval_cases nneg <;> interval_cases npos <;> omega

/-- Bijection between X.powersetCard 4 and X (via X.erase) for any 5-set X. -/
lemma powersetCard_four_of_card_five {α : Type*} [DecidableEq α] (X : Finset α) (hX : X.card = 5) :
    X.powersetCard 4 = X.image (fun x => X.erase x) := by
  ext R
  simp only [mem_powersetCard, mem_image]
  constructor
  · rintro ⟨hRX, hRc⟩
    have hdiff : (X \ R).card = 1 := by rw [card_sdiff_of_subset hRX, hX, hRc]
    obtain ⟨x, hx⟩ := card_eq_one.mp hdiff
    have hxX : x ∈ X := (mem_sdiff.mp (hx ▸ mem_singleton_self x)).1
    refine ⟨x, hxX, ?_⟩
    ext z
    simp only [mem_erase]
    constructor
    · rintro ⟨hne, hzX⟩
      by_contra hzR
      have : z ∈ X \ R := mem_sdiff.mpr ⟨hzX, hzR⟩
      rw [hx, mem_singleton] at this
      exact hne this
    · intro hz
      have hzX : z ∈ X := hRX hz
      have hne : z ≠ x := by
        rintro rfl
        exact (mem_sdiff.mp (hx ▸ mem_singleton_self z)).2 hz
      exact ⟨hne, hzX⟩
  · rintro ⟨x, hxX, rfl⟩
    exact ⟨erase_subset x X, by rw [card_erase_of_mem hxX, hX]⟩

lemma sum_powersetCard_four_of_card_five {α : Type*} [DecidableEq α] (X : Finset α) (hX : X.card = 5)
    (f : Finset α → ℤ) :
    ∑ R ∈ X.powersetCard 4, f R = ∑ x ∈ X, f (X.erase x) := by
  rw [powersetCard_four_of_card_five X hX, sum_image]
  intro a ha b hb hab
  by_contra hne
  dsimp only at hab
  have ha_in : a ∈ X.erase b := mem_erase.mpr ⟨hne, ha⟩
  rw [← hab] at ha_in
  exact (mem_erase.mp ha_in).1 rfl

/-- Step 1 at a = 4: for every y ∈ Aᶜ, letting R x := insert y (A.erase x) for x ∈ A
and S y := A.filter (fun x => u (R x) = -4), either S y = ∅ or (S y).card = 3,
and every x ∈ A has (u (R x), v (R x)) = (-4, 2) if x ∈ S y else (0, 0). -/
theorem dichotomy_31_a4 {A : Finset (Fin 8)} {u v : Finset (Fin 8) → ℤ}
    (hA : A.card = 4) (hV : Valid 4 A u v) {y : Fin 8} (hy : y ∉ A) :
    let R : Fin 8 → Finset (Fin 8) := fun x => insert y (A.erase x)
    let Sy := A.filter (fun x => u (R x) = -4)
    (Sy.card = 0 ∨ Sy.card = 3) ∧
      ∀ x ∈ A, (x ∈ Sy ∧ u (R x) = -4 ∧ v (R x) = 2) ∨ (x ∉ Sy ∧ u (R x) = 0 ∧ v (R x) = 0) := by
  intro R Sy
  let X := insert y A
  have hXc : X.card = 5 := by rw [card_insert_of_notMem hy, hA]
  have hXA : (X ∩ A).card = 4 := by
    have : X ∩ A = A := inter_eq_right.mpr (subset_insert y A)
    rw [this, hA]
  have hXAc : (X ∩ Aᶜ).card = 1 := by
    have := card_inter_compl A X; omega
  have hR_eq : ∀ x ∈ A, X.erase x = R x := by
    intro x hx
    have hxy : x ≠ y := fun h => hy (h ▸ hx)
    ext z; simp only [X, R, mem_erase, mem_insert]
    constructor
    · rintro ⟨hzx, rfl | hzA⟩; exact Or.inl rfl; exact Or.inr ⟨hzx, hzA⟩
    · rintro (rfl | ⟨hzx, hzA⟩); exact ⟨hxy.symm, Or.inl rfl⟩; exact ⟨hzx, Or.inr hzA⟩
  have hXy : X.erase y = A := erase_insert hy
  have hR_card : ∀ x ∈ A, (R x).card = 4 := by
    intro x hx
    rw [← hR_eq x hx, card_erase_of_mem (mem_insert_of_mem hx), hXc]
  have hR_inter : ∀ x ∈ A, (R x ∩ A).card = 3 := by
    intro x hx
    have : R x ∩ A = A.erase x := by
      ext z; simp only [R, mem_inter, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hne, hzA⟩, hzA'⟩
        · exact absurd hzA' hy
        · exact ⟨hne, hzA⟩
      · rintro ⟨hne, hzA⟩
        exact ⟨Or.inr ⟨hne, hzA⟩, hzA⟩
    rw [this, card_erase_of_mem hx, hA]
  let S6 := A.filter (fun x => u (R x) = -6)
  let S0 := A.filter (fun x => u (R x) = 0)
  have hpart : ∀ x ∈ A, x ∈ S6 ∨ x ∈ Sy ∨ x ∈ S0 := by
    intro x hx
    rcases uv_31_values hV (hR_card x hx) (hR_inter x hx) with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · left; exact mem_filter.mpr ⟨hx, h1⟩
    · right; left; exact mem_filter.mpr ⟨hx, h1⟩
    · right; right; exact mem_filter.mpr ⟨hx, h1⟩
  have hdisj6y : Disjoint S6 Sy := by
    rw [disjoint_left]; intro x h1 h2
    have a1 := (mem_filter.mp h1).2; have a2 := (mem_filter.mp h2).2; omega
  have hdisj60 : Disjoint S6 S0 := by
    rw [disjoint_left]; intro x h1 h2
    have a1 := (mem_filter.mp h1).2; have a2 := (mem_filter.mp h2).2; omega
  have hdisjy0 : Disjoint Sy S0 := by
    rw [disjoint_left]; intro x h1 h2
    have a1 := (mem_filter.mp h1).2; have a2 := (mem_filter.mp h2).2; omega
  have hunion : S6 ∪ Sy ∪ S0 = A := by
    ext x; simp only [mem_union]
    constructor
    · rintro ((h | h) | h)
      · exact (mem_filter.mp h).1
      · exact (mem_filter.mp h).1
      · exact (mem_filter.mp h).1
    · intro hx; rcases hpart x hx with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  have hcard_sum : S6.card + Sy.card + S0.card = 4 := by
    have h1 := card_union_of_disjoint hdisj6y
    have h2 := card_union_of_disjoint (disjoint_union_left.mpr ⟨hdisj60, hdisjy0⟩)
    rw [hunion, hA] at h2
    omega
  have hsum_u : ∑ x ∈ A, u (R x) = -6 * (S6.card : ℤ) - 4 * (Sy.card : ℤ) := by
    rw [← hunion, sum_union (disjoint_union_left.mpr ⟨hdisj60, hdisjy0⟩), sum_union hdisj6y]
    have h1 : ∑ x ∈ S6, u (R x) = ∑ _x ∈ S6, (-6 : ℤ) := sum_congr rfl fun x hx => (mem_filter.mp hx).2
    have h2 : ∑ x ∈ Sy, u (R x) = ∑ _x ∈ Sy, (-4 : ℤ) := sum_congr rfl fun x hx => (mem_filter.mp hx).2
    have h3 : ∑ x ∈ S0, u (R x) = ∑ _x ∈ S0, (0 : ℤ) := sum_congr rfl fun x hx => (mem_filter.mp hx).2
    rw [h1, h2, h3]; simp; ring
  have hsum_v : ∑ x ∈ A, v (R x) = 6 * (S6.card : ℤ) + 2 * (Sy.card : ℤ) := by
    rw [← hunion, sum_union (disjoint_union_left.mpr ⟨hdisj60, hdisjy0⟩), sum_union hdisj6y]
    have h1 : ∑ x ∈ S6, v (R x) = ∑ _x ∈ S6, (6 : ℤ) := by
      refine sum_congr rfl fun x hx => ?_
      have hxA := (mem_filter.mp hx).1; have hux := (mem_filter.mp hx).2
      rcases uv_31_values hV (hR_card x hxA) (hR_inter x hxA) with ⟨_, hv⟩ | ⟨hu, _⟩ | ⟨hu, _⟩ <;> omega
    have h2 : ∑ x ∈ Sy, v (R x) = ∑ _x ∈ Sy, (2 : ℤ) := by
      refine sum_congr rfl fun x hx => ?_
      have hxA := (mem_filter.mp hx).1; have hux := (mem_filter.mp hx).2
      rcases uv_31_values hV (hR_card x hxA) (hR_inter x hxA) with ⟨hu, _⟩ | ⟨_, hv⟩ | ⟨hu, _⟩ <;> omega
    have h3 : ∑ x ∈ S0, v (R x) = ∑ _x ∈ S0, (0 : ℤ) := by
      refine sum_congr rfl fun x hx => ?_
      have hxA := (mem_filter.mp hx).1; have hux := (mem_filter.mp hx).2
      rcases uv_31_values hV (hR_card x hxA) (hR_inter x hxA) with ⟨hu, _⟩ | ⟨hu, _⟩ | ⟨_, hv⟩ <;> omega
    rw [h1, h2, h3]; simp; ring
  obtain ⟨hFp, hGp, hmul, _, _⟩ := hV X
  have hFX : F 4 A u X = 16 - 6 * (S6.card : ℤ) - 4 * (Sy.card : ℤ) := by
    unfold F
    rw [hXA, sum_powersetCard_four_of_card_five X hXc, sum_insert hy, hXy,
      (u_v_A_eq_zero hA hV).1, zero_add]
    have hc : ∑ x ∈ A, u (X.erase x) = ∑ x ∈ A, u (R x) :=
      sum_congr rfl fun x hx => by rw [hR_eq x hx]
    rw [hc, hsum_u]; norm_num; ring
  have hGX : G 4 A v X = 2 + 6 * (S6.card : ℤ) + 2 * (Sy.card : ℤ) := by
    unfold G
    rw [hXAc, sum_powersetCard_four_of_card_five X hXc, sum_insert hy, hXy,
      (u_v_A_eq_zero hA hV).2, zero_add]
    have hc : ∑ x ∈ A, v (X.erase x) = ∑ x ∈ A, v (R x) :=
      sum_congr rfl fun x hx => by rw [hR_eq x hx]
    rw [hc, hsum_v]; norm_num; ring
  rw [hFX] at hFp hmul
  rw [hGX] at hGp hmul
  rw [hXc] at hmul
  have harith := arith_31_a4 S6.card Sy.card S0.card hcard_sum hFp hGp (by norm_num at hmul; exact hmul)
  have hS6_empty : S6 = ∅ := card_eq_zero.mp (by rcases harith with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h)
  refine ⟨by rcases harith with ⟨_, h⟩ | ⟨_, h⟩; exact Or.inl h; exact Or.inr h, ?_⟩
  intro x hx
  rcases uv_31_values hV (hR_card x hx) (hR_inter x hx) with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exfalso
    have : x ∈ S6 := mem_filter.mpr ⟨hx, hu⟩
    rw [hS6_empty] at this; exact notMem_empty x this
  · left; exact ⟨mem_filter.mpr ⟨hx, hu⟩, hu, hv⟩
  · right; exact ⟨fun h => by have := (mem_filter.mp h).2; omega, hu, hv⟩

/-- Step 2 at a = 4: on X = (A.erase x₀) ∪ {y₁, y₂}, the number of +4-valued (2, 2)-subsets
equals c = 1[x₀ ∈ S_{y₁}] + 1[x₀ ∈ S_{y₂}], and if 1 ≤ c there are no -2-valued ones. -/
theorem dichotomy_22_a4 {A : Finset (Fin 8)} {u v : Finset (Fin 8) → ℤ}
    (hA : A.card = 4) (hV : Valid 4 A u v) {x₀ y₁ y₂ : Fin 8}
    (hx₀ : x₀ ∈ A) (hy₁ : y₁ ∉ A) (hy₂ : y₂ ∉ A) (hy12 : y₁ ≠ y₂) :
    let Q : Fin 8 → Finset (Fin 8) := fun x => insert y₁ (insert y₂ ((A.erase x₀).erase x))
    let c : ℕ := (if u (insert y₁ (A.erase x₀)) = -4 then 1 else 0) +
                 (if u (insert y₂ (A.erase x₀)) = -4 then 1 else 0)
    let Ppos := (A.erase x₀).filter (fun x => u (Q x) = 4)
    let Pneg := (A.erase x₀).filter (fun x => u (Q x) = -2)
    Ppos.card = c ∧ (1 ≤ c → Pneg.card = 0) := by
  intro Q c Ppos Pneg
  let A' := A.erase x₀
  have hA'c : A'.card = 3 := by rw [card_erase_of_mem hx₀, hA]
  have hy₁A' : y₁ ∉ A' := fun h => hy₁ (mem_of_mem_erase h)
  have hy₂A' : y₂ ∉ A' := fun h => hy₂ (mem_of_mem_erase h)
  let X := insert y₁ (insert y₂ A')
  have hy₁_in : y₁ ∉ insert y₂ A' := by simp [hy12, hy₁A']
  have hXc : X.card = 5 := by
    rw [card_insert_of_notMem hy₁_in, card_insert_of_notMem hy₂A', hA'c]
  have hXA : (X ∩ A).card = 3 := by
    have : X ∩ A = A' := by
      ext z; simp only [X, A', mem_inter, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | rfl | ⟨hne, hzA⟩, hzA'⟩
        · exact absurd hzA' hy₁
        · exact absurd hzA' hy₂
        · exact ⟨hne, hzA⟩
      · rintro ⟨hne, hzA⟩
        exact ⟨Or.inr (Or.inr ⟨hne, hzA⟩), hzA⟩
    rw [this, hA'c]
  have hXAc : (X ∩ Aᶜ).card = 2 := by have := card_inter_compl A X; omega
  have hXy1 : X.erase y₁ = insert y₂ A' := erase_insert hy₁_in
  have hXy2 : X.erase y₂ = insert y₁ A' := by
    ext z; simp only [X, mem_erase, mem_insert]
    constructor
    · rintro ⟨hne, rfl | rfl | hz⟩
      · exact Or.inl rfl
      · exact absurd rfl hne
      · exact Or.inr hz
    · rintro (rfl | hz)
      · exact ⟨hy12, Or.inl rfl⟩
      · exact ⟨fun h => hy₂A' (h ▸ hz), Or.inr (Or.inr hz)⟩
  have hQx : ∀ x ∈ A', X.erase x = Q x := by
    intro x hx
    have hxy1 : x ≠ y₁ := fun h => hy₁A' (h ▸ hx)
    have hxy2 : x ≠ y₂ := fun h => hy₂A' (h ▸ hx)
    ext z; simp only [X, Q, A', mem_erase, mem_insert]
    constructor
    · rintro ⟨hzx, rfl | rfl | ⟨hzx0, hzA⟩⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨hzx, hzx0, hzA⟩)
    · rintro (rfl | rfl | ⟨hzx, hzx0, hzA⟩)
      · exact ⟨hxy1.symm, Or.inl rfl⟩
      · exact ⟨hxy2.symm, Or.inr (Or.inl rfl)⟩
      · exact ⟨hzx, Or.inr (Or.inr ⟨hzx0, hzA⟩)⟩
  have hQc : ∀ x ∈ A', (Q x).card = 4 := by
    intro x hx
    rw [← hQx x hx, card_erase_of_mem (mem_insert_of_mem (mem_insert_of_mem hx)), hXc]
  have hQA : ∀ x ∈ A', (Q x ∩ A).card = 2 := by
    intro x hx
    have : Q x ∩ A = A'.erase x := by
      ext z; simp only [Q, A', mem_inter, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | rfl | ⟨h1, h2, hzA⟩, hzA'⟩
        · exact absurd hzA' hy₁
        · exact absurd hzA' hy₂
        · exact ⟨h1, h2, hzA⟩
      · rintro ⟨h1, h2, hzA⟩
        exact ⟨Or.inr (Or.inr ⟨h1, h2, hzA⟩), hzA⟩
    rw [this, card_erase_of_mem hx, hA'c]
  let Pzero := A'.filter (fun x => u (Q x) = 0)
  have hdisj_np : Disjoint Pneg Ppos := by
    rw [disjoint_left]; intro x h1 h2
    have a1 := (mem_filter.mp h1).2; have a2 := (mem_filter.mp h2).2; omega
  have hdisj_n0 : Disjoint Pneg Pzero := by
    rw [disjoint_left]; intro x h1 h2
    have a1 := (mem_filter.mp h1).2; have a2 := (mem_filter.mp h2).2; omega
  have hdisj_p0 : Disjoint Ppos Pzero := by
    rw [disjoint_left]; intro x h1 h2
    have a1 := (mem_filter.mp h1).2; have a2 := (mem_filter.mp h2).2; omega
  have hunion : Pneg ∪ Ppos ∪ Pzero = A' := by
    ext x; simp only [mem_union]
    constructor
    · rintro ((h | h) | h)
      · exact (mem_filter.mp h).1
      · exact (mem_filter.mp h).1
      · exact (mem_filter.mp h).1
    · intro hx
      rcases uv_22_values hV (hQc x hx) (hQA x hx) with ⟨hu, _⟩ | ⟨hu, _⟩ | ⟨hu, _⟩
      · exact Or.inl (Or.inl (mem_filter.mpr ⟨hx, hu⟩))
      · exact Or.inr (mem_filter.mpr ⟨hx, hu⟩)
      · exact Or.inl (Or.inr (mem_filter.mpr ⟨hx, hu⟩))
  have hcard_sum : Pneg.card + Ppos.card + Pzero.card = 3 := by
    have h1 := card_union_of_disjoint hdisj_np
    have h2 := card_union_of_disjoint (disjoint_union_left.mpr ⟨hdisj_n0, hdisj_p0⟩)
    rw [hunion, hA'c] at h2
    omega
  have hsum_uQ : ∑ x ∈ A', u (Q x) = -2 * (Pneg.card : ℤ) + 4 * (Ppos.card : ℤ) := by
    rw [← hunion, sum_union (disjoint_union_left.mpr ⟨hdisj_n0, hdisj_p0⟩), sum_union hdisj_np]
    have h1 : ∑ x ∈ Pneg, u (Q x) = ∑ _x ∈ Pneg, (-2 : ℤ) := sum_congr rfl fun x hx => (mem_filter.mp hx).2
    have h2 : ∑ x ∈ Ppos, u (Q x) = ∑ _x ∈ Ppos, (4 : ℤ) := sum_congr rfl fun x hx => (mem_filter.mp hx).2
    have h3 : ∑ x ∈ Pzero, u (Q x) = ∑ _x ∈ Pzero, (0 : ℤ) := sum_congr rfl fun x hx => (mem_filter.mp hx).2
    rw [h1, h2, h3]; simp; ring
  have hsum_vQ : ∑ x ∈ A', v (Q x) = 4 * (Pneg.card : ℤ) - 2 * (Ppos.card : ℤ) := by
    rw [← hunion, sum_union (disjoint_union_left.mpr ⟨hdisj_n0, hdisj_p0⟩), sum_union hdisj_np]
    have h1 : ∑ x ∈ Pneg, v (Q x) = ∑ _x ∈ Pneg, (4 : ℤ) := by
      refine sum_congr rfl fun x hx => ?_
      have hx' := (mem_filter.mp hx).1; have hux := (mem_filter.mp hx).2
      rcases uv_22_values hV (hQc x hx') (hQA x hx') with ⟨_, hv⟩ | ⟨hu, _⟩ | ⟨hu, _⟩ <;> omega
    have h2 : ∑ x ∈ Ppos, v (Q x) = ∑ _x ∈ Ppos, (-2 : ℤ) := by
      refine sum_congr rfl fun x hx => ?_
      have hx' := (mem_filter.mp hx).1; have hux := (mem_filter.mp hx).2
      rcases uv_22_values hV (hQc x hx') (hQA x hx') with ⟨hu, _⟩ | ⟨hu, _⟩ | ⟨_, hv⟩ <;> omega
    have h3 : ∑ x ∈ Pzero, v (Q x) = ∑ _x ∈ Pzero, (0 : ℤ) := by
      refine sum_congr rfl fun x hx => ?_
      have hx' := (mem_filter.mp hx).1; have hux := (mem_filter.mp hx).2
      rcases uv_22_values hV (hQc x hx') (hQA x hx') with ⟨hu, _⟩ | ⟨_, hv⟩ | ⟨hu, _⟩ <;> omega
    rw [h1, h2, h3]; simp; ring
  have hd1 := (dichotomy_31_a4 hA hV hy₁).2 x₀ hx₀
  have hd2 := (dichotomy_31_a4 hA hV hy₂).2 x₀ hx₀
  have huv12 : u (insert y₁ A') + u (insert y₂ A') = -4 * (c : ℤ) ∧
               v (insert y₁ A') + v (insert y₂ A') = 2 * (c : ℤ) := by
    rcases hd1 with ⟨_, hu1, hv1⟩ | ⟨_, hu1, hv1⟩ <;>
    rcases hd2 with ⟨_, hu2, hv2⟩ | ⟨_, hu2, hv2⟩ <;>
    simp only [c, A', hu1, hu2, hv1, hv2] <;> norm_num
  have hc_le : c ≤ 2 := by
    simp only [c]; split_ifs <;> omega
  obtain ⟨hFp, hGp, hmul, _, _⟩ := hV X
  have hFX : F 4 A u X = 8 - 4 * (c : ℤ) - 2 * (Pneg.card : ℤ) + 4 * (Ppos.card : ℤ) := by
    unfold F
    rw [hXA, sum_powersetCard_four_of_card_five X hXc, sum_insert hy₁_in, sum_insert hy₂A',
      hXy1, hXy2]
    have hcongr : ∑ x ∈ A', u (X.erase x) = ∑ x ∈ A', u (Q x) :=
      sum_congr rfl fun x hx => by rw [hQx x hx]
    rw [hcongr, hsum_uQ]
    linarith [huv12.1]
  have hGX : G 4 A v X = 4 + 2 * (c : ℤ) + 4 * (Pneg.card : ℤ) - 2 * (Ppos.card : ℤ) := by
    unfold G
    rw [hXAc, sum_powersetCard_four_of_card_five X hXc, sum_insert hy₁_in, sum_insert hy₂A',
      hXy1, hXy2]
    have hcongr : ∑ x ∈ A', v (X.erase x) = ∑ x ∈ A', v (Q x) :=
      sum_congr rfl fun x hx => by rw [hQx x hx]
    rw [hcongr, hsum_vQ]
    linarith [huv12.2]
  rw [hFX] at hFp hmul
  rw [hGX] at hGp hmul
  rw [hXc] at hmul
  have harith := arith_22_a4 c Pneg.card Ppos.card Pzero.card hc_le hcard_sum hFp hGp
    (by norm_num at hmul; exact hmul)
  exact ⟨harith.1, harith.2.2⟩

/-- Helper: double-counting unordered pairs in A via A.powersetCard 2. -/
lemma sum_pair_indicator {α : Type*} [DecidableEq α] (A : Finset α)
    (P : Finset α → Prop) [DecidablePred P] :
    ∑ x ∈ A, ((A.erase x).filter (fun z => P {x, z})).card =
      2 * ((A.powersetCard 2).filter P).card := by
  have h1 : ∀ x ∈ A, ((A.erase x).filter (fun z => P {x, z})).card =
      (((A.powersetCard 2).filter P).filter (fun e => x ∈ e)).card := by
    intro x hx
    refine Finset.card_bij (fun z _ => ({x, z} : Finset α)) ?_ ?_ ?_
    · intro z hz
      have hz' := mem_filter.mp hz
      have hne : z ≠ x := (mem_erase.mp hz'.1).1
      have hzA : z ∈ A := (mem_erase.mp hz'.1).2
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, card_pair hne.symm⟩, hz'.2⟩, by simp⟩
      intro w hw; rcases mem_insert.mp hw with rfl | hw'
      · exact hx
      · rw [mem_singleton.mp hw']; exact hzA
    · intro z1 hz1 z2 hz2 heq
      have hne1 : z1 ≠ x := (mem_erase.mp (mem_filter.mp hz1).1).1
      have hne2 : z2 ≠ x := (mem_erase.mp (mem_filter.mp hz2).1).1
      have hz1_in : z1 ∈ ({x, z2} : Finset α) := heq ▸ by simp
      rcases mem_insert.mp hz1_in with rfl | h
      · exact absurd rfl hne1
      · exact mem_singleton.mp h
    · intro e he
      have he1 := mem_filter.mp he
      have he2 := mem_filter.mp he1.1
      have he3 := mem_powersetCard.mp he2.1
      have hx_e : x ∈ e := he1.2
      have hcard_er : (e.erase x).card = 1 := by rw [card_erase_of_mem hx_e, he3.2]
      obtain ⟨z, hz⟩ := card_eq_one.mp hcard_er
      have hz_er : z ∈ e.erase x := hz ▸ mem_singleton_self z
      have hzx : z ≠ x := (mem_erase.mp hz_er).1
      have hz_e : z ∈ e := (mem_erase.mp hz_er).2
      have he_eq : ({x, z} : Finset α) = e := by
        ext w; simp only [mem_insert, mem_singleton]
        constructor
        · rintro (rfl | rfl); exact hx_e; exact hz_e
        · intro hw
          by_cases hwx : w = x
          · exact Or.inl hwx
          · have : w ∈ e.erase x := mem_erase.mpr ⟨hwx, hw⟩
            rw [hz, mem_singleton] at this
            exact Or.inr this
      refine ⟨z, mem_filter.mpr ⟨mem_erase.mpr ⟨hzx, he3.1 hz_e⟩, he_eq.symm ▸ he2.2⟩, he_eq⟩
  rw [sum_congr rfl h1]
  trans ∑ e ∈ (A.powersetCard 2).filter P, (A.filter (fun x => x ∈ e)).card
  · simp_rw [card_filter]
    exact sum_comm
  · have h2 : ∀ e ∈ (A.powersetCard 2).filter P, (A.filter (fun x => x ∈ e)).card = 2 := by
      intro e he
      have he' := mem_powersetCard.mp (mem_filter.mp he).1
      have : A.filter (fun x => x ∈ e) = e := by
        ext x; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨he'.1 h, h⟩⟩
      rw [this, he'.2]
    rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]

/-- Step 3 at a = 4: every (3, 1)-set has u = 0 and v = 0. -/
theorem uv_31_eq_zero_a4 {A : Finset (Fin 8)} {u v : Finset (Fin 8) → ℤ}
    (hA : A.card = 4) (hV : Valid 4 A u v) {y : Fin 8} (hy : y ∉ A) {x : Fin 8} (hx : x ∈ A) :
    u (insert y (A.erase x)) = 0 ∧ v (insert y (A.erase x)) = 0 := by
  have hd1 := dichotomy_31_a4 hA hV hy
  by_contra hne
  have hSy1 : (A.filter (fun z => u (insert y (A.erase z)) = -4)).card = 3 := by
    rcases hd1.1 with h0 | h3
    · exfalso
      have hemp : A.filter (fun z => u (insert y (A.erase z)) = -4) = ∅ := card_eq_zero.mp h0
      rcases hd1.2 x hx with ⟨hin, _, _⟩ | ⟨_, hu0, hv0⟩
      · rw [hemp] at hin; exact notMem_empty x hin
      · exact hne ⟨hu0, hv0⟩
    · exact h3
  have hAc4 : Aᶜ.card = 4 := card_Ac4 hA
  have hyAc : y ∈ Aᶜ := mem_compl.mpr hy
  have hrem : (Aᶜ.erase y).Nonempty := card_pos.mp (by rw [card_erase_of_mem hyAc, hAc4]; omega)
  obtain ⟨y₂, hy₂_er⟩ := hrem
  have hy21 : y₂ ≠ y := (mem_erase.mp hy₂_er).1
  have hy₂ : y₂ ∉ A := mem_compl.mp (mem_erase.mp hy₂_er).2
  have hd2 := dichotomy_31_a4 hA hV hy₂
  let S1 := A.filter (fun z => u (insert y (A.erase z)) = -4)
  let S2 := A.filter (fun z => u (insert y₂ (A.erase z)) = -4)
  let Qpair : Finset (Fin 8) → Finset (Fin 8) := fun e => insert y (insert y₂ (A \ e))
  have hQpair_eq : ∀ x₀ ∈ A, ∀ z ∈ A.erase x₀,
      insert y (insert y₂ ((A.erase x₀).erase z)) = Qpair {x₀, z} := by
    intro x₀ hx₀ z hz
    ext w; simp only [Qpair, mem_insert, mem_erase, mem_sdiff, mem_singleton]
    tauto
  have hdeg : ∀ x₀ ∈ A,
      ((A.erase x₀).filter (fun z => u (Qpair {x₀, z}) = 4)).card =
        (if x₀ ∈ S1 then 1 else 0) + (if x₀ ∈ S2 then 1 else 0) := by
    intro x₀ hx₀
    have h22 := (dichotomy_22_a4 hA hV hx₀ hy hy₂ hy21.symm).1
    have hcongr : (A.erase x₀).filter (fun z => u (Qpair {x₀, z}) = 4) =
        (A.erase x₀).filter (fun z => u (insert y (insert y₂ ((A.erase x₀).erase z))) = 4) := by
      ext z; simp only [mem_filter]
      constructor
      · rintro ⟨hz, hu⟩; exact ⟨hz, by rw [hQpair_eq x₀ hx₀ z hz]; exact hu⟩
      · rintro ⟨hz, hu⟩; exact ⟨hz, by rw [← hQpair_eq x₀ hx₀ z hz]; exact hu⟩
    rw [hcongr, h22]
    simp only [S1, S2, mem_filter, hx₀, true_and]
  have hsum_deg : ∑ x₀ ∈ A, ((A.erase x₀).filter (fun z => u (Qpair {x₀, z}) = 4)).card =
      S1.card + S2.card := by
    rw [sum_congr rfl hdeg, sum_add_distrib]
    have h1 : ∑ x₀ ∈ A, (if x₀ ∈ S1 then 1 else 0) = S1.card := by
      rw [← card_filter]; congr 1; ext z; simp only [S1, mem_filter]; tauto
    have h2 : ∑ x₀ ∈ A, (if x₀ ∈ S2 then 1 else 0) = S2.card := by
      rw [← card_filter]; congr 1; ext z; simp only [S2, mem_filter]; tauto
    rw [h1, h2]
  have hdouble := sum_pair_indicator A (fun e => u (Qpair e) = 4)
  rw [hsum_deg] at hdouble
  have hS1c : S1.card = 3 := hSy1
  have hSy2 : S2.card = 3 := by
    rcases hd2.1 with h0 | h3
    · change S2.card = 0 at h0; omega
    · exact h3
  have hpos_pairs : ((A.powersetCard 2).filter (fun e => u (Qpair e) = 4)).card = 3 := by omega
  have hno_neg : ∀ e ∈ A.powersetCard 2, u (Qpair e) ≠ -2 := by
    intro e he
    have he' := mem_powersetCard.mp he
    have hmeet : (e ∩ S1).Nonempty := by
      have h1 : (e ∪ S1).card ≤ A.card := card_le_card (union_subset he'.1 (filter_subset _ _))
      have h2 := card_union_add_card_inter e S1
      exact card_pos.mp (by omega)
    obtain ⟨x₀, hx₀_inter⟩ := hmeet
    have hx₀_e : x₀ ∈ e := (mem_inter.mp hx₀_inter).1
    have hx₀_S1 : x₀ ∈ S1 := (mem_inter.mp hx₀_inter).2
    have hx₀_A : x₀ ∈ A := he'.1 hx₀_e
    have her : (e.erase x₀).card = 1 := by rw [card_erase_of_mem hx₀_e, he'.2]
    obtain ⟨z, hz⟩ := card_eq_one.mp her
    have hz_er : z ∈ e.erase x₀ := hz ▸ mem_singleton_self z
    have hzx : z ≠ x₀ := (mem_erase.mp hz_er).1
    have hz_e : z ∈ e := (mem_erase.mp hz_er).2
    have he_eq : e = {x₀, z} := by
      ext w; simp only [mem_insert, mem_singleton]
      constructor
      · intro hw; by_cases hwx : w = x₀
        · exact Or.inl hwx
        · have : w ∈ e.erase x₀ := mem_erase.mpr ⟨hwx, hw⟩
          rw [hz, mem_singleton] at this; exact Or.inr this
      · rintro (rfl | rfl); exact hx₀_e; exact hz_e
    have hc1 : 1 ≤ (if u (insert y (A.erase x₀)) = -4 then 1 else 0) +
                   (if u (insert y₂ (A.erase x₀)) = -4 then 1 else 0) := by
      have hux : u (insert y (A.erase x₀)) = -4 := (mem_filter.mp hx₀_S1).2
      simp [hux]
    have hneg0 := (dichotomy_22_a4 hA hV hx₀_A hy hy₂ hy21.symm).2 hc1
    have hemp := card_eq_zero.mp hneg0
    intro hbad
    have hz_in : z ∈ (A.erase x₀).filter (fun z => u (insert y (insert y₂ ((A.erase x₀).erase z))) = -2) := by
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨hzx, he'.1 hz_e⟩, ?_⟩
      rw [hQpair_eq x₀ hx₀_A z (mem_erase.mpr ⟨hzx, he'.1 hz_e⟩), ← he_eq]
      exact hbad
    rw [hemp] at hz_in; exact notMem_empty z hz_in
  let X6 := insert y (insert y₂ A)
  have hy_in2 : y ∉ insert y₂ A := by simp [hy21.symm, hy]
  have hX6c : X6.card = 6 := by rw [card_insert_of_notMem hy_in2, card_insert_of_notMem hy₂, hA]
  have hX6A : (X6 ∩ A).card = 4 := by
    have : X6 ∩ A = A := inter_eq_right.mpr (Subset.trans (subset_insert y₂ A) (subset_insert y _))
    rw [this, hA]
  have hX6Ac : (X6 ∩ Aᶜ).card = 2 := by have := card_inter_compl A X6; omega
  let T1 := A.image (fun z => insert y (A.erase z))
  let T2 := A.image (fun z => insert y₂ (A.erase z))
  let T12 := (A.powersetCard 2).image Qpair
  have hX6_part : X6.powersetCard 4 = {A} ∪ T1 ∪ T2 ∪ T12 := by
    ext R
    simp only [mem_powersetCard, mem_union, mem_singleton, T1, T2, T12, mem_image]
    constructor
    · rintro ⟨hRX, hRc⟩
      by_cases h1 : y ∈ R <;> by_cases h2 : y₂ ∈ R
      · right
        refine ⟨A \ R, ⟨sdiff_subset, ?_⟩, ?_⟩
        · have hRsub : R \ {y, y₂} ⊆ A := by
            intro w hw
            have hwR := (mem_sdiff.mp hw).1
            have hwn := (mem_sdiff.mp hw).2
            rcases mem_insert.mp (hRX hwR) with rfl | hw2
            · exact absurd (by simp) hwn
            · rcases mem_insert.mp hw2 with rfl | hwA
              · exact absurd (by simp) hwn
              · exact hwA
          have hRA_eq : R ∩ A = R \ {y, y₂} := by
            ext w; simp only [mem_inter, mem_sdiff, mem_insert, mem_singleton]
            constructor
            · rintro ⟨hwR, hwA⟩
              exact ⟨hwR, fun h => by rcases h with rfl | rfl; exact hy hwA; exact hy₂ hwA⟩
            · rintro ⟨hwR, hwn⟩
              exact ⟨hwR, hRsub (mem_sdiff.mpr ⟨hwR, by simpa using hwn⟩)⟩
          have hcard_R2 : (R \ {y, y₂}).card = 2 := by
            have hsub : ({y, y₂} : Finset (Fin 8)) ⊆ R := by
              intro w hw; rcases mem_insert.mp hw with rfl | h; exact h1; rw [mem_singleton.mp h]; exact h2
            rw [card_sdiff_of_subset hsub, hRc, card_pair hy21.symm]
          have hsd : A \ R = A \ (R ∩ A) := by ext w; simp only [mem_sdiff, mem_inter]; tauto
          rw [hsd, card_sdiff_of_subset inter_subset_right, hA, hRA_eq, hcard_R2]
        · ext w; simp only [Qpair, mem_insert, mem_sdiff]
          constructor
          · rintro (rfl | rfl | ⟨hwA, hwn⟩)
            · exact h1
            · exact h2
            · by_contra hwR; exact hwn ⟨hwA, hwR⟩
          · intro hwR
            rcases mem_insert.mp (hRX hwR) with rfl | hw2
            · exact Or.inl rfl
            · rcases mem_insert.mp hw2 with rfl | hwA
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr ⟨hwA, fun h => h.2 hwR⟩)
      · left; left; right
        have hRsub : R.erase y ⊆ A := by
          intro w hw
          have hne := (mem_erase.mp hw).1; have hwR := (mem_erase.mp hw).2
          rcases mem_insert.mp (hRX hwR) with rfl | hw2
          · exact absurd rfl hne
          · rcases mem_insert.mp hw2 with rfl | hwA
            · exact absurd hwR h2
            · exact hwA
        have hdiff : (A \ R.erase y).card = 1 := by
          rw [card_sdiff_of_subset hRsub, hA, card_erase_of_mem h1, hRc]
        obtain ⟨z, hz⟩ := card_eq_one.mp hdiff
        have hzA : z ∈ A := (mem_sdiff.mp (hz ▸ mem_singleton_self z)).1
        refine ⟨z, hzA, ?_⟩
        ext w; simp only [mem_insert, mem_erase]
        constructor
        · rintro (rfl | ⟨hwz, hwA⟩)
          · exact h1
          · by_contra hwR
            have : w ∈ A \ R.erase y := mem_sdiff.mpr ⟨hwA, fun h => hwR (mem_erase.mp h).2⟩
            rw [hz, mem_singleton] at this; exact hwz this
        · intro hwR
          by_cases hwy : w = y
          · exact Or.inl hwy
          · right
            have hwA : w ∈ A := hRsub (mem_erase.mpr ⟨hwy, hwR⟩)
            refine ⟨fun h => ?_, hwA⟩
            subst h
            exact (mem_sdiff.mp (hz ▸ mem_singleton_self w)).2 (mem_erase.mpr ⟨hwy, hwR⟩)
      · left; right
        have hRsub : R.erase y₂ ⊆ A := by
          intro w hw
          have hne := (mem_erase.mp hw).1; have hwR := (mem_erase.mp hw).2
          rcases mem_insert.mp (hRX hwR) with rfl | hw2
          · exact absurd hwR h1
          · rcases mem_insert.mp hw2 with rfl | hwA
            · exact absurd rfl hne
            · exact hwA
        have hdiff : (A \ R.erase y₂).card = 1 := by
          rw [card_sdiff_of_subset hRsub, hA, card_erase_of_mem h2, hRc]
        obtain ⟨z, hz⟩ := card_eq_one.mp hdiff
        have hzA : z ∈ A := (mem_sdiff.mp (hz ▸ mem_singleton_self z)).1
        refine ⟨z, hzA, ?_⟩
        ext w; simp only [mem_insert, mem_erase]
        constructor
        · rintro (rfl | ⟨hwz, hwA⟩)
          · exact h2
          · by_contra hwR
            have : w ∈ A \ R.erase y₂ := mem_sdiff.mpr ⟨hwA, fun h => hwR (mem_erase.mp h).2⟩
            rw [hz, mem_singleton] at this; exact hwz this
        · intro hwR
          by_cases hwy : w = y₂
          · exact Or.inl hwy
          · right
            have hwA : w ∈ A := hRsub (mem_erase.mpr ⟨hwy, hwR⟩)
            refine ⟨fun h => ?_, hwA⟩
            subst h
            exact (mem_sdiff.mp (hz ▸ mem_singleton_self w)).2 (mem_erase.mpr ⟨hwy, hwR⟩)
      · left; left; left
        have hRA : R ⊆ A := by
          intro w hw
          rcases mem_insert.mp (hRX hw) with rfl | hw2
          · exact absurd hw h1
          · rcases mem_insert.mp hw2 with rfl | hwA
            · exact absurd hw h2
            · exact hwA
        exact eq_of_subset_of_card_le hRA (by omega)
    · rintro (((hRA | ⟨z, hzA, hRz⟩) | ⟨z, hzA, hRz⟩) | ⟨e, he, hRe⟩)
      · rw [hRA]; exact ⟨Subset.trans (subset_insert y₂ A) (subset_insert y _), hA⟩
      · rw [← hRz]; refine ⟨fun w hw => ?_, ?_⟩
        · rcases mem_insert.mp hw with hwy | hw'
          · rw [hwy]; exact mem_insert_self y _
          · exact mem_insert_of_mem (mem_insert_of_mem (mem_of_mem_erase hw'))
        · rw [card_insert_of_notMem (fun h => hy (mem_of_mem_erase h)), card_erase_of_mem hzA, hA]
      · rw [← hRz]; refine ⟨fun w hw => ?_, ?_⟩
        · rcases mem_insert.mp hw with hwy2 | hw'
          · rw [hwy2]; exact mem_insert_of_mem (mem_insert_self y₂ _)
          · exact mem_insert_of_mem (mem_insert_of_mem (mem_of_mem_erase hw'))
        · rw [card_insert_of_notMem (fun h => hy₂ (mem_of_mem_erase h)), card_erase_of_mem hzA, hA]
      · rw [← hRe]; have he' := he
        refine ⟨fun w hw => ?_, ?_⟩
        · rcases mem_insert.mp hw with hwy | hw2
          · rw [hwy]; exact mem_insert_self y _
          · rcases mem_insert.mp hw2 with hwy2 | hws
            · rw [hwy2]; exact mem_insert_of_mem (mem_insert_self y₂ _)
            · exact mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mp hws).1)
        · have hy_s : y ∉ insert y₂ (A \ e) := by simp [hy21.symm, hy]
          have hy2_s : y₂ ∉ A \ e := fun h => hy₂ (mem_sdiff.mp h).1
          rw [card_insert_of_notMem hy_s, card_insert_of_notMem hy2_s, card_sdiff_of_subset he'.1, hA, he'.2]
  have hmem_T1 : ∀ R ∈ T1, y ∈ R ∧ y₂ ∉ R := by
    rintro R hR; rcases mem_image.mp hR with ⟨z, _, rfl⟩
    exact ⟨mem_insert_self y _, by simp [hy21, hy₂]⟩
  have hmem_T2 : ∀ R ∈ T2, y ∉ R ∧ y₂ ∈ R := by
    rintro R hR; rcases mem_image.mp hR with ⟨z, _, rfl⟩
    exact ⟨by simp [hy21.symm, hy], mem_insert_self y₂ _⟩
  have hmem_T12 : ∀ R ∈ T12, y ∈ R ∧ y₂ ∈ R := by
    rintro R hR; rcases mem_image.mp hR with ⟨e, _, rfl⟩
    exact ⟨mem_insert_self y _, mem_insert_of_mem (mem_insert_self y₂ _)⟩
  have hd_A_T1 : Disjoint ({A} : Finset (Finset (Fin 8))) T1 := by
    rw [disjoint_left]; intro R h1 h2; rw [mem_singleton.mp h1] at h2; exact hy (hmem_T1 A h2).1
  have hd_AT1_T2 : Disjoint ({A} ∪ T1) T2 := by
    rw [disjoint_left]; intro R h1 h2
    rcases mem_union.mp h1 with hA' | hT1
    · rw [mem_singleton.mp hA'] at h2; exact hy₂ (hmem_T2 A h2).2
    · exact (hmem_T1 R hT1).2 (hmem_T2 R h2).2
  have hd_all_T12 : Disjoint ({A} ∪ T1 ∪ T2) T12 := by
    rw [disjoint_left]; intro R h1 h2
    rcases mem_union.mp h1 with h1' | hT2
    · rcases mem_union.mp h1' with hA' | hT1
      · rw [mem_singleton.mp hA'] at h2; exact hy (hmem_T12 A h2).1
      · exact (hmem_T1 R hT1).2 (hmem_T12 R h2).2
    · exact (hmem_T2 R hT2).1 (hmem_T12 R h2).1
  have hinj1 : Set.InjOn (fun z => insert y (A.erase z)) (A : Set (Fin 8)) := by
    intro a ha b hb hab
    dsimp only at hab
    by_contra hne
    have : a ∈ insert y (A.erase b) := mem_insert_of_mem (mem_erase.mpr ⟨hne, ha⟩)
    rw [← hab] at this
    rcases mem_insert.mp this with rfl | h
    · exact hy ha
    · exact (mem_erase.mp h).1 rfl
  have hinj2 : Set.InjOn (fun z => insert y₂ (A.erase z)) (A : Set (Fin 8)) := by
    intro a ha b hb hab
    dsimp only at hab
    by_contra hne
    have : a ∈ insert y₂ (A.erase b) := mem_insert_of_mem (mem_erase.mpr ⟨hne, ha⟩)
    rw [← hab] at this
    rcases mem_insert.mp this with rfl | h
    · exact hy₂ ha
    · exact (mem_erase.mp h).1 rfl
  have hinj12 : Set.InjOn Qpair ((A.powersetCard 2) : Set (Finset (Fin 8))) := by
    intro e1 he1 e2 he2 heq
    have h1 := (mem_powersetCard.mp he1).1
    have h2 := (mem_powersetCard.mp he2).1
    ext w
    have hmem : w ∈ Qpair e1 ↔ w ∈ Qpair e2 := by rw [heq]
    simp only [Qpair, mem_insert, mem_sdiff] at hmem
    constructor
    · intro hw1
      by_contra hw2
      have hwA : w ∈ A := h1 hw1
      have : w = y ∨ w = y₂ ∨ w ∈ A ∧ w ∉ e2 := Or.inr (Or.inr ⟨hwA, hw2⟩)
      rcases hmem.mpr this with rfl | rfl | ⟨_, hn1⟩
      · exact hy hwA
      · exact hy₂ hwA
      · exact hn1 hw1
    · intro hw2
      by_contra hw1
      have hwA : w ∈ A := h2 hw2
      have : w = y ∨ w = y₂ ∨ w ∈ A ∧ w ∉ e1 := Or.inr (Or.inr ⟨hwA, hw1⟩)
      rcases hmem.mp this with rfl | rfl | ⟨_, hn2⟩
      · exact hy hwA
      · exact hy₂ hwA
      · exact hn2 hw2
  have hsum_T1u : ∑ R ∈ T1, u R = -12 := by
    rw [sum_image hinj1]
    have hsplit : ∑ z ∈ A, u (insert y (A.erase z)) =
        ∑ z ∈ S1, u (insert y (A.erase z)) + ∑ z ∈ A \ S1, u (insert y (A.erase z)) := by
      rw [← sum_union sdiff_disjoint.symm, union_sdiff_of_subset (filter_subset _ _)]
    rw [hsplit]
    have h1 : ∑ z ∈ S1, u (insert y (A.erase z)) = ∑ _z ∈ S1, (-4 : ℤ) :=
      sum_congr rfl fun z hz => (mem_filter.mp hz).2
    have h2 : ∑ z ∈ A \ S1, u (insert y (A.erase z)) = ∑ _z ∈ A \ S1, (0 : ℤ) := by
      refine sum_congr rfl fun z hz => ?_
      have hzA := (mem_sdiff.mp hz).1; have hzn := (mem_sdiff.mp hz).2
      rcases hd1.2 z hzA with ⟨hin, _, _⟩ | ⟨_, hu0, _⟩
      · exact absurd hin hzn
      · exact hu0
    rw [h1, h2, sum_const, sum_const, hS1c]; norm_num
  have hsum_T1v : ∑ R ∈ T1, v R = 6 := by
    rw [sum_image hinj1]
    have hsplit : ∑ z ∈ A, v (insert y (A.erase z)) =
        ∑ z ∈ S1, v (insert y (A.erase z)) + ∑ z ∈ A \ S1, v (insert y (A.erase z)) := by
      rw [← sum_union sdiff_disjoint.symm, union_sdiff_of_subset (filter_subset _ _)]
    rw [hsplit]
    have h1 : ∑ z ∈ S1, v (insert y (A.erase z)) = ∑ _z ∈ S1, (2 : ℤ) := by
      refine sum_congr rfl fun z hz => ?_
      have hzA := (mem_filter.mp hz).1
      rcases hd1.2 z hzA with ⟨_, _, hv2⟩ | ⟨hnot, _, _⟩
      · exact hv2
      · exact absurd hz hnot
    have h2 : ∑ z ∈ A \ S1, v (insert y (A.erase z)) = ∑ _z ∈ A \ S1, (0 : ℤ) := by
      refine sum_congr rfl fun z hz => ?_
      have hzA := (mem_sdiff.mp hz).1; have hzn := (mem_sdiff.mp hz).2
      rcases hd1.2 z hzA with ⟨hin, _, _⟩ | ⟨_, _, hv0⟩
      · exact absurd hin hzn
      · exact hv0
    rw [h1, h2, sum_const, sum_const, hS1c]; norm_num
  have hsum_T2u : ∑ R ∈ T2, u R = -12 := by
    rw [sum_image hinj2]
    have hsplit : ∑ z ∈ A, u (insert y₂ (A.erase z)) =
        ∑ z ∈ S2, u (insert y₂ (A.erase z)) + ∑ z ∈ A \ S2, u (insert y₂ (A.erase z)) := by
      rw [← sum_union sdiff_disjoint.symm, union_sdiff_of_subset (filter_subset _ _)]
    rw [hsplit]
    have h1 : ∑ z ∈ S2, u (insert y₂ (A.erase z)) = ∑ _z ∈ S2, (-4 : ℤ) :=
      sum_congr rfl fun z hz => (mem_filter.mp hz).2
    have h2 : ∑ z ∈ A \ S2, u (insert y₂ (A.erase z)) = ∑ _z ∈ A \ S2, (0 : ℤ) := by
      refine sum_congr rfl fun z hz => ?_
      have hzA := (mem_sdiff.mp hz).1; have hzn := (mem_sdiff.mp hz).2
      rcases hd2.2 z hzA with ⟨hin, _, _⟩ | ⟨_, hu0, _⟩
      · exact absurd hin hzn
      · exact hu0
    rw [h1, h2, sum_const, sum_const, hSy2]; norm_num
  have hsum_T2v : ∑ R ∈ T2, v R = 6 := by
    rw [sum_image hinj2]
    have hsplit : ∑ z ∈ A, v (insert y₂ (A.erase z)) =
        ∑ z ∈ S2, v (insert y₂ (A.erase z)) + ∑ z ∈ A \ S2, v (insert y₂ (A.erase z)) := by
      rw [← sum_union sdiff_disjoint.symm, union_sdiff_of_subset (filter_subset _ _)]
    rw [hsplit]
    have h1 : ∑ z ∈ S2, v (insert y₂ (A.erase z)) = ∑ _z ∈ S2, (2 : ℤ) := by
      refine sum_congr rfl fun z hz => ?_
      have hzA := (mem_filter.mp hz).1
      rcases hd2.2 z hzA with ⟨_, _, hv2⟩ | ⟨hnot, _, _⟩
      · exact hv2
      · exact absurd hz hnot
    have h2 : ∑ z ∈ A \ S2, v (insert y₂ (A.erase z)) = ∑ _z ∈ A \ S2, (0 : ℤ) := by
      refine sum_congr rfl fun z hz => ?_
      have hzA := (mem_sdiff.mp hz).1; have hzn := (mem_sdiff.mp hz).2
      rcases hd2.2 z hzA with ⟨hin, _, _⟩ | ⟨_, _, hv0⟩
      · exact absurd hin hzn
      · exact hv0
    rw [h1, h2, sum_const, sum_const, hSy2]; norm_num
  let P4 := (A.powersetCard 2).filter (fun e => u (Qpair e) = 4)
  have hP4c : P4.card = 3 := hpos_pairs
  have hsum_T12u : ∑ R ∈ T12, u R = 12 := by
    rw [sum_image hinj12]
    have hsplit : ∑ e ∈ A.powersetCard 2, u (Qpair e) =
        ∑ e ∈ P4, u (Qpair e) + ∑ e ∈ A.powersetCard 2 \ P4, u (Qpair e) := by
      rw [← sum_union sdiff_disjoint.symm, union_sdiff_of_subset (filter_subset _ _)]
    rw [hsplit]
    have h1 : ∑ e ∈ P4, u (Qpair e) = ∑ _e ∈ P4, (4 : ℤ) :=
      sum_congr rfl fun e he => (mem_filter.mp he).2
    have h2 : ∑ e ∈ A.powersetCard 2 \ P4, u (Qpair e) = ∑ _e ∈ A.powersetCard 2 \ P4, (0 : ℤ) := by
      refine sum_congr rfl fun e he => ?_
      have heP := (mem_sdiff.mp he).1; have hn4 := (mem_sdiff.mp he).2
      have he' := mem_powersetCard.mp heP
      have hQc : (Qpair e).card = 4 := by
        have hy_s : y ∉ insert y₂ (A \ e) := by simp [hy21.symm, hy]
        have hy2_s : y₂ ∉ A \ e := fun h => hy₂ (mem_sdiff.mp h).1
        rw [card_insert_of_notMem hy_s, card_insert_of_notMem hy2_s, card_sdiff_of_subset he'.1, hA, he'.2]
      have hQA : (Qpair e ∩ A).card = 2 := by
        have : Qpair e ∩ A = A \ e := by
          ext z; simp only [Qpair, mem_inter, mem_insert, mem_sdiff]
          constructor
          · rintro ⟨rfl | rfl | ⟨hzA, hze⟩, hzA'⟩
            · exact absurd hzA' hy
            · exact absurd hzA' hy₂
            · exact ⟨hzA, hze⟩
          · rintro ⟨hzA, hze⟩; exact ⟨Or.inr (Or.inr ⟨hzA, hze⟩), hzA⟩
        rw [this, card_sdiff_of_subset he'.1, hA, he'.2]
      rcases uv_22_values hV hQc hQA with ⟨hm2, _⟩ | ⟨hu0, _⟩ | ⟨h4, _⟩
      · exact absurd hm2 (hno_neg e heP)
      · exact hu0
      · exact absurd (mem_filter.mpr ⟨heP, h4⟩) hn4
    rw [h1, h2, sum_const, sum_const, hP4c]; norm_num
  have hsum_T12v : ∑ R ∈ T12, v R = -6 := by
    rw [sum_image hinj12]
    have hsplit : ∑ e ∈ A.powersetCard 2, v (Qpair e) =
        ∑ e ∈ P4, v (Qpair e) + ∑ e ∈ A.powersetCard 2 \ P4, v (Qpair e) := by
      rw [← sum_union sdiff_disjoint.symm, union_sdiff_of_subset (filter_subset _ _)]
    rw [hsplit]
    have h1 : ∑ e ∈ P4, v (Qpair e) = ∑ _e ∈ P4, (-2 : ℤ) := by
      refine sum_congr rfl fun e he => ?_
      have heP := (mem_filter.mp he).1; have h4 := (mem_filter.mp he).2
      have he' := mem_powersetCard.mp heP
      have hQc : (Qpair e).card = 4 := by
        have hy_s : y ∉ insert y₂ (A \ e) := by simp [hy21.symm, hy]
        have hy2_s : y₂ ∉ A \ e := fun h => hy₂ (mem_sdiff.mp h).1
        rw [card_insert_of_notMem hy_s, card_insert_of_notMem hy2_s, card_sdiff_of_subset he'.1, hA, he'.2]
      have hQA : (Qpair e ∩ A).card = 2 := by
        have : Qpair e ∩ A = A \ e := by
          ext z; simp only [Qpair, mem_inter, mem_insert, mem_sdiff]
          constructor
          · rintro ⟨rfl | rfl | ⟨hzA, hze⟩, hzA'⟩
            · exact absurd hzA' hy
            · exact absurd hzA' hy₂
            · exact ⟨hzA, hze⟩
          · rintro ⟨hzA, hze⟩; exact ⟨Or.inr (Or.inr ⟨hzA, hze⟩), hzA⟩
        rw [this, card_sdiff_of_subset he'.1, hA, he'.2]
      rcases uv_22_values hV hQc hQA with ⟨hm2, _⟩ | ⟨hu0, _⟩ | ⟨_, hvm2⟩
      · omega
      · omega
      · exact hvm2
    have h2 : ∑ e ∈ A.powersetCard 2 \ P4, v (Qpair e) = ∑ _e ∈ A.powersetCard 2 \ P4, (0 : ℤ) := by
      refine sum_congr rfl fun e he => ?_
      have heP := (mem_sdiff.mp he).1; have hn4 := (mem_sdiff.mp he).2
      have he' := mem_powersetCard.mp heP
      have hQc : (Qpair e).card = 4 := by
        have hy_s : y ∉ insert y₂ (A \ e) := by simp [hy21.symm, hy]
        have hy2_s : y₂ ∉ A \ e := fun h => hy₂ (mem_sdiff.mp h).1
        rw [card_insert_of_notMem hy_s, card_insert_of_notMem hy2_s, card_sdiff_of_subset he'.1, hA, he'.2]
      have hQA : (Qpair e ∩ A).card = 2 := by
        have : Qpair e ∩ A = A \ e := by
          ext z; simp only [Qpair, mem_inter, mem_insert, mem_sdiff]
          constructor
          · rintro ⟨rfl | rfl | ⟨hzA, hze⟩, hzA'⟩
            · exact absurd hzA' hy
            · exact absurd hzA' hy₂
            · exact ⟨hzA, hze⟩
          · rintro ⟨hzA, hze⟩; exact ⟨Or.inr (Or.inr ⟨hzA, hze⟩), hzA⟩
        rw [this, card_sdiff_of_subset he'.1, hA, he'.2]
      rcases uv_22_values hV hQc hQA with ⟨hm2, _⟩ | ⟨_, hv0⟩ | ⟨h4, _⟩
      · exact absurd hm2 (hno_neg e heP)
      · exact hv0
      · exact absurd (mem_filter.mpr ⟨heP, h4⟩) hn4
    rw [h1, h2, sum_const, sum_const, hP4c]; norm_num
  have hmul6 := (hV X6).2.2.1
  have hF6 : F 4 A u X6 = 4 := by
    unfold F
    rw [hX6A, hX6_part, sum_union hd_all_T12, sum_union hd_AT1_T2, sum_union hd_A_T1,
      sum_singleton, (u_v_A_eq_zero hA hV).1, hsum_T1u, hsum_T2u, hsum_T12u]
    norm_num
  have hG6 : G 4 A v X6 = 10 := by
    unfold G
    rw [hX6Ac, hX6_part, sum_union hd_all_T12, sum_union hd_AT1_T2, sum_union hd_A_T1,
      sum_singleton, (u_v_A_eq_zero hA hV).2, hsum_T1v, hsum_T2v, hsum_T12v]
    norm_num
  rw [hF6, hG6, hX6c] at hmul6
  norm_num at hmul6

/-- Step 4 at a = 4: every 4-set T has u T = 0 ∧ v T = 0. -/
theorem all_zero_of_a_eq_four {A : Finset (Fin 8)} {u v : Finset (Fin 8) → ℤ}
    (hA : A.card = 4) (hV : Valid 4 A u v) {T : Finset (Fin 8)} (hT : T.card = 4) :
    u T = 0 ∧ v T = 0 := by
  have hle : (T ∩ A).card ≤ 4 := le_trans (card_le_card inter_subset_left) (by omega)
  have hcases : (T ∩ A).card = 0 ∨ (T ∩ A).card = 1 ∨ (T ∩ A).card = 2 ∨
                (T ∩ A).card = 3 ∨ (T ∩ A).card = 4 := by omega
  rcases hcases with h0 | h1 | h2 | h3 | h4
  · have hTAc : (T ∩ Aᶜ).card = 4 := by have := card_inter_compl A T; omega
    have hsub : T ⊆ Aᶜ := by
      have h1 : T ∩ Aᶜ = T := eq_of_subset_of_card_le inter_subset_left (by omega)
      rw [← h1]; exact inter_subset_right
    have heq : T = Aᶜ := eq_of_subset_of_card_le hsub (by rw [card_Ac4 hA, hT])
    rw [heq]; exact u_v_Ac_eq_zero hA hV
  · have hTAc : (T ∩ Aᶜ).card = 3 := by have := card_inter_compl A T; omega
    have hAc4 : Aᶜ.card = 4 := card_Ac4 hA
    obtain ⟨x, hx⟩ := card_eq_one.mp h1
    have hxT : x ∈ T := (mem_inter.mp (hx ▸ mem_singleton_self x)).1
    have hxA : x ∈ A := (mem_inter.mp (hx ▸ mem_singleton_self x)).2
    have hdiff : (Aᶜ \ T).card = 1 := by
      have : Aᶜ \ T = Aᶜ \ (T ∩ Aᶜ) := by ext z; simp only [mem_sdiff, mem_inter]; tauto
      rw [this, card_sdiff_of_subset inter_subset_right, hAc4, hTAc]
    obtain ⟨y, hy⟩ := card_eq_one.mp hdiff
    have hyAc : y ∈ Aᶜ := (mem_sdiff.mp (hy ▸ mem_singleton_self y)).1
    have hTeq : T = insert x (Aᶜ.erase y) := by
      ext z; simp only [mem_insert, mem_erase]
      constructor
      · intro hzT
        by_cases hzA : z ∈ A
        · have : z ∈ T ∩ A := mem_inter.mpr ⟨hzT, hzA⟩
          rw [hx, mem_singleton] at this; exact Or.inl this
        · right
          have hzAc : z ∈ Aᶜ := mem_compl.mpr hzA
          refine ⟨fun h => ?_, hzAc⟩
          subst h; exact (mem_sdiff.mp (hy ▸ mem_singleton_self z)).2 hzT
      · rintro (rfl | ⟨hzy, hzAc⟩)
        · exact hxT
        · by_contra hzT
          have : z ∈ Aᶜ \ T := mem_sdiff.mpr ⟨hzAc, hzT⟩
          rw [hy, mem_singleton] at this; exact hzy this
    have hsym := uv_31_eq_zero_a4 hAc4 (valid_symm hV) (by simpa using hxA) hyAc
    rw [hTeq]; exact ⟨hsym.2, hsym.1⟩
  · have hTAc : (T ∩ Aᶜ).card = 2 := by have := card_inter_compl A T; omega
    have hnot4 : ∀ {A' : Finset (Fin 8)} {u' v' : Finset (Fin 8) → ℤ},
        A'.card = 4 → Valid 4 A' u' v' → ∀ {Q : Finset (Fin 8)},
        Q.card = 4 → (Q ∩ A').card = 2 → u' Q ≠ 4 := by
      intro A' u' v' hA' hV' Q hQ hQA'
      have hQAc' : (Q ∩ A'ᶜ).card = 2 := by have := card_inter_compl A' Q; omega
      have hdiffA : (A' \ Q).card = 2 := by
        have : A' \ Q = A' \ (Q ∩ A') := by ext z; simp only [mem_sdiff, mem_inter]; tauto
        rw [this, card_sdiff_of_subset inter_subset_right, hA', hQA']
      obtain ⟨x₀, x₁, hx01, hpairA⟩ := card_eq_two.mp hdiffA
      have hx0_sdiff : x₀ ∈ A' \ Q := by rw [hpairA]; simp
      have hx1_sdiff : x₁ ∈ A' \ Q := by rw [hpairA]; simp
      have hx₀A : x₀ ∈ A' := (mem_sdiff.mp hx0_sdiff).1
      have hx₁A : x₁ ∈ A' := (mem_sdiff.mp hx1_sdiff).1
      obtain ⟨y₁, y₂, hy12, hpairAc⟩ := card_eq_two.mp hQAc'
      have hy1_inter : y₁ ∈ Q ∩ A'ᶜ := by rw [hpairAc]; simp
      have hy2_inter : y₂ ∈ Q ∩ A'ᶜ := by rw [hpairAc]; simp
      have hy₁ : y₁ ∉ A' := mem_compl.mp (mem_inter.mp hy1_inter).2
      have hy₂ : y₂ ∉ A' := mem_compl.mp (mem_inter.mp hy2_inter).2
      have hQeq : Q = insert y₁ (insert y₂ ((A'.erase x₀).erase x₁)) := by
        ext z; simp only [mem_insert, mem_erase]
        constructor
        · intro hzQ
          by_cases hzA : z ∈ A'
          · right; right
            have hzx0 : z ≠ x₀ := by rintro rfl; exact (mem_sdiff.mp hx0_sdiff).2 hzQ
            have hzx1 : z ≠ x₁ := by rintro rfl; exact (mem_sdiff.mp hx1_sdiff).2 hzQ
            exact ⟨hzx1, hzx0, hzA⟩
          · have : z ∈ Q ∩ A'ᶜ := mem_inter.mpr ⟨hzQ, mem_compl.mpr hzA⟩
            rw [hpairAc] at this
            rcases mem_insert.mp this with rfl | h
            · exact Or.inl rfl
            · exact Or.inr (Or.inl (mem_singleton.mp h))
        · rintro (rfl | rfl | ⟨hzx1, hzx0, hzA⟩)
          · exact (mem_inter.mp hy1_inter).1
          · exact (mem_inter.mp hy2_inter).1
          · by_contra hzQ
            have : z ∈ A' \ Q := mem_sdiff.mpr ⟨hzA, hzQ⟩
            rw [hpairA] at this
            rcases mem_insert.mp this with rfl | h
            · exact hzx0 rfl
            · exact hzx1 (mem_singleton.mp h)
      have hc0 : (if u' (insert y₁ (A'.erase x₀)) = -4 then 1 else 0) +
                 (if u' (insert y₂ (A'.erase x₀)) = -4 then 1 else 0) = 0 := by
        rw [(uv_31_eq_zero_a4 hA' hV' hy₁ hx₀A).1, (uv_31_eq_zero_a4 hA' hV' hy₂ hx₀A).1]
        norm_num
      have hpos0 := (dichotomy_22_a4 hA' hV' hx₀A hy₁ hy₂ hy12).1
      rw [hc0] at hpos0
      have hemp := card_eq_zero.mp hpos0
      intro hu4
      have hx₁_in : x₁ ∈ (A'.erase x₀).filter
          (fun x => u' (insert y₁ (insert y₂ ((A'.erase x₀).erase x))) = 4) := by
        refine mem_filter.mpr ⟨mem_erase.mpr ⟨hx01.symm, hx₁A⟩, ?_⟩
        rw [← hQeq]; exact hu4
      rw [hemp] at hx₁_in; exact notMem_empty x₁ hx₁_in
    have h1 := hnot4 hA hV hT h2
    have h2' := hnot4 (card_Ac4 hA) (valid_symm hV) hT hTAc
    rcases uv_22_values hV hT h2 with ⟨_, hv4⟩ | ⟨hu0, hv0⟩ | ⟨hu4, _⟩
    · exact absurd hv4 h2'
    · exact ⟨hu0, hv0⟩
    · exact absurd hu4 h1
  · have hTAc : (T ∩ Aᶜ).card = 1 := by have := card_inter_compl A T; omega
    obtain ⟨y, hy⟩ := card_eq_one.mp hTAc
    have hyT : y ∈ T := (mem_inter.mp (hy ▸ mem_singleton_self y)).1
    have hyA : y ∉ A := mem_compl.mp (mem_inter.mp (hy ▸ mem_singleton_self y)).2
    have hdiff : (A \ T).card = 1 := by
      have : A \ T = A \ (T ∩ A) := by ext z; simp only [mem_sdiff, mem_inter]; tauto
      rw [this, card_sdiff_of_subset inter_subset_right, hA, h3]
    obtain ⟨x, hx⟩ := card_eq_one.mp hdiff
    have hxA : x ∈ A := (mem_sdiff.mp (hx ▸ mem_singleton_self x)).1
    have hTeq : T = insert y (A.erase x) := by
      ext z; simp only [mem_insert, mem_erase]
      constructor
      · intro hzT
        by_cases hzA : z ∈ A
        · right; refine ⟨fun h => ?_, hzA⟩
          subst h; exact (mem_sdiff.mp (hx ▸ mem_singleton_self z)).2 hzT
        · have : z ∈ T ∩ Aᶜ := mem_inter.mpr ⟨hzT, mem_compl.mpr hzA⟩
          rw [hy, mem_singleton] at this; exact Or.inl this
      · rintro (rfl | ⟨hzx, hzA⟩)
        · exact hyT
        · by_contra hzT
          have : z ∈ A \ T := mem_sdiff.mpr ⟨hzA, hzT⟩
          rw [hx, mem_singleton] at this; exact hzx this
    rw [hTeq]; exact uv_31_eq_zero_a4 hA hV hyA hxA
  · have hsub : T ⊆ A := by
      have h1 : T ∩ A = T := eq_of_subset_of_card_le inter_subset_left (by omega)
      rw [← h1]; exact inter_subset_right
    have heq : T = A := eq_of_subset_of_card_le hsub (by rw [hA, hT])
    rw [heq]; exact u_v_A_eq_zero hA hV

/-- Complete proof of pnp row d3cc2a9dd8f7 at a = 4. -/
theorem no_neg_u_of_a_eq_four (A : Finset (Fin 8)) (u v : Finset (Fin 8) → ℤ)
    (hA : A.card = 4) (hV : Valid 4 A u v)
    (T : Finset (Fin 8)) (hT : T.card = 4) (_ : ¬ T ⊆ A) (hu : u T < 0) : False := by
  have h0 := (all_zero_of_a_eq_four hA hV hT).1
  omega

end BalancedPolyFour

#print axioms BalancedPolyFour.linear_cancel_pair
#print axioms BalancedPolyFour.dichotomy_31_a4
#print axioms BalancedPolyFour.dichotomy_22_a4
#print axioms BalancedPolyFour.all_zero_of_a_eq_four
#print axioms BalancedPolyFour.no_neg_u_of_a_eq_four
