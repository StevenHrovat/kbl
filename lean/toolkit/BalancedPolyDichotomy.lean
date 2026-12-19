import Mathlib

/-!
# Balanced multilinear factor rigidity dichotomy and the a = 3 case (toward d3cc2a9dd8f7)

Toolkit brick 2jc extending brick 2ja (BalancedPolyFactor.lean) for row d3cc2a9dd8f7
(piece 4 of 4 of certified cut 584ac8c5435e, L2 t0 30p, defs none).

Given 3 ≤ a, A : Finset (Fin (2 * a)) with A.card = a, and u v : Finset (Fin (2 * a)) → ℤ
satisfying Valid a A u v:
- F_G_eq_pow_two: every F X and G X is an exact power of 2.
- inter_Ac_eq_one_param: exact exponent parameterization for a-sets meeting Aᶜ in 1 element.
- dichotomy_insert_Ac (all a ≥ 3): for every y ∉ A, letting R x := insert y (A.erase x)
  for x ∈ A and S := A.filter (fun x => u (R x) ≠ 0), either
  (∀ x ∈ A, u (R x) = 0 ∧ v (R x) = 0) or
  (S.card = 3 ∧ ∀ x ∈ S, u (R x) = -((2 : ℤ) ^ (a - 2)) ∧ v (R x) = 2).
- dichotomy_insert_A (all a ≥ 3): symmetric dichotomy on insert x Aᶜ for every x ∈ A.
- no_neg_u_of_a_eq_three: complete proof of row d3cc2a9dd8f7 for a = 3
  (any 3-set T ⊈ A with u T < 0 forces F X = 2, G X = 10 on a 5-set X = A ∪ {b0, b1},
  contradicting F X * G X = 32).

Break attempt: at a = 3, setting u = -2, v = 2 on all nine (2,1)-sets and u = 2, v = -2 on
all nine (1,2)-sets satisfies Valid on every subset X with X.card ≤ 4; a 5-set
(a + 2 elements) is genuinely required to reach contradiction.
Created with AI assistance.
-/

namespace BalancedPolyDichotomy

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

lemma valid_symm (a : ℕ) (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ)
    (hV : Valid a A u v) : Valid a Aᶜ v u := by
  intro X
  obtain ⟨hF, hG, hmul, hF1, hG1⟩ := hV X
  have hF' : F a Aᶜ v X = G a A v X := rfl
  have hG' : G a Aᶜ u X = F a A u X := by simp [G, F, compl_compl]
  rw [hF', hG', mul_comm, compl_compl]
  exact ⟨hG, hF, hmul, hG1, hF1⟩

lemma card_Ac (a : ℕ) (A : Finset (Fin (2 * a))) (hA : A.card = a) : Aᶜ.card = a := by
  have := Finset.card_compl A
  simp only [Fintype.card_fin] at this
  omega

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

lemma F_eq_of_card_eq (a : ℕ) (A : Finset (Fin (2 * a))) (u : Finset (Fin (2 * a)) → ℤ)
    (R : Finset (Fin (2 * a))) (hR : R.card = a) :
    F a A u R = (2 : ℤ) ^ (R ∩ A).card + u R := by
  simp [F, powersetCard_self_eq a R hR]

lemma G_eq_of_card_eq (a : ℕ) (A : Finset (Fin (2 * a))) (v : Finset (Fin (2 * a)) → ℤ)
    (R : Finset (Fin (2 * a))) (hR : R.card = a) :
    G a A v R = (2 : ℤ) ^ (R ∩ Aᶜ).card + v R := by
  simp [G, powersetCard_self_eq a R hR]

lemma u_A_eq_zero (a : ℕ) (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ)
    (hA : A.card = a) (hV : Valid a A u v) : u A = 0 := by
  obtain ⟨_, _, hmul, _, hG1⟩ := hV A
  have hG : G a A v A = 1 := hG1.mpr Finset.Subset.rfl
  rw [hG, mul_one, hA, F_eq_of_card_eq a A u A hA, Finset.inter_self, hA] at hmul
  linarith

lemma v_A_eq_zero (a : ℕ) (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ)
    (hA : A.card = a) (hV : Valid a A u v) : v A = 0 := by
  obtain ⟨_, _, _, _, hG1⟩ := hV A
  have hG : G a A v A = 1 := hG1.mpr Finset.Subset.rfl
  rw [G_eq_of_card_eq a A v A hA] at hG
  have h0 : A ∩ Aᶜ = ∅ := by ext x; simp
  rw [h0, Finset.card_empty, pow_zero] at hG
  linarith

theorem int_mul_eq_pow_two {x y : ℤ} {n : ℕ} (hx : 0 < x) (_hy : 0 < y)
    (hxy : x * y = (2 : ℤ) ^ n) :
    ∃ k ≤ n, x = (2 : ℤ) ^ k ∧ y = (2 : ℤ) ^ (n - k) := by
  have hnat : x.natAbs * y.natAbs = 2 ^ n := by
    have := congrArg Int.natAbs hxy
    simp only [Int.natAbs_mul, Int.natAbs_pow] at this
    exact this
  have hdvd : x.natAbs ∣ 2 ^ n := ⟨y.natAbs, hnat.symm⟩
  obtain ⟨k, hk, hxk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  have hx_eq : x = (2 : ℤ) ^ k := by
    have h1 : (x.natAbs : ℤ) = x := Int.natAbs_of_nonneg (le_of_lt hx)
    rw [← h1, hxk]; norm_cast
  have hy_eq : y = (2 : ℤ) ^ (n - k) := by
    rw [hx_eq] at hxy
    have h2 : (2 : ℤ) ^ k * (2 : ℤ) ^ (n - k) = (2 : ℤ) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    have hpos : (2 : ℤ) ^ k ≠ 0 := by positivity
    exact mul_left_cancel₀ hpos (hxy.trans h2.symm)
  exact ⟨k, hk, hx_eq, hy_eq⟩

theorem F_G_eq_pow_two (a : ℕ) (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ)
    (hV : Valid a A u v) (X : Finset (Fin (2 * a))) :
    ∃ k ≤ X.card, F a A u X = (2 : ℤ) ^ k ∧ G a A v X = (2 : ℤ) ^ (X.card - k) := by
  obtain ⟨hF, hG, hmul, _, _⟩ := hV X
  exact int_mul_eq_pow_two hF hG hmul

theorem inter_Ac_eq_one_param (a : ℕ) (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ)
    (ha : 3 ≤ a) (hV : Valid a A u v) (R : Finset (Fin (2 * a)))
    (hR : R.card = a) (hs : (R ∩ Aᶜ).card = 1) :
    ∃ e : ℕ, e ≤ a - 2 ∧
      u R = (2 : ℤ) ^ (a - 1 - e) - (2 : ℤ) ^ (a - 1) ∧
      v R = (2 : ℤ) ^ (e + 1) - 2 := by
  obtain ⟨hFpos, hGpos, hmul, hF1, hG1⟩ := hV R
  obtain ⟨k, hk, hFk, hGk⟩ := int_mul_eq_pow_two hFpos hGpos hmul
  rw [hR] at hk hGk
  have hr : (R ∩ A).card = a - 1 := by
    have := card_inter_add_compl a A R
    omega
  have hnotA : ¬ R ⊆ A := by
    intro hsub
    have h0 : R ∩ Aᶜ = ∅ := by
      ext x; simp only [Finset.mem_inter, Finset.mem_compl, Finset.notMem_empty, iff_false, not_and]
      exact fun hx hna => hna (hsub hx)
    rw [h0, Finset.card_empty] at hs; omega
  have hnotAc : ¬ R ⊆ Aᶜ := by
    intro hsub
    have h0 : R ∩ A = ∅ := by
      ext x; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      exact fun hx ha' => (Finset.mem_compl.mp (hsub hx)) ha'
    rw [h0, Finset.card_empty] at hr; omega
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero] at hFk
    exact hnotAc (hF1.mp hFk)
  have hka : k ≤ a - 1 := by
    by_contra hge
    have hka' : k = a := by omega
    rw [hka', Nat.sub_self, pow_zero] at hGk
    exact hnotA (hG1.mp hGk)
  refine ⟨a - 1 - k, by omega, ?_, ?_⟩
  · have hFR := F_eq_of_card_eq a A u R hR
    rw [hr] at hFR
    have hsub : a - 1 - (a - 1 - k) = k := by omega
    rw [hsub]
    linarith
  · have hGR := G_eq_of_card_eq a A v R hR
    rw [hs, pow_one] at hGR
    have hadd : a - 1 - k + 1 = a - k := by omega
    rw [hadd]
    linarith

lemma powersetCard_insert_eq (a : ℕ) (A : Finset (Fin (2 * a))) (hA : A.card = a)
    (y : Fin (2 * a)) (hy : y ∉ A) :
    (insert y A).powersetCard a = insert A (A.image (fun x => insert y (A.erase x))) := by
  ext R
  simp only [Finset.mem_powersetCard, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ⟨hsub, hcard⟩
    by_cases hyR : y ∈ R
    · right
      have hsub' : R.erase y ⊆ A := by
        intro z hz
        have hz1 := hsub (Finset.mem_of_mem_erase hz)
        rcases Finset.mem_insert.mp hz1 with rfl | hzA
        · exact absurd (Finset.ne_of_mem_erase hz) (by simp)
        · exact hzA
      have hcard' : (R.erase y).card = a - 1 := by
        rw [Finset.card_erase_of_mem hyR, hcard]
      have hdiff : (A \ R.erase y).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub', hA, hcard']
        have hpos : 1 ≤ a := by
          have := Finset.card_pos.mpr ⟨y, hyR⟩
          omega
        omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hdiff
      have hxA : x ∈ A := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).1
      have hxnot : x ∉ R.erase y := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).2
      refine ⟨x, hxA, ?_⟩
      ext z
      simp only [Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨hzx, hzA⟩)
        · exact hyR
        · by_contra hzR
          have hz_sdiff : z ∈ A \ R.erase y := by
            rw [Finset.mem_sdiff]; exact ⟨hzA, fun h => hzR (Finset.mem_of_mem_erase h)⟩
          rw [hx, Finset.mem_singleton] at hz_sdiff
          exact hzx hz_sdiff
      · intro hzR
        by_cases hzy : z = y
        · left; exact hzy
        · right
          have hz_er : z ∈ R.erase y := Finset.mem_erase.mpr ⟨hzy, hzR⟩
          exact ⟨fun hzx => hxnot (hzx ▸ hz_er), hsub' hz_er⟩
    · left
      have hsubA : R ⊆ A := by
        intro z hz
        rcases Finset.mem_insert.mp (hsub hz) with rfl | hzA
        · exact absurd hz hyR
        · exact hzA
      exact Finset.eq_of_subset_of_card_le hsubA (by omega)
  · rintro (hR | ⟨x, hxA, hR⟩)
    · rw [hR]
      exact ⟨Finset.subset_insert y A, hA⟩
    · rw [← hR]
      refine ⟨?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with hzy | hz'
        · rw [hzy]; exact Finset.mem_insert_self y A
        · exact Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hz')
      · rw [Finset.card_insert_of_notMem (fun h => hy (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem hxA, hA]
        have : 1 ≤ a := by
          have := Finset.card_pos.mpr ⟨x, hxA⟩
          omega
        omega

lemma swap_injOn (a : ℕ) (A : Finset (Fin (2 * a))) (y : Fin (2 * a)) (hy : y ∉ A) :
    Set.InjOn (fun x => insert y (A.erase x)) (A : Set (Fin (2 * a))) := by
  intro x₁ _hx₁ x₂ hx₂ heq
  dsimp only at heq
  by_contra hne
  have hx₂_in : x₂ ∈ insert y (A.erase x₁) :=
    Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne, hx₂⟩)
  rw [heq] at hx₂_in
  rcases Finset.mem_insert.mp hx₂_in with rfl | h
  · exact hy hx₂
  · exact (Finset.mem_erase.mp h).1 rfl

lemma swap_not_mem_A (a : ℕ) (A : Finset (Fin (2 * a))) (y : Fin (2 * a)) (hy : y ∉ A) :
    A ∉ A.image (fun x => insert y (A.erase x)) := by
  intro h
  obtain ⟨x, _, heq⟩ := Finset.mem_image.mp h
  have : y ∈ A := heq ▸ Finset.mem_insert_self y (A.erase x)
  exact hy this

lemma swap_card (a : ℕ) (A : Finset (Fin (2 * a))) (hA : A.card = a)
    (y : Fin (2 * a)) (hy : y ∉ A) (x : Fin (2 * a)) (hx : x ∈ A) :
    (insert y (A.erase x)).card = a := by
  rw [Finset.card_insert_of_notMem (fun h => hy (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hx, hA]
  have : 1 ≤ a := by
    have := Finset.card_pos.mpr ⟨x, hx⟩
    omega
  omega

lemma swap_inter_Ac_card (a : ℕ) (A : Finset (Fin (2 * a)))
    (y : Fin (2 * a)) (hy : y ∉ A) (x : Fin (2 * a)) :
    (insert y (A.erase x) ∩ Aᶜ).card = 1 := by
  have heq : insert y (A.erase x) ∩ Aᶜ = {y} := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase, Finset.mem_compl,
      Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | ⟨_, hzA⟩, hnotA⟩
      · rfl
      · exact absurd hzA hnotA
    · rintro rfl
      exact ⟨Or.inl rfl, hy⟩
  rw [heq, Finset.card_singleton]

private lemma two_sum_prod_gt (a e₁ e₂ : ℕ) (ha : 3 ≤ a)
    (he1 : 1 ≤ e₁) (he1' : e₁ ≤ a - 2) (he2 : 1 ≤ e₂) (he2' : e₂ ≤ a - 2) :
    (2 : ℤ) ^ (a + 1) <
      ((2 : ℤ) ^ (a - 1 - e₁) + (2 : ℤ) ^ (a - 1 - e₂)) *
        ((2 : ℤ) ^ (e₁ + 1) + (2 : ℤ) ^ (e₂ + 1) - 2) := by
  have h1 : (2 : ℤ) ^ (a - 1 - e₁) * (2 : ℤ) ^ (e₁ + 1) = (2 : ℤ) ^ a := by
    rw [← pow_add]; congr 1; omega
  have h2 : (2 : ℤ) ^ (a - 1 - e₂) * (2 : ℤ) ^ (e₂ + 1) = (2 : ℤ) ^ a := by
    rw [← pow_add]; congr 1; omega
  have h12 : (2 : ℤ) ^ (a - 1 - e₁) * (2 : ℤ) ^ (e₂ + 1) +
             (2 : ℤ) ^ (a - 1 - e₂) * (2 : ℤ) ^ (e₁ + 1) ≥ 2 * (2 : ℤ) ^ a := by
    have hprod : ((2 : ℤ) ^ (a - 1 - e₁) * (2 : ℤ) ^ (e₂ + 1)) *
                 ((2 : ℤ) ^ (a - 1 - e₂) * (2 : ℤ) ^ (e₁ + 1)) = ((2 : ℤ) ^ a) ^ 2 := by
      calc ((2 : ℤ) ^ (a - 1 - e₁) * (2 : ℤ) ^ (e₂ + 1)) *
           ((2 : ℤ) ^ (a - 1 - e₂) * (2 : ℤ) ^ (e₁ + 1))
          = ((2 : ℤ) ^ (a - 1 - e₁) * (2 : ℤ) ^ (e₁ + 1)) *
            ((2 : ℤ) ^ (a - 1 - e₂) * (2 : ℤ) ^ (e₂ + 1)) := by ring
        _ = (2 : ℤ) ^ a * (2 : ℤ) ^ a := by rw [h1, h2]
        _ = ((2 : ℤ) ^ a) ^ 2 := by ring
    have hpos1 : (0 : ℤ) < (2 : ℤ) ^ (a - 1 - e₁) * (2 : ℤ) ^ (e₂ + 1) := by positivity
    have hpos2 : (0 : ℤ) < (2 : ℤ) ^ (a - 1 - e₂) * (2 : ℤ) ^ (e₁ + 1) := by positivity
    nlinarith [sq_nonneg ((2 : ℤ) ^ (a - 1 - e₁) * (2 : ℤ) ^ (e₂ + 1) -
                          (2 : ℤ) ^ (a - 1 - e₂) * (2 : ℤ) ^ (e₁ + 1))]
  have hle1 : (2 : ℤ) ^ (a - 1 - e₁) ≤ (2 : ℤ) ^ (a - 2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hle2 : (2 : ℤ) ^ (a - 1 - e₂) ≤ (2 : ℤ) ^ (a - 2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h2a : (2 : ℤ) ^ a = 4 * (2 : ℤ) ^ (a - 2) := by
    calc (2 : ℤ) ^ a = (2 : ℤ) ^ ((a - 2) + 2) := by congr 1; omega
      _ = (2 : ℤ) ^ (a - 2) * (2 : ℤ) ^ 2 := by rw [pow_add]
      _ = 4 * (2 : ℤ) ^ (a - 2) := by ring
  have h2a1 : (2 : ℤ) ^ (a + 1) = 2 * (2 : ℤ) ^ a := by rw [pow_succ]; ring
  have hposa : (0 : ℤ) < (2 : ℤ) ^ (a - 2) := by positivity
  nlinarith

private lemma three_exponents_all_one (a e₁ e₂ e₃ : ℕ) (ha : 3 ≤ a)
    (he1 : 1 ≤ e₁) (he1' : e₁ ≤ a - 2)
    (he2 : 1 ≤ e₂) (he2' : e₂ ≤ a - 2)
    (he3 : 1 ≤ e₃) (he3' : e₃ ≤ a - 2)
    (hFpos : 0 < (2 : ℤ) ^ (a - 1 - e₁) + (2 : ℤ) ^ (a - 1 - e₂) +
                 (2 : ℤ) ^ (a - 1 - e₃) - (2 : ℤ) ^ (a - 1))
    (hmul : ((2 : ℤ) ^ (a - 1 - e₁) + (2 : ℤ) ^ (a - 1 - e₂) +
             (2 : ℤ) ^ (a - 1 - e₃) - (2 : ℤ) ^ (a - 1)) *
            ((2 : ℤ) ^ (e₁ + 1) + (2 : ℤ) ^ (e₂ + 1) + (2 : ℤ) ^ (e₃ + 1) - 4) =
            (2 : ℤ) ^ (a + 1)) :
    e₁ = 1 ∧ e₂ = 1 ∧ e₃ = 1 := by
  have h2a1 : (2 : ℤ) ^ (a - 1) = 2 * (2 : ℤ) ^ (a - 2) := by
    calc (2 : ℤ) ^ (a - 1) = (2 : ℤ) ^ ((a - 2) + 1) := by congr 1; omega
      _ = (2 : ℤ) ^ (a - 2) * 2 := by rw [pow_succ]
      _ = 2 * (2 : ℤ) ^ (a - 2) := by ring
  have not_two_ge2 : ∀ p q r : ℕ, 1 ≤ p → 2 ≤ q → 2 ≤ r → p ≤ a - 2 → q ≤ a - 2 → r ≤ a - 2 →
      (2 : ℤ) ^ (a - 1 - p) + (2 : ℤ) ^ (a - 1 - q) + (2 : ℤ) ^ (a - 1 - r) ≤ (2 : ℤ) ^ (a - 1) := by
    intro p q r hp hq hr hp' hq' hr'
    have h2m : (2 : ℤ) ^ (a - 2) = 2 * (2 : ℤ) ^ (a - 3) := by
      calc (2 : ℤ) ^ (a - 2) = (2 : ℤ) ^ ((a - 3) + 1) := by congr 1; omega
        _ = (2 : ℤ) ^ (a - 3) * 2 := by rw [pow_succ]
        _ = 2 * (2 : ℤ) ^ (a - 3) := by ring
    have hp_le : (2 : ℤ) ^ (a - 1 - p) ≤ (2 : ℤ) ^ (a - 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hq_le : (2 : ℤ) ^ (a - 1 - q) ≤ (2 : ℤ) ^ (a - 3) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hr_le : (2 : ℤ) ^ (a - 1 - r) ≤ (2 : ℤ) ^ (a - 3) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have third_eq_one : ∀ p : ℕ, 1 ≤ p → p ≤ a - 2 →
      ((2 : ℤ) ^ (a - 1 - p) + (2 : ℤ) ^ (a - 2) + (2 : ℤ) ^ (a - 2) - (2 : ℤ) ^ (a - 1)) *
      ((2 : ℤ) ^ (p + 1) + 4 + 4 - 4) = (2 : ℤ) ^ (a + 1) → p = 1 := by
    intro p hp hp' hprod
    have hsimpF : (2 : ℤ) ^ (a - 1 - p) + (2 : ℤ) ^ (a - 2) + (2 : ℤ) ^ (a - 2) - (2 : ℤ) ^ (a - 1) =
                  (2 : ℤ) ^ (a - 1 - p) := by linarith
    rw [hsimpF] at hprod
    have hmul1 : (2 : ℤ) ^ (a - 1 - p) * (2 : ℤ) ^ (p + 1) = (2 : ℤ) ^ a := by
      rw [← pow_add]; congr 1; omega
    have hmul2 : (2 : ℤ) ^ (a - 1 - p) * 4 = (2 : ℤ) ^ (a + 1 - p) := by
      have h4 : (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
      rw [h4, ← pow_add]; congr 1; omega
    have h2ap : (2 : ℤ) ^ (a + 1) = (2 : ℤ) ^ a + (2 : ℤ) ^ a := by rw [pow_succ]; ring
    have heq_pow : (2 : ℤ) ^ (a + 1 - p) = (2 : ℤ) ^ a := by linarith
    have hnat_eq : a + 1 - p = a := by
      have hcast : ((2 : ℕ) ^ (a + 1 - p) : ℤ) = ((2 : ℕ) ^ a : ℤ) := by exact_mod_cast heq_pow
      have hnat : 2 ^ (a + 1 - p) = 2 ^ a := by exact_mod_cast hcast
      exact (Nat.pow_right_injective (by norm_num : 2 ≤ 2)) hnat
    omega
  by_cases h1 : e₁ = 1
  · by_cases h2 : e₂ = 1
    · subst h1 h2
      have h3 := third_eq_one e₃ he3 he3' (by
        have h22 : a - 1 - 1 = a - 2 := by omega
        have h2p : (2 : ℤ) ^ (1 + 1) = 4 := by norm_num
        rw [h22, h2p] at hmul; linarith)
      exact ⟨rfl, rfl, h3⟩
    · by_cases h3 : e₃ = 1
      · subst h1 h3
        have h2' := third_eq_one e₂ he2 he2' (by
          have h22 : a - 1 - 1 = a - 2 := by omega
          have h2p : (2 : ℤ) ^ (1 + 1) = 4 := by norm_num
          rw [h22, h2p] at hmul; linarith)
        exact ⟨rfl, h2', rfl⟩
      · exfalso
        have := not_two_ge2 e₁ e₂ e₃ he1 (by omega) (by omega) he1' he2' he3'
        linarith
  · by_cases h2 : e₂ = 1
    · by_cases h3 : e₃ = 1
      · subst h2 h3
        have h1' := third_eq_one e₁ he1 he1' (by
          have h22 : a - 1 - 1 = a - 2 := by omega
          have h2p : (2 : ℤ) ^ (1 + 1) = 4 := by norm_num
          rw [h22, h2p] at hmul; linarith)
        exact ⟨h1', rfl, rfl⟩
      · exfalso
        have := not_two_ge2 e₂ e₁ e₃ he2 (by omega) (by omega) he2' he1' he3'
        linarith
    · exfalso
      have := not_two_ge2 e₃ e₁ e₂ he3 (by omega) (by omega) he3' he1' he2'
      linarith

theorem dichotomy_insert_Ac (a : ℕ) (A : Finset (Fin (2 * a)))
    (u v : Finset (Fin (2 * a)) → ℤ) (ha : 3 ≤ a) (hA : A.card = a)
    (hV : Valid a A u v) (y : Fin (2 * a)) (hy : y ∉ A) :
    let R := fun x => insert y (A.erase x)
    let S := A.filter (fun x => u (R x) ≠ 0)
    (∀ x ∈ A, u (R x) = 0 ∧ v (R x) = 0) ∨
    (S.card = 3 ∧ ∀ x ∈ S, u (R x) = -((2 : ℤ) ^ (a - 2)) ∧ v (R x) = 2) := by
  intro R S
  have hXcard : (insert y A).card = a + 1 := by
    rw [Finset.card_insert_of_notMem hy, hA]
  have hXinterA : (insert y A ∩ A).card = a := by
    have : insert y A ∩ A = A := by ext z; simp
    rw [this, hA]
  have hXinterAc : (insert y A ∩ Aᶜ).card = 1 := by
    have : insert y A ∩ Aᶜ = {y} := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_compl, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hzA, hnotA⟩
        · rfl
        · exact absurd hzA hnotA
      · rintro rfl; exact ⟨Or.inl rfl, hy⟩
    rw [this, Finset.card_singleton]
  have hF_X : F a A u (insert y A) = (2 : ℤ) ^ a + ∑ x ∈ A, u (R x) := by
    unfold F
    rw [hXinterA, powersetCard_insert_eq a A hA y hy,
        Finset.sum_insert (swap_not_mem_A a A y hy), u_A_eq_zero a A u v hA hV, zero_add,
        Finset.sum_image (swap_injOn a A y hy)]
  have hG_X : G a A v (insert y A) = 2 + ∑ x ∈ A, v (R x) := by
    unfold G
    rw [hXinterAc, pow_one, powersetCard_insert_eq a A hA y hy,
        Finset.sum_insert (swap_not_mem_A a A y hy), v_A_eq_zero a A u v hA hV, zero_add,
        Finset.sum_image (swap_injOn a A y hy)]
  have hex : ∀ x ∈ A, ∃ e : ℕ, e ≤ a - 2 ∧
      u (R x) = (2 : ℤ) ^ (a - 1 - e) - (2 : ℤ) ^ (a - 1) ∧
      v (R x) = (2 : ℤ) ^ (e + 1) - 2 := fun x hx =>
    inter_Ac_eq_one_param a A u v ha hV (R x) (swap_card a A hA y hy x hx)
      (swap_inter_Ac_card a A y hy x)
  have hv_zero_of_u_zero : ∀ x ∈ A, u (R x) = 0 → v (R x) = 0 := by
    intro x hx hu0
    obtain ⟨e, he, hu_eq, hv_eq⟩ := hex x hx
    have hpow : (2 : ℤ) ^ (a - 1 - e) = (2 : ℤ) ^ (a - 1) := by linarith
    have he0 : e = 0 := by
      have hcast : ((2 : ℕ) ^ (a - 1 - e) : ℤ) = ((2 : ℕ) ^ (a - 1) : ℤ) := by exact_mod_cast hpow
      have hnat : 2 ^ (a - 1 - e) = 2 ^ (a - 1) := by exact_mod_cast hcast
      have hsub := (Nat.pow_right_injective (by norm_num : 2 ≤ 2)) hnat
      omega
    rw [hv_eq, he0]; norm_num
  have hsum_u : ∑ x ∈ A, u (R x) = ∑ x ∈ S, u (R x) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ A)
    intro x hxA hxnot
    simp only [Finset.mem_filter, hxA, true_and, not_not] at hxnot
    exact hxnot
  have hsum_v : ∑ x ∈ A, v (R x) = ∑ x ∈ S, v (R x) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ A)
    intro x hxA hxnot
    simp only [Finset.mem_filter, hxA, true_and, not_not] at hxnot
    exact hv_zero_of_u_zero x hxA hxnot
  have hS_pos_e : ∀ x ∈ S, ∃ e : ℕ, 1 ≤ e ∧ e ≤ a - 2 ∧
      u (R x) = (2 : ℤ) ^ (a - 1 - e) - (2 : ℤ) ^ (a - 1) ∧
      v (R x) = (2 : ℤ) ^ (e + 1) - 2 := by
    intro x hxS
    have hxA : x ∈ A := (Finset.mem_filter.mp hxS).1
    have hune : u (R x) ≠ 0 := (Finset.mem_filter.mp hxS).2
    obtain ⟨e, he, hu_eq, hv_eq⟩ := hex x hxA
    have he1 : 1 ≤ e := by
      by_contra h0
      have he0 : e = 0 := by omega
      rw [he0, Nat.sub_zero, sub_self] at hu_eq
      exact hune hu_eq
    exact ⟨e, he1, he, hu_eq, hv_eq⟩
  obtain ⟨hFpos, _, hmulX, _, _⟩ := hV (insert y A)
  rw [hF_X, hsum_u] at hFpos
  rw [hXcard, hF_X, hG_X, hsum_u, hsum_v] at hmulX
  have hScard_le : S.card ≤ 3 := by
    have hterm : ∀ x ∈ S, u (R x) ≤ -((2 : ℤ) ^ (a - 2)) := by
      intro x hxS
      obtain ⟨e, he1, he2, hu_eq, _⟩ := hS_pos_e x hxS
      have hle : (2 : ℤ) ^ (a - 1 - e) ≤ (2 : ℤ) ^ (a - 2) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h2a1 : (2 : ℤ) ^ (a - 1) = 2 * (2 : ℤ) ^ (a - 2) := by
        calc (2 : ℤ) ^ (a - 1) = (2 : ℤ) ^ ((a - 2) + 1) := by congr 1; omega
          _ = (2 : ℤ) ^ (a - 2) * 2 := by rw [pow_succ]
          _ = 2 * (2 : ℤ) ^ (a - 2) := by ring
      linarith
    have hsum_le : ∑ x ∈ S, u (R x) ≤ -(S.card : ℤ) * (2 : ℤ) ^ (a - 2) := by
      calc ∑ x ∈ S, u (R x) ≤ ∑ _x ∈ S, -((2 : ℤ) ^ (a - 2)) := Finset.sum_le_sum hterm
        _ = -(S.card : ℤ) * (2 : ℤ) ^ (a - 2) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have h2a : (2 : ℤ) ^ a = 4 * (2 : ℤ) ^ (a - 2) := by
      calc (2 : ℤ) ^ a = (2 : ℤ) ^ ((a - 2) + 2) := by congr 1; omega
        _ = (2 : ℤ) ^ (a - 2) * (2 : ℤ) ^ 2 := by rw [pow_add]
        _ = 4 * (2 : ℤ) ^ (a - 2) := by ring
    have hpos : (0 : ℤ) < (2 : ℤ) ^ (a - 2) := by positivity
    have hlt : (S.card : ℤ) < 4 := by nlinarith
    exact_mod_cast (show (S.card : ℤ) ≤ 3 by omega)
  interval_cases hSc : S.card
  · left
    have hSe : S = ∅ := Finset.card_eq_zero.mp hSc
    intro x hxA
    have hu0 : u (R x) = 0 := by
      by_contra hne
      have : x ∈ S := Finset.mem_filter.mpr ⟨hxA, hne⟩
      rw [hSe] at this; exact Finset.notMem_empty x this
    exact ⟨hu0, hv_zero_of_u_zero x hxA hu0⟩
  · exfalso
    obtain ⟨x₁, hSe⟩ := Finset.card_eq_one.mp hSc
    have hx₁S : x₁ ∈ S := hSe ▸ Finset.mem_singleton_self x₁
    obtain ⟨e₁, he1, he1', hu1, hv1⟩ := hS_pos_e x₁ hx₁S
    rw [hSe, Finset.sum_singleton, Finset.sum_singleton, hu1, hv1] at hmulX
    have h2a : (2 : ℤ) ^ a = 2 * (2 : ℤ) ^ (a - 1) := by
      calc (2 : ℤ) ^ a = (2 : ℤ) ^ ((a - 1) + 1) := by congr 1; omega
        _ = (2 : ℤ) ^ (a - 1) * 2 := by rw [pow_succ]
        _ = 2 * (2 : ℤ) ^ (a - 1) := by ring
    have hprod1 : (2 : ℤ) ^ (a - 1) * (2 : ℤ) ^ (e₁ + 1) = (2 : ℤ) ^ (a + e₁) := by
      rw [← pow_add]; congr 1; omega
    have hprod2 : (2 : ℤ) ^ (a - 1 - e₁) * (2 : ℤ) ^ (e₁ + 1) = (2 : ℤ) ^ a := by
      rw [← pow_add]; congr 1; omega
    have hge : (2 : ℤ) ^ (a + 1) ≤ (2 : ℤ) ^ (a + e₁) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hpos : (0 : ℤ) < (2 : ℤ) ^ a := by positivity
    have hsimp1 : (2 : ℤ) ^ a + ((2 : ℤ) ^ (a - 1 - e₁) - (2 : ℤ) ^ (a - 1)) =
                  (2 : ℤ) ^ (a - 1) + (2 : ℤ) ^ (a - 1 - e₁) := by linarith
    have hsimp2 : (2 : ℤ) + ((2 : ℤ) ^ (e₁ + 1) - 2) = (2 : ℤ) ^ (e₁ + 1) := by ring
    rw [hsimp1, hsimp2, add_mul, hprod1, hprod2] at hmulX
    linarith
  · exfalso
    obtain ⟨x₁, x₂, hne, hSe⟩ := Finset.card_eq_two.mp hSc
    have hx₁S : x₁ ∈ S := hSe ▸ by simp
    have hx₂S : x₂ ∈ S := hSe ▸ by simp
    obtain ⟨e₁, he1, he1', hu1, hv1⟩ := hS_pos_e x₁ hx₁S
    obtain ⟨e₂, he2, he2', hu2, hv2⟩ := hS_pos_e x₂ hx₂S
    rw [hSe, Finset.sum_pair hne, Finset.sum_pair hne, hu1, hu2, hv1, hv2] at hmulX
    have h2a : (2 : ℤ) ^ a = 2 * (2 : ℤ) ^ (a - 1) := by
      calc (2 : ℤ) ^ a = (2 : ℤ) ^ ((a - 1) + 1) := by congr 1; omega
        _ = (2 : ℤ) ^ (a - 1) * 2 := by rw [pow_succ]
        _ = 2 * (2 : ℤ) ^ (a - 1) := by ring
    have hgt := two_sum_prod_gt a e₁ e₂ ha he1 he1' he2 he2'
    have heqF : (2 : ℤ) ^ a + (((2 : ℤ) ^ (a - 1 - e₁) - (2 : ℤ) ^ (a - 1)) +
                ((2 : ℤ) ^ (a - 1 - e₂) - (2 : ℤ) ^ (a - 1))) =
                (2 : ℤ) ^ (a - 1 - e₁) + (2 : ℤ) ^ (a - 1 - e₂) := by linarith
    have heqG : 2 + (((2 : ℤ) ^ (e₁ + 1) - 2) + ((2 : ℤ) ^ (e₂ + 1) - 2)) =
                (2 : ℤ) ^ (e₁ + 1) + (2 : ℤ) ^ (e₂ + 1) - 2 := by ring
    rw [heqF, heqG] at hmulX
    linarith
  · right
    obtain ⟨x₁, x₂, x₃, h12, h13, h23, hSe⟩ := Finset.card_eq_three.mp hSc
    have hx₁S : x₁ ∈ S := hSe ▸ by simp
    have hx₂S : x₂ ∈ S := hSe ▸ by simp
    have hx₃S : x₃ ∈ S := hSe ▸ by simp
    obtain ⟨e₁, he1, he1', hu1, hv1⟩ := hS_pos_e x₁ hx₁S
    obtain ⟨e₂, he2, he2', hu2, hv2⟩ := hS_pos_e x₂ hx₂S
    obtain ⟨e₃, he3, he3', hu3, hv3⟩ := hS_pos_e x₃ hx₃S
    have hsum3u : ∑ x ∈ S, u (R x) = u (R x₁) + u (R x₂) + u (R x₃) := by
      rw [hSe, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]; ring
    have hsum3v : ∑ x ∈ S, v (R x) = v (R x₁) + v (R x₂) + v (R x₃) := by
      rw [hSe, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]; ring
    rw [hsum3u, hu1, hu2, hu3] at hFpos hmulX
    rw [hsum3v, hv1, hv2, hv3] at hmulX
    have h2a : (2 : ℤ) ^ a = 2 * (2 : ℤ) ^ (a - 1) := by
      calc (2 : ℤ) ^ a = (2 : ℤ) ^ ((a - 1) + 1) := by congr 1; omega
        _ = (2 : ℤ) ^ (a - 1) * 2 := by rw [pow_succ]
        _ = 2 * (2 : ℤ) ^ (a - 1) := by ring
    have hFsimp : (2 : ℤ) ^ a + (((2 : ℤ) ^ (a - 1 - e₁) - (2 : ℤ) ^ (a - 1)) +
                  ((2 : ℤ) ^ (a - 1 - e₂) - (2 : ℤ) ^ (a - 1)) +
                  ((2 : ℤ) ^ (a - 1 - e₃) - (2 : ℤ) ^ (a - 1))) =
                  (2 : ℤ) ^ (a - 1 - e₁) + (2 : ℤ) ^ (a - 1 - e₂) +
                  (2 : ℤ) ^ (a - 1 - e₃) - (2 : ℤ) ^ (a - 1) := by linarith
    have hGsimp : 2 + (((2 : ℤ) ^ (e₁ + 1) - 2) + ((2 : ℤ) ^ (e₂ + 1) - 2) +
                  ((2 : ℤ) ^ (e₃ + 1) - 2)) =
                  (2 : ℤ) ^ (e₁ + 1) + (2 : ℤ) ^ (e₂ + 1) + (2 : ℤ) ^ (e₃ + 1) - 4 := by ring
    rw [hFsimp] at hFpos hmulX
    rw [hGsimp] at hmulX
    obtain ⟨rfl, rfl, rfl⟩ := three_exponents_all_one a e₁ e₂ e₃ ha he1 he1' he2 he2' he3 he3' hFpos hmulX
    refine ⟨rfl, fun x hx => ?_⟩
    rw [hSe] at hx
    have h2a1 : (2 : ℤ) ^ (a - 1) = 2 * (2 : ℤ) ^ (a - 2) := by
      calc (2 : ℤ) ^ (a - 1) = (2 : ℤ) ^ ((a - 2) + 1) := by congr 1; omega
        _ = (2 : ℤ) ^ (a - 2) * 2 := by rw [pow_succ]
        _ = 2 * (2 : ℤ) ^ (a - 2) := by ring
    have hsub1 : a - 1 - 1 = a - 2 := by omega
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · rw [hu1, hv1, hsub1]; constructor <;> [linarith; norm_num]
    · rcases Finset.mem_insert.mp hx' with rfl | hx''
      · rw [hu2, hv2, hsub1]; constructor <;> [linarith; norm_num]
      · rw [Finset.mem_singleton.mp hx'', hu3, hv3, hsub1]; constructor <;> [linarith; norm_num]

theorem dichotomy_insert_A (a : ℕ) (A : Finset (Fin (2 * a)))
    (u v : Finset (Fin (2 * a)) → ℤ) (ha : 3 ≤ a) (hA : A.card = a)
    (hV : Valid a A u v) (x : Fin (2 * a)) (hx : x ∈ A) :
    let R := fun y => insert x (Aᶜ.erase y)
    let S := Aᶜ.filter (fun y => v (R y) ≠ 0)
    (∀ y ∈ Aᶜ, v (R y) = 0 ∧ u (R y) = 0) ∨
    (S.card = 3 ∧ ∀ y ∈ S, v (R y) = -((2 : ℤ) ^ (a - 2)) ∧ u (R y) = 2) := by
  have hx' : x ∉ Aᶜ := by simp [hx]
  exact dichotomy_insert_Ac a Aᶜ v u ha (card_Ac a A hA) (valid_symm a A u v hV) x hx'

private lemma four_set_sum_zero (A : Finset (Fin 6)) (u v : Finset (Fin 6) → ℤ)
    (hA : A.card = 3) (hV : Valid 3 A u v)
    (x1 x2 x3 : Fin 6) (hx1 : x1 ∈ A) (hx2 : x2 ∈ A) (hx3 : x3 ∈ A)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (y1 y2 y3 : Fin 6) (hy1 : y1 ∈ Aᶜ) (hy2 : y2 ∈ Aᶜ) (hy3 : y3 ∈ Aᶜ)
    (k12 : y1 ≠ y2) (k13 : y1 ≠ y3) (k23 : y2 ≠ y3) :
    u (insert y1 (A.erase x3)) + u (insert y2 (A.erase x3)) +
    u (insert x1 (Aᶜ.erase y3)) + u (insert x2 (Aᶜ.erase y3)) = 0 := by
  have hAc : Aᶜ.card = 3 := card_Ac 3 A hA
  have hdisj : ∀ x ∈ A, ∀ y ∈ Aᶜ, x ≠ y := fun x hx y hy h => (Finset.mem_compl.mp hy) (h ▸ hx)
  have d11 := hdisj x1 hx1 y1 hy1; have d12 := hdisj x1 hx1 y2 hy2
  have d21 := hdisj x2 hx2 y1 hy1; have d22 := hdisj x2 hx2 y2 hy2
  have hA3 : A = {x1, x2, x3} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    · rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
          Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton, hA]
  have hAc3 : Aᶜ = {y1, y2, y3} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    · rw [Finset.card_insert_of_notMem (by simp [k12, k13]),
          Finset.card_insert_of_notMem (by simp [k23]), Finset.card_singleton, hAc]
  set X : Finset (Fin 6) := {x1, x2, y1, y2}
  have hXcard : X.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, d11, d12]),
        Finset.card_insert_of_notMem (by simp [d21, d22]),
        Finset.card_insert_of_notMem (by simp [k12]), Finset.card_singleton]
  have hXA : (X ∩ A).card = 2 := by
    have : X ∩ A = {x1, x2} := by
      ext z; simp only [X, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hzA⟩
        · left; rfl
        · right; rfl
        · exact absurd hzA (Finset.mem_compl.mp hy1)
        · exact absurd hzA (Finset.mem_compl.mp hy2)
      · rintro (rfl | rfl) <;> simp [hx1, hx2]
    rw [this, Finset.card_pair h12]
  have hXAc : (X ∩ Aᶜ).card = 2 := by
    have := card_inter_add_compl 3 A X; omega
  set s1 := insert y1 (A.erase x3)
  set s2 := insert y2 (A.erase x3)
  set s3 := insert x1 (Aᶜ.erase y3)
  set s4 := insert x2 (Aᶜ.erase y3)
  have hs1 : s1 = {x1, x2, y1} := by
    ext z; simp only [s1, hA3, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro (rfl | ⟨hne, rfl | rfl | rfl⟩)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd rfl hne
    · rintro (rfl | rfl | rfl)
      · exact Or.inr ⟨h13, Or.inl rfl⟩
      · exact Or.inr ⟨h23, Or.inr (Or.inl rfl)⟩
      · exact Or.inl rfl
  have hs2 : s2 = {x1, x2, y2} := by
    ext z; simp only [s2, hA3, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro (rfl | ⟨hne, rfl | rfl | rfl⟩)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd rfl hne
    · rintro (rfl | rfl | rfl)
      · exact Or.inr ⟨h13, Or.inl rfl⟩
      · exact Or.inr ⟨h23, Or.inr (Or.inl rfl)⟩
      · exact Or.inl rfl
  have hs3 : s3 = {x1, y1, y2} := by
    ext z; simp only [s3, hAc3, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro (rfl | ⟨hne, rfl | rfl | rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd rfl hne
    · rintro (rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr ⟨k13, Or.inl rfl⟩
      · exact Or.inr ⟨k23, Or.inr (Or.inl rfl)⟩
  have hs4 : s4 = {x2, y1, y2} := by
    ext z; simp only [s4, hAc3, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro (rfl | ⟨hne, rfl | rfl | rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd rfl hne
    · rintro (rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr ⟨k13, Or.inl rfl⟩
      · exact Or.inr ⟨k23, Or.inr (Or.inl rfl)⟩
  have hpowX : X.powersetCard 3 = {s1, s2, s3, s4} := by
    ext R
    simp only [Finset.mem_powersetCard, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hsub, hcard⟩
      have hdiff : (X \ R).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hXcard, hcard]
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hdiff
      have hwX : w ∈ X := (Finset.mem_sdiff.mp (hw ▸ Finset.mem_singleton_self w)).1
      have hReq : R = X.erase w := by
        ext z; simp only [Finset.mem_erase]
        constructor
        · intro hzR
          refine ⟨fun h => ?_, hsub hzR⟩
          exact (Finset.mem_sdiff.mp (hw ▸ Finset.mem_singleton_self w)).2 (h ▸ hzR)
        · rintro ⟨hzw, hzX⟩
          by_contra hzR
          have : z ∈ X \ R := Finset.mem_sdiff.mpr ⟨hzX, hzR⟩
          rw [hw, Finset.mem_singleton] at this; exact hzw this
      rw [hReq]
      simp only [X, Finset.mem_insert, Finset.mem_singleton] at hwX
      rcases hwX with rfl | rfl | rfl | rfl
      · right; right; right; rw [hs4]; ext z
        simp only [X, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, rfl | rfl | rfl | rfl⟩
          · exact absurd rfl hne
          · left; rfl
          · right; left; rfl
          · right; right; rfl
        · rintro (rfl | rfl | rfl)
          · exact ⟨h12.symm, Or.inr (Or.inl rfl)⟩
          · exact ⟨d11.symm, Or.inr (Or.inr (Or.inl rfl))⟩
          · exact ⟨d12.symm, Or.inr (Or.inr (Or.inr rfl))⟩
      · right; right; left; rw [hs3]; ext z
        simp only [X, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, rfl | rfl | rfl | rfl⟩
          · left; rfl
          · exact absurd rfl hne
          · right; left; rfl
          · right; right; rfl
        · rintro (rfl | rfl | rfl)
          · exact ⟨h12, Or.inl rfl⟩
          · exact ⟨d21.symm, Or.inr (Or.inr (Or.inl rfl))⟩
          · exact ⟨d22.symm, Or.inr (Or.inr (Or.inr rfl))⟩
      · right; left; rw [hs2]; ext z
        simp only [X, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, rfl | rfl | rfl | rfl⟩
          · left; rfl
          · right; left; rfl
          · exact absurd rfl hne
          · right; right; rfl
        · rintro (rfl | rfl | rfl)
          · exact ⟨d11, Or.inl rfl⟩
          · exact ⟨d21, Or.inr (Or.inl rfl)⟩
          · exact ⟨k12.symm, Or.inr (Or.inr (Or.inr rfl))⟩
      · left; rw [hs1]; ext z
        simp only [X, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, rfl | rfl | rfl | rfl⟩
          · left; rfl
          · right; left; rfl
          · right; right; rfl
          · exact absurd rfl hne
        · rintro (rfl | rfl | rfl)
          · exact ⟨d12, Or.inl rfl⟩
          · exact ⟨d22, Or.inr (Or.inl rfl)⟩
          · exact ⟨k12, Or.inr (Or.inr (Or.inl rfl))⟩
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨by rw [hs1]; intro z hz; simp [X] at hz ⊢; tauto,
               swap_card 3 A hA y1 (Finset.mem_compl.mp hy1) x3 hx3⟩
      · exact ⟨by rw [hs2]; intro z hz; simp [X] at hz ⊢; tauto,
               swap_card 3 A hA y2 (Finset.mem_compl.mp hy2) x3 hx3⟩
      · exact ⟨by rw [hs3]; intro z hz; simp [X] at hz ⊢; tauto,
               swap_card 3 Aᶜ hAc x1 (by simp [hx1]) y3 hy3⟩
      · exact ⟨by rw [hs4]; intro z hz; simp [X] at hz ⊢; tauto,
               swap_card 3 Aᶜ hAc x2 (by simp [hx2]) y3 hy3⟩
  have hne12 : s1 ≠ s2 := by intro h; have : y1 ∈ s2 := h ▸ (by rw [hs1]; simp); rw [hs2] at this; simp [d11.symm, d21.symm, k12] at this
  have hne13 : s1 ≠ s3 := by intro h; have : x2 ∈ s3 := h ▸ (by rw [hs1]; simp); rw [hs3] at this; simp [h12.symm, d21, d22] at this
  have hne14 : s1 ≠ s4 := by intro h; have : x1 ∈ s4 := h ▸ (by rw [hs1]; simp); rw [hs4] at this; simp [h12, d11, d12] at this
  have hne23 : s2 ≠ s3 := by intro h; have : x2 ∈ s3 := h ▸ (by rw [hs2]; simp); rw [hs3] at this; simp [h12.symm, d21, d22] at this
  have hne24 : s2 ≠ s4 := by intro h; have : x1 ∈ s4 := h ▸ (by rw [hs2]; simp); rw [hs4] at this; simp [h12, d11, d12] at this
  have hne34 : s3 ≠ s4 := by intro h; have : x1 ∈ s4 := h ▸ (by rw [hs3]; simp); rw [hs4] at this; simp [h12, d11, d12] at this
  have hFX : F 3 A u X = 4 + (u s1 + u s2 + u s3 + u s4) := by
    unfold F
    rw [hXA, hpowX, Finset.sum_insert (by simp [hne12, hne13, hne14]),
        Finset.sum_insert (by simp [hne23, hne24]), Finset.sum_pair hne34]; norm_num; ring
  have hGX : G 3 A v X = 4 + (v s1 + v s2 + v s3 + v s4) := by
    unfold G
    rw [hXAc, hpowX, Finset.sum_insert (by simp [hne12, hne13, hne14]),
        Finset.sum_insert (by simp [hne23, hne24]), Finset.sum_pair hne34]; norm_num; ring
  have huv_y : ∀ y ∈ Aᶜ, u (insert y (A.erase x3)) + v (insert y (A.erase x3)) = 0 := by
    intro y hy
    rcases dichotomy_insert_Ac 3 A u v (by omega) hA hV y (Finset.mem_compl.mp hy) with h0 | ⟨hc, hv⟩
    · obtain ⟨hu0, hv0⟩ := h0 x3 hx3; rw [hu0, hv0]; rfl
    · have hSe : A.filter (fun x => u (insert y (A.erase x)) ≠ 0) = A :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ A) (by rw [hA, hc])
      have := hv x3 (hSe.symm ▸ hx3); norm_num at this; omega
  have huv_x : ∀ x ∈ A, u (insert x (Aᶜ.erase y3)) + v (insert x (Aᶜ.erase y3)) = 0 := by
    intro x hx
    rcases dichotomy_insert_A 3 A u v (by omega) hA hV x hx with h0 | ⟨hc, hv⟩
    · obtain ⟨hv0, hu0⟩ := h0 y3 hy3; rw [hu0, hv0]; rfl
    · have hSe : Aᶜ.filter (fun y => v (insert x (Aᶜ.erase y)) ≠ 0) = Aᶜ :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ Aᶜ) (by rw [hAc, hc])
      have := hv y3 (hSe.symm ▸ hy3); norm_num at this; omega
  have huv1 : u s1 + v s1 = 0 := huv_y y1 hy1
  have huv2 : u s2 + v s2 = 0 := huv_y y2 hy2
  have huv3 : u s3 + v s3 = 0 := huv_x x1 hx1
  have huv4 : u s4 + v s4 = 0 := huv_x x2 hx2
  obtain ⟨_, _, hmul, _, _⟩ := hV X
  rw [hXcard, hFX, hGX] at hmul
  nlinarith [sq_nonneg (u s1 + u s2 + u s3 + u s4)]

theorem no_neg_u_of_a_eq_three (A : Finset (Fin 6))
    (u v : Finset (Fin 6) → ℤ) (hA : A.card = 3)
    (hV : Valid 3 A u v) (T : Finset (Fin 6))
    (hT : T.card = 3) (hTA : ¬ T ⊆ A) (hu : u T < 0) : False := by
  have hAc : Aᶜ.card = 3 := card_Ac 3 A hA
  have hdich_y : ∀ y ∈ Aᶜ,
      (∀ x ∈ A, u (insert y (A.erase x)) = 0 ∧ v (insert y (A.erase x)) = 0) ∨
      (∀ x ∈ A, u (insert y (A.erase x)) = -2 ∧ v (insert y (A.erase x)) = 2) := by
    intro y hy
    rcases dichotomy_insert_Ac 3 A u v (by omega) hA hV y (Finset.mem_compl.mp hy) with h0 | ⟨hcard, hval⟩
    · exact Or.inl h0
    · right
      have hS_eq : A.filter (fun x => u (insert y (A.erase x)) ≠ 0) = A :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ A) (by rw [hA, hcard])
      intro x hx
      have := hval x (hS_eq.symm ▸ hx)
      norm_num at this
      exact this
  have hdich_x : ∀ x ∈ A,
      (∀ y ∈ Aᶜ, v (insert x (Aᶜ.erase y)) = 0 ∧ u (insert x (Aᶜ.erase y)) = 0) ∨
      (∀ y ∈ Aᶜ, v (insert x (Aᶜ.erase y)) = -2 ∧ u (insert x (Aᶜ.erase y)) = 2) := by
    intro x hx
    rcases dichotomy_insert_A 3 A u v (by omega) hA hV x hx with h0 | ⟨hcard, hval⟩
    · exact Or.inl h0
    · right
      have hS_eq : Aᶜ.filter (fun y => v (insert x (Aᶜ.erase y)) ≠ 0) = Aᶜ :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ Aᶜ) (by rw [hAc, hcard])
      intro y hy
      have := hval y (hS_eq.symm ▸ hy)
      norm_num at this
      exact this
  obtain ⟨a0, a1, a2, ha01, ha02, ha12, hAeq⟩ := Finset.card_eq_three.mp hA
  obtain ⟨b0, b1, b2, hb01, hb02, hb12, hAceq⟩ := Finset.card_eq_three.mp hAc
  have ha0 : a0 ∈ A := hAeq ▸ by simp
  have ha1 : a1 ∈ A := hAeq ▸ by simp
  have ha2 : a2 ∈ A := hAeq ▸ by simp
  have hb0 : b0 ∈ Aᶜ := hAceq ▸ by simp
  have hb1 : b1 ∈ Aᶜ := hAceq ▸ by simp
  have hb2 : b2 ∈ Aᶜ := hAceq ▸ by simp
  have hTA_card : (T ∩ A).card = 2 := by
    obtain ⟨hFpos, _, _, hF1, _⟩ := hV T
    have hFT := F_eq_of_card_eq 3 A u T hT
    have hlt : (T ∩ A).card < 3 := by
      have hle : (T ∩ A).card ≤ 3 := hT ▸ Finset.card_le_card Finset.inter_subset_left
      by_contra hge
      have heq : T ∩ A = T := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      exact hTA (heq ▸ Finset.inter_subset_right)
    have hge2 : 2 ≤ (T ∩ A).card := by
      by_contra hlt2
      push Not at hlt2
      interval_cases hk : (T ∩ A).card
      · rw [pow_zero] at hFT; omega
      · rw [pow_one] at hFT
        have hsubAc : T ⊆ Aᶜ := hF1.mp (by omega)
        have h0 : T ∩ A = ∅ := by
          ext z; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
          exact fun hzT hzA => (Finset.mem_compl.mp (hsubAc hzT)) hzA
        rw [h0, Finset.card_empty] at hk; omega
    omega
  have hTAc_card : (T ∩ Aᶜ).card = 1 := by
    have := card_inter_add_compl 3 A T; omega
  obtain ⟨y_hit, hy_hit_eq⟩ := Finset.card_eq_one.mp hTAc_card
  have hy_hit_T : y_hit ∈ T := (Finset.mem_inter.mp (hy_hit_eq ▸ Finset.mem_singleton_self y_hit)).1
  have hy_hit_Ac : y_hit ∈ Aᶜ := (Finset.mem_inter.mp (hy_hit_eq ▸ Finset.mem_singleton_self y_hit)).2
  have hdiff_A : (A \ (T ∩ A)).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_right, hA, hTA_card]
  obtain ⟨x_miss, hx_miss_eq⟩ := Finset.card_eq_one.mp hdiff_A
  have hx_miss_A : x_miss ∈ A := (Finset.mem_sdiff.mp (hx_miss_eq ▸ Finset.mem_singleton_self x_miss)).1
  have hTeq : T = insert y_hit (A.erase x_miss) := by
    ext z
    simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro hzT
      by_cases hzA : z ∈ A
      · right
        refine ⟨fun hzx => ?_, hzA⟩
        have hnot := (Finset.mem_sdiff.mp (hx_miss_eq ▸ Finset.mem_singleton_self x_miss)).2
        exact hnot (Finset.mem_inter.mpr ⟨hzx ▸ hzT, hzx ▸ hzA⟩)
      · left
        have hzAc : z ∈ T ∩ Aᶜ := Finset.mem_inter.mpr ⟨hzT, Finset.mem_compl.mpr hzA⟩
        rw [hy_hit_eq, Finset.mem_singleton] at hzAc; exact hzAc
    · rintro (rfl | ⟨hne, hzA⟩)
      · exact hy_hit_T
      · by_contra hzT
        have : z ∈ A \ (T ∩ A) := Finset.mem_sdiff.mpr ⟨hzA, fun h => hzT (Finset.mem_inter.mp h).1⟩
        rw [hx_miss_eq, Finset.mem_singleton] at this; exact hne this
  have hb_all_neg : ∀ y ∈ Aᶜ, ∀ x ∈ A, u (insert y (A.erase x)) = -2 ∧ v (insert y (A.erase x)) = 2 := by
    have hy_hit_neg : ∀ x ∈ A, u (insert y_hit (A.erase x)) = -2 ∧ v (insert y_hit (A.erase x)) = 2 := by
      rcases hdich_y y_hit hy_hit_Ac with h0 | h2
      · exfalso; rw [hTeq] at hu; have := (h0 x_miss hx_miss_A).1; omega
      · exact h2
    have e01_01 := four_set_sum_zero A u v hA hV a0 a1 a2 ha0 ha1 ha2 ha01 ha02 ha12 b0 b1 b2 hb0 hb1 hb2 hb01 hb02 hb12
    have e02_01 := four_set_sum_zero A u v hA hV a0 a2 a1 ha0 ha2 ha1 ha02 ha01 ha12.symm b0 b1 b2 hb0 hb1 hb2 hb01 hb02 hb12
    have e12_01 := four_set_sum_zero A u v hA hV a1 a2 a0 ha1 ha2 ha0 ha12 ha01.symm ha02.symm b0 b1 b2 hb0 hb1 hb2 hb01 hb02 hb12
    have e01_02 := four_set_sum_zero A u v hA hV a0 a1 a2 ha0 ha1 ha2 ha01 ha02 ha12 b0 b2 b1 hb0 hb2 hb1 hb02 hb01 hb12.symm
    have e01_12 := four_set_sum_zero A u v hA hV a0 a1 a2 ha0 ha1 ha2 ha01 ha02 ha12 b1 b2 b0 hb1 hb2 hb0 hb12 hb01.symm hb02.symm
    have h_y0 : u (insert b0 (A.erase a2)) = 0 ∨ u (insert b0 (A.erase a2)) = -2 := by
      rcases hdich_y b0 hb0 with h | h <;> [left; right] <;> exact (h a2 ha2).1
    have h_y1 : u (insert b1 (A.erase a2)) = 0 ∨ u (insert b1 (A.erase a2)) = -2 := by
      rcases hdich_y b1 hb1 with h | h <;> [left; right] <;> exact (h a2 ha2).1
    have h_y2 : u (insert b2 (A.erase a2)) = 0 ∨ u (insert b2 (A.erase a2)) = -2 := by
      rcases hdich_y b2 hb2 with h | h <;> [left; right] <;> exact (h a2 ha2).1
    have h_x0 : u (insert a0 (Aᶜ.erase b2)) = 0 ∨ u (insert a0 (Aᶜ.erase b2)) = 2 := by
      rcases hdich_x a0 ha0 with h | h <;> [left; right] <;> exact (h b2 hb2).2
    have h_x1 : u (insert a1 (Aᶜ.erase b2)) = 0 ∨ u (insert a1 (Aᶜ.erase b2)) = 2 := by
      rcases hdich_x a1 ha1 with h | h <;> [left; right] <;> exact (h b2 hb2).2
    have h_x2 : u (insert a2 (Aᶜ.erase b2)) = 0 ∨ u (insert a2 (Aᶜ.erase b2)) = 2 := by
      rcases hdich_x a2 ha2 with h | h <;> [left; right] <;> exact (h b2 hb2).2
    have hy0_eq : u (insert b0 (A.erase a1)) = u (insert b0 (A.erase a2)) ∧
                  u (insert b0 (A.erase a0)) = u (insert b0 (A.erase a2)) := by
      rcases hdich_y b0 hb0 with h | h <;> simp [(h a0 ha0).1, (h a1 ha1).1, (h a2 ha2).1]
    have hy1_eq : u (insert b1 (A.erase a1)) = u (insert b1 (A.erase a2)) ∧
                  u (insert b1 (A.erase a0)) = u (insert b1 (A.erase a2)) := by
      rcases hdich_y b1 hb1 with h | h <;> simp [(h a0 ha0).1, (h a1 ha1).1, (h a2 ha2).1]
    have hx0_eq : u (insert a0 (Aᶜ.erase b1)) = u (insert a0 (Aᶜ.erase b2)) ∧
                  u (insert a0 (Aᶜ.erase b0)) = u (insert a0 (Aᶜ.erase b2)) := by
      rcases hdich_x a0 ha0 with h | h <;> simp [(h b0 hb0).2, (h b1 hb1).2, (h b2 hb2).2]
    have hx1_eq : u (insert a1 (Aᶜ.erase b1)) = u (insert a1 (Aᶜ.erase b2)) ∧
                  u (insert a1 (Aᶜ.erase b0)) = u (insert a1 (Aᶜ.erase b2)) := by
      rcases hdich_x a1 ha1 with h | h <;> simp [(h b0 hb0).2, (h b1 hb1).2, (h b2 hb2).2]
    have hit_one : u (insert b0 (A.erase a2)) = -2 ∨ u (insert b1 (A.erase a2)) = -2 ∨
                   u (insert b2 (A.erase a2)) = -2 := by
      rw [hAceq] at hy_hit_Ac
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy_hit_Ac
      rcases hy_hit_Ac with rfl | rfl | rfl
      · left; exact (hy_hit_neg a2 ha2).1
      · right; left; exact (hy_hit_neg a2 ha2).1
      · right; right; exact (hy_hit_neg a2 ha2).1
    have all3_y : u (insert b0 (A.erase a2)) = -2 ∧ u (insert b1 (A.erase a2)) = -2 ∧
                  u (insert b2 (A.erase a2)) = -2 := by omega
    intro y hy
    rw [hAceq] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with hy0 | hy1 | hy2
    · rw [hy0]; rcases hdich_y b0 hb0 with h | h
      · exfalso; linarith [(h a2 ha2).1, all3_y.1]
      · exact h
    · rw [hy1]; rcases hdich_y b1 hb1 with h | h
      · exfalso; linarith [(h a2 ha2).1, all3_y.2.1]
      · exact h
    · rw [hy2]; rcases hdich_y b2 hb2 with h | h
      · exfalso; linarith [(h a2 ha2).1, all3_y.2.2]
      · exact h
  have ha_all_pos : ∀ x ∈ A, ∀ y ∈ Aᶜ, v (insert x (Aᶜ.erase y)) = -2 ∧ u (insert x (Aᶜ.erase y)) = 2 := by
    have e01 := four_set_sum_zero A u v hA hV a0 a1 a2 ha0 ha1 ha2 ha01 ha02 ha12 b0 b1 b2 hb0 hb1 hb2 hb01 hb02 hb12
    have e02 := four_set_sum_zero A u v hA hV a0 a2 a1 ha0 ha2 ha1 ha02 ha01 ha12.symm b0 b1 b2 hb0 hb1 hb2 hb01 hb02 hb12
    have hb0_a2 := (hb_all_neg b0 hb0 a2 ha2).1
    have hb1_a2 := (hb_all_neg b1 hb1 a2 ha2).1
    have hb0_a1 := (hb_all_neg b0 hb0 a1 ha1).1
    have hb1_a1 := (hb_all_neg b1 hb1 a1 ha1).1
    have hx0 : u (insert a0 (Aᶜ.erase b2)) = 0 ∨ u (insert a0 (Aᶜ.erase b2)) = 2 := by
      rcases hdich_x a0 ha0 with h | h <;> [left; right] <;> exact (h b2 hb2).2
    have hx1 : u (insert a1 (Aᶜ.erase b2)) = 0 ∨ u (insert a1 (Aᶜ.erase b2)) = 2 := by
      rcases hdich_x a1 ha1 with h | h <;> [left; right] <;> exact (h b2 hb2).2
    have hx2 : u (insert a2 (Aᶜ.erase b2)) = 0 ∨ u (insert a2 (Aᶜ.erase b2)) = 2 := by
      rcases hdich_x a2 ha2 with h | h <;> [left; right] <;> exact (h b2 hb2).2
    have all3_x : u (insert a0 (Aᶜ.erase b2)) = 2 ∧ u (insert a1 (Aᶜ.erase b2)) = 2 ∧
                  u (insert a2 (Aᶜ.erase b2)) = 2 := by omega
    intro x hx
    rw [hAeq] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx0 | hx1 | hx2
    · rw [hx0]; rcases hdich_x a0 ha0 with h | h
      · exfalso; linarith [(h b2 hb2).2, all3_x.1]
      · exact h
    · rw [hx1]; rcases hdich_x a1 ha1 with h | h
      · exfalso; linarith [(h b2 hb2).2, all3_x.2.1]
      · exact h
    · rw [hx2]; rcases hdich_x a2 ha2 with h | h
      · exfalso; linarith [(h b2 hb2).2, all3_x.2.2]
      · exact h
  set X5 : Finset (Fin 6) := Finset.univ.erase b2
  have hX5_card : X5.card = 5 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ b2), Finset.card_univ, Fintype.card_fin]
  have hX5_A : (X5 ∩ A).card = 3 := by
    have : X5 ∩ A = A := by
      ext z; simp only [X5, Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => h.2, fun hz => ⟨fun h => (Finset.mem_compl.mp hb2) (h ▸ hz), hz⟩⟩
    rw [this, hA]
  have hX5_Ac : (X5 ∩ Aᶜ).card = 2 := by
    have := card_inter_add_compl 3 A X5; omega
  have hsum_X5 : (∑ R ∈ X5.powersetCard 3, u R = -6) ∧ (∑ R ∈ X5.powersetCard 3, v R = 6) := by
    have hpart : X5.powersetCard 3 =
        insert A ((A.image (fun x => insert b0 (A.erase x))) ∪
                  (A.image (fun x => insert b1 (A.erase x))) ∪
                  (A.image (fun x => insert x (Aᶜ.erase b2)))) := by
      ext R
      simp only [Finset.mem_powersetCard, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hsub, hcard⟩
        have hb2_not : b2 ∉ R := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
        have hb01_sub : R ∩ Aᶜ ⊆ {b0, b1} := by
          intro z hz
          have hzAc := (Finset.mem_inter.mp hz).2
          rw [hAceq] at hzAc
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzAc ⊢
          rcases hzAc with rfl | rfl | rfl
          · left; rfl
          · right; rfl
          · exact absurd (Finset.mem_inter.mp hz).1 hb2_not
        have hle2 : (R ∩ Aᶜ).card ≤ 2 :=
          (Finset.card_le_card hb01_sub).trans (by rw [Finset.card_pair hb01])
        interval_cases hk : (R ∩ Aᶜ).card
        · left
          have hRA : (R ∩ A).card = 3 := by have := card_inter_add_compl 3 A R; omega
          exact Finset.eq_of_subset_of_card_le
            ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm.subset.trans
              Finset.inter_subset_right) (by omega)
        · right; left
          obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hk
          have hyR : y ∈ R := (Finset.mem_inter.mp (hy_eq ▸ Finset.mem_singleton_self y)).1
          have hy_in : y ∈ ({b0, b1} : Finset (Fin 6)) :=
            hb01_sub (hy_eq ▸ Finset.mem_singleton_self y)
          have hRA : (R ∩ A).card = 2 := by have := card_inter_add_compl 3 A R; omega
          have hdiff : (A \ (R ∩ A)).card = 1 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_right, hA, hRA]
          obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hdiff
          have hxA : x ∈ A := (Finset.mem_sdiff.mp (hx_eq ▸ Finset.mem_singleton_self x)).1
          have hReq : R = insert y (A.erase x) := by
            ext z; simp only [Finset.mem_insert, Finset.mem_erase]
            constructor
            · intro hzR
              by_cases hzA : z ∈ A
              · right; refine ⟨fun hzx => ?_, hzA⟩
                exact (Finset.mem_sdiff.mp (hx_eq ▸ Finset.mem_singleton_self x)).2
                  (Finset.mem_inter.mpr ⟨hzx ▸ hzR, hzx ▸ hzA⟩)
              · left
                have : z ∈ R ∩ Aᶜ := Finset.mem_inter.mpr ⟨hzR, Finset.mem_compl.mpr hzA⟩
                rw [hy_eq, Finset.mem_singleton] at this; exact this
            · rintro (rfl | ⟨hne, hzA⟩)
              · exact hyR
              · by_contra hzR
                have : z ∈ A \ (R ∩ A) := Finset.mem_sdiff.mpr ⟨hzA, fun h => hzR (Finset.mem_inter.mp h).1⟩
                rw [hx_eq, Finset.mem_singleton] at this; exact hne this
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in
          rcases hy_in with rfl | rfl
          · left; exact ⟨x, hxA, hReq.symm⟩
          · right; exact ⟨x, hxA, hReq.symm⟩
        · right; right
          have hRA : (R ∩ A).card = 1 := by have := card_inter_add_compl 3 A R; omega
          obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hRA
          have hxR : x ∈ R := (Finset.mem_inter.mp (hx_eq ▸ Finset.mem_singleton_self x)).1
          have hxA : x ∈ A := (Finset.mem_inter.mp (hx_eq ▸ Finset.mem_singleton_self x)).2
          have hRAc_eq : R ∩ Aᶜ = {b0, b1} :=
            Finset.eq_of_subset_of_card_le hb01_sub (by rw [Finset.card_pair hb01, hk])
          have hAc_er : Aᶜ.erase b2 = {b0, b1} := by
            ext z; simp only [hAceq, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hne, rfl | rfl | rfl⟩ <;> [left; right; exfalso] <;> first | rfl | exact hne rfl
            · rintro (rfl | rfl) <;> simp [hb02, hb12]
          refine ⟨x, hxA, ?_⟩
          ext z; simp only [hAc_er, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (hzx | hzb0 | hzb1)
            · rw [hzx]; exact hxR
            · rw [hzb0]; exact (Finset.mem_inter.mp (hRAc_eq.symm ▸ by simp : b0 ∈ R ∩ Aᶜ)).1
            · rw [hzb1]; exact (Finset.mem_inter.mp (hRAc_eq.symm ▸ by simp : b1 ∈ R ∩ Aᶜ)).1
          · intro hzR
            by_cases hzA : z ∈ A
            · left
              have : z ∈ R ∩ A := Finset.mem_inter.mpr ⟨hzR, hzA⟩
              rw [hx_eq, Finset.mem_singleton] at this; exact this
            · right
              have : z ∈ R ∩ Aᶜ := Finset.mem_inter.mpr ⟨hzR, Finset.mem_compl.mpr hzA⟩
              rw [hRAc_eq] at this; simp at this; exact this
      · rintro (hR | ((⟨x, hxA, hR⟩ | ⟨x, hxA, hR⟩) | ⟨x, hxA, hR⟩))
        · rw [hR]
          exact ⟨fun z hz => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_compl.mp hb2) (h ▸ hz), Finset.mem_univ z⟩, hA⟩
        · rw [← hR]
          refine ⟨fun z hz => Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ z⟩,
                  swap_card 3 A hA b0 (Finset.mem_compl.mp hb0) x hxA⟩
          rw [h] at hz; rcases Finset.mem_insert.mp hz with h0 | h1
          · exact hb02 h0.symm
          · exact (Finset.mem_compl.mp hb2) (Finset.mem_of_mem_erase h1)
        · rw [← hR]
          refine ⟨fun z hz => Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ z⟩,
                  swap_card 3 A hA b1 (Finset.mem_compl.mp hb1) x hxA⟩
          rw [h] at hz; rcases Finset.mem_insert.mp hz with h0 | h1
          · exact hb12 h0.symm
          · exact (Finset.mem_compl.mp hb2) (Finset.mem_of_mem_erase h1)
        · rw [← hR]
          refine ⟨fun z hz => Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ z⟩,
                  swap_card 3 Aᶜ hAc x (by simp [hxA]) b2 hb2⟩
          rw [h] at hz; rcases Finset.mem_insert.mp hz with h0 | h1
          · exact (Finset.mem_compl.mp hb2) (h0 ▸ hxA)
          · exact (Finset.mem_erase.mp h1).1 rfl
    set S0 := A.image (fun x => insert b0 (A.erase x))
    set S1 := A.image (fun x => insert b1 (A.erase x))
    set S2 := A.image (fun x => insert x (Aᶜ.erase b2))
    have hA_not : A ∉ (S0 ∪ S1) ∪ S2 := by
      simp only [Finset.mem_union, not_or]
      refine ⟨⟨swap_not_mem_A 3 A b0 (Finset.mem_compl.mp hb0),
               swap_not_mem_A 3 A b1 (Finset.mem_compl.mp hb1)⟩, ?_⟩
      intro h; obtain ⟨x, _, heq⟩ := Finset.mem_image.mp h
      have : b0 ∈ A := heq ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hb02, hb0⟩)
      exact (Finset.mem_compl.mp hb0) this
    have hd01 : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]; intro R h0 h1
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h0
      obtain ⟨x', _, heq⟩ := Finset.mem_image.mp h1
      have : b0 ∈ insert b1 (A.erase x') := heq ▸ Finset.mem_insert_self b0 _
      rcases Finset.mem_insert.mp this with h | h
      · exact hb01 h
      · exact (Finset.mem_compl.mp hb0) (Finset.mem_of_mem_erase h)
    have hd012 : Disjoint (S0 ∪ S1) S2 := by
      rw [Finset.disjoint_left]; intro R h01 h2
      obtain ⟨x', hx'A, rfl⟩ := Finset.mem_image.mp h2
      have hcard_inter : (insert x' (Aᶜ.erase b2) ∩ Aᶜ).card = 2 := by
        have heq : insert x' (Aᶜ.erase b2) ∩ Aᶜ = Aᶜ.erase b2 := by
          ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨rfl | h, hzAc⟩
            · exact absurd hx'A (Finset.mem_compl.mp hzAc)
            · exact h
          · intro h; exact ⟨Or.inr h, h.2⟩
        rw [heq, Finset.card_erase_of_mem hb2, hAc]
      rcases Finset.mem_union.mp h01 with h0 | h1
      · obtain ⟨x, _, heq⟩ := Finset.mem_image.mp h0
        have := swap_inter_Ac_card 3 A b0 (Finset.mem_compl.mp hb0) x
        rw [heq] at this; omega
      · obtain ⟨x, _, heq⟩ := Finset.mem_image.mp h1
        have := swap_inter_Ac_card 3 A b1 (Finset.mem_compl.mp hb1) x
        rw [heq] at this; omega
    have hinj2 : Set.InjOn (fun x => insert x (Aᶜ.erase b2)) (A : Set (Fin 6)) := by
      intro x₁ hx₁ x₂ _hx₂ heq
      dsimp only at heq
      have hx₁_in : x₁ ∈ insert x₂ (Aᶜ.erase b2) := heq ▸ Finset.mem_insert_self x₁ _
      rcases Finset.mem_insert.mp hx₁_in with rfl | h
      · rfl
      · exact absurd hx₁ (Finset.mem_compl.mp (Finset.mem_of_mem_erase h))
    have hsu0 : ∑ R ∈ S0, u R = -6 := by
      rw [Finset.sum_image (swap_injOn 3 A b0 (Finset.mem_compl.mp hb0))]
      rw [Finset.sum_congr rfl (fun x hx => (hb_all_neg b0 hb0 x hx).1)]
      simp [hA]
    have hsu1 : ∑ R ∈ S1, u R = -6 := by
      rw [Finset.sum_image (swap_injOn 3 A b1 (Finset.mem_compl.mp hb1))]
      rw [Finset.sum_congr rfl (fun x hx => (hb_all_neg b1 hb1 x hx).1)]
      simp [hA]
    have hsu2 : ∑ R ∈ S2, u R = 6 := by
      rw [Finset.sum_image hinj2]
      rw [Finset.sum_congr rfl (fun x hx => (ha_all_pos x hx b2 hb2).2)]
      simp [hA]
    have hsv0 : ∑ R ∈ S0, v R = 6 := by
      rw [Finset.sum_image (swap_injOn 3 A b0 (Finset.mem_compl.mp hb0))]
      rw [Finset.sum_congr rfl (fun x hx => (hb_all_neg b0 hb0 x hx).2)]
      simp [hA]
    have hsv1 : ∑ R ∈ S1, v R = 6 := by
      rw [Finset.sum_image (swap_injOn 3 A b1 (Finset.mem_compl.mp hb1))]
      rw [Finset.sum_congr rfl (fun x hx => (hb_all_neg b1 hb1 x hx).2)]
      simp [hA]
    have hsv2 : ∑ R ∈ S2, v R = -6 := by
      rw [Finset.sum_image hinj2]
      rw [Finset.sum_congr rfl (fun x hx => (ha_all_pos x hx b2 hb2).1)]
      simp [hA]
    constructor
    · rw [hpart, Finset.sum_insert hA_not, u_A_eq_zero 3 A u v hA hV, zero_add,
          Finset.sum_union hd012, Finset.sum_union hd01, hsu0, hsu1, hsu2]; norm_num
    · rw [hpart, Finset.sum_insert hA_not, v_A_eq_zero 3 A u v hA hV, zero_add,
          Finset.sum_union hd012, Finset.sum_union hd01, hsv0, hsv1, hsv2]; norm_num
  obtain ⟨_, _, hmul5, _, _⟩ := hV X5
  unfold F G at hmul5
  rw [hX5_card, hX5_A, hX5_Ac, hsum_X5.1, hsum_X5.2] at hmul5
  norm_num at hmul5

end BalancedPolyDichotomy
