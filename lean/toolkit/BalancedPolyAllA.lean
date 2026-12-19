import Mathlib

/-!
# Balanced multilinear factor zero-edge theorem: k = 1 (all a ≥ 3), k = 2 (all a ≥ 4), and a ≤ 5

Toolkit brick 2jg extending bricks 2ja (BalancedPolyFactor.lean), 2jc (BalancedPolyMoebius.lean),
and 2jd (BalancedPolyDichotomy.lean) for row d3cc2a9dd8f7
(piece 4 of 4 of certified cut 584ac8c5435e, L2 t0 30p, defs none).

Given 3 ≤ a, A : Finset (Fin (2 * a)) with A.card = a, and u v : Finset (Fin (2 * a)) → ℤ
satisfying Valid a A u v:
- u_v_eq_zero_of_inter_Ac_eq_one (all a ≥ 3): every a-set R with (R ∩ Aᶜ).card = 1
  has u R = 0 ∧ v R = 0 (uniform proof via mod-4 parity on X_x = (A.erase x) ∪ {y₁, y₂}
  and double-counting against Y = A ∪ {y₁, y₂}).
- u_v_eq_zero_of_inter_A_eq_one (all a ≥ 3): symmetric result for (R ∩ A).card = 1.
- u_v_eq_zero_of_inter_Ac_eq_two (all a ≥ 4): every a-set R with (R ∩ Aᶜ).card = 2
  has u R = 0 ∧ v R = 0 (double-counting + integer Cauchy-Schwarz on M ≤ 5 exceptions).
- u_v_eq_zero_of_inter_A_eq_two (all a ≥ 4): symmetric result for (R ∩ A).card = 2.
- no_neg_u_of_a_le_five: complete proof of row d3cc2a9dd8f7 for all 3 ≤ a ≤ 5.

Break attempt: dropping F X * G X = 2^X.card on (a+2)-sets allows all (a-1,1)-sets
for a single y ∈ Aᶜ with |S_y| = 3 to satisfy Valid on all sets of size ≤ a + 1
(for y alone, F(A ∪ {y}) = 2^(a-2), G(A ∪ {y}) = 8); both the mod-4 parity on
(A.erase x) ∪ {y₁, y₂} and the (a+2)-set A ∪ {y₁, y₂} are genuinely required.
Created with AI assistance.
-/

namespace BalancedPolyZeroEdge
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


/-! ## Uniform k = 1 vanishing (all a ≥ 3) and k = 2 vanishing (all a ≥ 4) -/

/-- Exact exponent bounds for any a-set R with (R ∩ Aᶜ).card = 2. -/
lemma inter_Ac_eq_two_param (a : ℕ) (A : Finset (Fin (2 * a)))
    (u v : Finset (Fin (2 * a)) → ℤ) (ha : 3 ≤ a) (hV : Valid a A u v)
    (R : Finset (Fin (2 * a))) (hR : R.card = a) (hRAc : (R ∩ Aᶜ).card = 2) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ a - 1 ∧
      u R = (2 : ℤ) ^ d - (2 : ℤ) ^ (a - 2) ∧
      v R = (2 : ℤ) ^ (a - d) - 4 := by
  have hRA : (R ∩ A).card = a - 2 := by
    have := card_inter_add_compl a A R; omega
  obtain ⟨d, hdle, hF, hG⟩ := F_G_eq_pow_two a A u v hV R
  rw [hR] at hdle hG
  obtain ⟨_, _, _, hF1, hG1⟩ := hV R
  have hd1 : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, pow_zero] at hF
    have hsub : R ⊆ Aᶜ := hF1.mp hF
    have : R ∩ Aᶜ = R := Finset.inter_eq_left.mpr hsub
    rw [this, hR] at hRAc; omega
  have hda : d ≤ a - 1 := by
    by_contra h0
    have hdeq : d = a := by omega
    rw [hdeq, Nat.sub_self, pow_zero] at hG
    have hsub : R ⊆ A := hG1.mp hG
    have : R ∩ A = R := Finset.inter_eq_left.mpr hsub
    rw [this, hR] at hRA; omega
  have hF' := F_eq_of_card_eq a A u R hR
  have hG' := G_eq_of_card_eq a A v R hR
  rw [hRA] at hF'
  rw [hRAc] at hG'
  refine ⟨d, hd1, hda, by linarith, by norm_num at hG'; linarith⟩

/-- Key weighted nonnegativity for any (a-2, 2)-set Q:
4 * u Q + 2^(a-1) * v Q is either 0 (when d ∈ {a-1, a-2}) or ≥ 3 * 2^(a-1). -/
lemma weighted_two_dichotomy (a d : ℕ) (ha : 3 ≤ a) (hd1 : 1 ≤ d) (hda : d ≤ a - 1) :
    let w : ℤ := 4 * ((2 : ℤ) ^ d - (2 : ℤ) ^ (a - 2)) + (2 : ℤ) ^ (a - 1) * ((2 : ℤ) ^ (a - d) - 4)
    (d = a - 1 ∨ d = a - 2 → w = 0) ∧
    (d ≤ a - 3 → 3 * (2 : ℤ) ^ (a - 1) ≤ w) := by
  intro w
  have h2a1 : (2 : ℤ) ^ (a - 1) = 2 * (2 : ℤ) ^ (a - 2) := by
    calc (2 : ℤ) ^ (a - 1) = (2 : ℤ) ^ ((a - 2) + 1) := by congr 1; omega
      _ = (2 : ℤ) ^ (a - 2) * 2 := by rw [pow_succ]
      _ = 2 * (2 : ℤ) ^ (a - 2) := by ring
  constructor
  · rintro (rfl | rfl)
    · have hsub : a - (a - 1) = 1 := by omega
      dsimp only [w]; rw [hsub, pow_one, h2a1]; ring
    · have hsub : a - (a - 2) = 2 := by omega
      dsimp only [w]; rw [hsub]; norm_num
  · intro hd3
    have h4a : 4 ≤ a := by omega
    by_cases hdeq : d = a - 3
    · have hsub : a - d = 3 := by omega
      have h2a2 : (2 : ℤ) ^ (a - 2) = 2 * (2 : ℤ) ^ (a - 3) := by
        calc (2 : ℤ) ^ (a - 2) = (2 : ℤ) ^ ((a - 3) + 1) := by congr 1; omega
          _ = (2 : ℤ) ^ (a - 3) * 2 := by rw [pow_succ]
          _ = 2 * (2 : ℤ) ^ (a - 3) := by ring
      dsimp only [w]; rw [hsub, hdeq, h2a1, h2a2]; norm_num; ring_nf; linarith
    · have h4 : 4 ≤ a - d := by omega
      have hge16 : (16 : ℤ) ≤ (2 : ℤ) ^ (a - d) := by
        calc (16 : ℤ) = (2 : ℤ) ^ 4 := by norm_num
          _ ≤ (2 : ℤ) ^ (a - d) := pow_le_pow_right₀ (by norm_num) h4
      have hpos1 : (0 : ℤ) < (2 : ℤ) ^ d := by positivity
      have hpos2 : (0 : ℤ) < (2 : ℤ) ^ (a - 1) := by positivity
      dsimp only [w]
      nlinarith

/-- Decomposition of powersetCard a of X_x = insert y₁ (insert y₂ (A.erase x)). -/
lemma powersetCard_X_x (a : ℕ) (A : Finset (Fin (2 * a))) (hA : A.card = a)
    (y₁ y₂ : Fin (2 * a)) (hy₁ : y₁ ∉ A) (hy₂ : y₂ ∉ A) (hy12 : y₁ ≠ y₂)
    (x : Fin (2 * a)) (hx : x ∈ A) :
    let Xx := insert y₁ (insert y₂ (A.erase x))
    let R₁ := insert y₁ (A.erase x)
    let R₂ := insert y₂ (A.erase x)
    let Q := fun x' => insert y₁ (insert y₂ ((A.erase x).erase x'))
    Xx.powersetCard a = insert R₁ (insert R₂ ((A.erase x).image Q)) ∧
    R₁ ≠ R₂ ∧ R₁ ∉ (A.erase x).image Q ∧ R₂ ∉ (A.erase x).image Q ∧
    Set.InjOn Q (A.erase x : Set (Fin (2 * a))) := by
  intro Xx R₁ R₂ Q
  have h12 : R₁ ≠ R₂ := by
    intro h
    have : y₁ ∈ R₂ := h ▸ Finset.mem_insert_self y₁ _
    rcases Finset.mem_insert.mp this with heq | hmem
    · exact hy12 heq
    · exact hy₁ (Finset.mem_of_mem_erase hmem)
  have hR₁_not : R₁ ∉ (A.erase x).image Q := by
    intro h; obtain ⟨x', _, heq⟩ := Finset.mem_image.mp h
    have : y₂ ∈ R₁ := heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self y₂ _)
    rcases Finset.mem_insert.mp this with heq' | hmem
    · exact hy12 heq'.symm
    · exact hy₂ (Finset.mem_of_mem_erase hmem)
  have hR₂_not : R₂ ∉ (A.erase x).image Q := by
    intro h; obtain ⟨x', _, heq⟩ := Finset.mem_image.mp h
    have : y₁ ∈ R₂ := heq ▸ Finset.mem_insert_self y₁ _
    rcases Finset.mem_insert.mp this with heq' | hmem
    · exact hy12 heq'
    · exact hy₁ (Finset.mem_of_mem_erase hmem)
  have hinj : Set.InjOn Q (A.erase x : Set (Fin (2 * a))) := by
    intro x₁ hx₁ x₂ hx₂ heq
    by_contra hne
    have hmem : x₁ ∈ Q x₂ := by
      dsimp only [Q]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨hne, hx₁⟩))
    rw [← heq] at hmem
    dsimp only [Q] at hmem
    rcases Finset.mem_insert.mp hmem with h1 | h1
    · exact hy₁ (h1 ▸ Finset.mem_of_mem_erase hx₁)
    · rcases Finset.mem_insert.mp h1 with h2 | h2
      · exact hy₂ (h2 ▸ Finset.mem_of_mem_erase hx₁)
      · exact (Finset.mem_erase.mp h2).1 rfl
  refine ⟨?_, h12, hR₁_not, hR₂_not, hinj⟩
  have hAer : (A.erase x).card = a - 1 := by rw [Finset.card_erase_of_mem hx, hA]
  ext S
  simp only [Finset.mem_powersetCard, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ⟨hSsub, hScard⟩
    by_cases h1 : y₁ ∈ S
    · by_cases h2 : y₂ ∈ S
      · right; right
        have hsubA : (S.erase y₁).erase y₂ ⊆ A.erase x := by
          intro z hz
          have hz2 := Finset.mem_erase.mp hz
          have hz1 := Finset.mem_erase.mp hz2.2
          have hzX := hSsub hz1.2
          rcases Finset.mem_insert.mp hzX with rfl | hrest
          · exact (hz1.1 rfl).elim
          · rcases Finset.mem_insert.mp hrest with rfl | hA'
            · exact (hz2.1 rfl).elim
            · exact hA'
        have h2le : 2 ≤ a := by
          have hpair : ({y₁, y₂} : Finset _) ⊆ S := by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
          have := Finset.card_le_card hpair; rw [Finset.card_pair hy12, hScard] at this; exact this
        have hcard_er : ((S.erase y₁).erase y₂).card = a - 2 := by
          have hy₂in : y₂ ∈ S.erase y₁ := Finset.mem_erase.mpr ⟨hy12.symm, h2⟩
          rw [Finset.card_erase_of_mem hy₂in, Finset.card_erase_of_mem h1, hScard]; omega
        have hdiff_card : ((A.erase x) \ ((S.erase y₁).erase y₂)).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsubA, hAer, hcard_er]; omega
        obtain ⟨x', hx'eq⟩ := Finset.card_eq_one.mp hdiff_card
        have hx'mem : x' ∈ (A.erase x) \ ((S.erase y₁).erase y₂) :=
          hx'eq ▸ Finset.mem_singleton_self x'
        have hx'A : x' ∈ A.erase x := (Finset.mem_sdiff.mp hx'mem).1
        refine ⟨x', hx'A, ?_⟩
        dsimp only [Q]
        ext z
        simp only [Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | rfl | ⟨hzne, hzA⟩)
          · exact h1
          · exact h2
          · by_contra hzS
            have : z ∈ (A.erase x) \ ((S.erase y₁).erase y₂) := by
              rw [Finset.mem_sdiff]; refine ⟨Finset.mem_erase.mpr hzA, ?_⟩
              intro hz'; exact hzS (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz'))
            rw [hx'eq, Finset.mem_singleton] at this
            exact hzne this
        · intro hzS
          by_cases hz1 : z = y₁
          · left; exact hz1
          · by_cases hz2 : z = y₂
            · right; left; exact hz2
            · right; right
              have hz' : z ∈ (S.erase y₁).erase y₂ :=
                Finset.mem_erase.mpr ⟨hz2, Finset.mem_erase.mpr ⟨hz1, hzS⟩⟩
              refine ⟨?_, Finset.mem_erase.mp (hsubA hz')⟩
              rintro rfl
              exact (Finset.mem_sdiff.mp hx'mem).2 hz'
      · left
        have hsubR1 : S ⊆ R₁ := by
          intro z hz
          have hzX := hSsub hz
          rcases Finset.mem_insert.mp hzX with hz1 | hrest
          · rw [hz1]; exact Finset.mem_insert_self y₁ _
          · rcases Finset.mem_insert.mp hrest with hz2 | hA'
            · exact (h2 (hz2 ▸ hz)).elim
            · exact Finset.mem_insert_of_mem hA'
        have hR1c : R₁.card = a := swap_card a A hA y₁ hy₁ x hx
        exact Finset.eq_of_subset_of_card_le hsubR1 (by omega)
    · by_cases h2 : y₂ ∈ S
      · right; left
        have hsubR2 : S ⊆ R₂ := by
          intro z hz
          have hzX := hSsub hz
          rcases Finset.mem_insert.mp hzX with hz1 | hrest
          · exact (h1 (hz1 ▸ hz)).elim
          · rcases Finset.mem_insert.mp hrest with hz2 | hA'
            · rw [hz2]; exact Finset.mem_insert_self y₂ _
            · exact Finset.mem_insert_of_mem hA'
        have hR2c : R₂.card = a := swap_card a A hA y₂ hy₂ x hx
        exact Finset.eq_of_subset_of_card_le hsubR2 (by omega)
      · exfalso
        have hsubA : S ⊆ A.erase x := by
          intro z hz
          rcases Finset.mem_insert.mp (hSsub hz) with hz1 | hrest
          · exact (h1 (hz1 ▸ hz)).elim
          · rcases Finset.mem_insert.mp hrest with hz2 | hA'
            · exact (h2 (hz2 ▸ hz)).elim
            · exact hA'
        have hle := Finset.card_le_card hsubA
        omega
  · rintro (rfl | rfl | ⟨x', hx', rfl⟩)
    · refine ⟨?_, swap_card a A hA y₁ hy₁ x hx⟩
      intro z hz; rcases Finset.mem_insert.mp hz with hz1 | hA'
      · rw [hz1]; exact Finset.mem_insert_self y₁ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hA')
    · refine ⟨?_, swap_card a A hA y₂ hy₂ x hx⟩
      intro z hz; rcases Finset.mem_insert.mp hz with hz2 | hA'
      · rw [hz2]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self y₂ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hA')
    · refine ⟨?_, ?_⟩
      · intro z hz; dsimp only [Q] at hz
        rcases Finset.mem_insert.mp hz with hz1 | h1
        · rw [hz1]; exact Finset.mem_insert_self y₁ _
        · rcases Finset.mem_insert.mp h1 with hz2 | h2
          · rw [hz2]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self y₂ _)
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase h2))
      · dsimp only [Q]
        have hy₂not : y₂ ∉ (A.erase x).erase x' := fun h =>
          hy₂ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
        have hy₁not : y₁ ∉ insert y₂ ((A.erase x).erase x') := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨hy12, fun h => hy₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))⟩
        rw [Finset.card_insert_of_notMem hy₁not, Finset.card_insert_of_notMem hy₂not,
            Finset.card_erase_of_mem hx', hAer]
        have : 1 ≤ (A.erase x).card := Finset.card_pos.mpr ⟨x', hx'⟩
        omega

/-- Card and intersection properties of X_x and Q x'. -/
lemma X_x_cards (a : ℕ) (A : Finset (Fin (2 * a))) (hA : A.card = a)
    (y₁ y₂ : Fin (2 * a)) (hy₁ : y₁ ∉ A) (hy₂ : y₂ ∉ A) (hy12 : y₁ ≠ y₂)
    (x : Fin (2 * a)) (hx : x ∈ A) :
    let Xx := insert y₁ (insert y₂ (A.erase x))
    Xx.card = a + 1 ∧ (Xx ∩ A).card = a - 1 ∧ (Xx ∩ Aᶜ).card = 2 := by
  intro Xx
  have hAer : (A.erase x).card = a - 1 := by rw [Finset.card_erase_of_mem hx, hA]
  have hy₂not : y₂ ∉ A.erase x := fun h => hy₂ (Finset.mem_of_mem_erase h)
  have hy₁not : y₁ ∉ insert y₂ (A.erase x) := by
    simp only [Finset.mem_insert, not_or]; exact ⟨hy12, fun h => hy₁ (Finset.mem_of_mem_erase h)⟩
  have hcard : Xx.card = a + 1 := by
    dsimp only [Xx]
    rw [Finset.card_insert_of_notMem hy₁not, Finset.card_insert_of_notMem hy₂not, hAer]
    have : 1 ≤ A.card := Finset.card_pos.mpr ⟨x, hx⟩
    omega
  have hAc : Xx ∩ Aᶜ = {y₁, y₂} := by
    ext z; dsimp only [Xx]
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_compl, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | hA', hzA⟩
      · left; rfl
      · right; rfl
      · exact (hzA (Finset.mem_of_mem_erase hA')).elim
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hy₁⟩
      · exact ⟨Or.inr (Or.inl rfl), hy₂⟩
  have hAc_card : (Xx ∩ Aᶜ).card = 2 := by rw [hAc, Finset.card_pair hy12]
  have hA_card : (Xx ∩ A).card = a - 1 := by
    have := card_inter_add_compl a A Xx; omega
  exact ⟨hcard, hA_card, hAc_card⟩

lemma Q_cards (a : ℕ) (A : Finset (Fin (2 * a))) (hA : A.card = a)
    (y₁ y₂ : Fin (2 * a)) (hy₁ : y₁ ∉ A) (hy₂ : y₂ ∉ A) (hy12 : y₁ ≠ y₂)
    (x x' : Fin (2 * a)) (hx : x ∈ A) (hx' : x' ∈ A.erase x) :
    let Qx := insert y₁ (insert y₂ ((A.erase x).erase x'))
    Qx.card = a ∧ (Qx ∩ Aᶜ).card = 2 := by
  intro Qx
  have hAer : (A.erase x).card = a - 1 := by rw [Finset.card_erase_of_mem hx, hA]
  have hy₂not : y₂ ∉ (A.erase x).erase x' := fun h =>
    hy₂ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  have hy₁not : y₁ ∉ insert y₂ ((A.erase x).erase x') := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hy12, fun h => hy₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))⟩
  have hcard : Qx.card = a := by
    dsimp only [Qx]
    rw [Finset.card_insert_of_notMem hy₁not, Finset.card_insert_of_notMem hy₂not,
        Finset.card_erase_of_mem hx', hAer]
    have : 1 ≤ (A.erase x).card := Finset.card_pos.mpr ⟨x', hx'⟩
    omega
  have hAc : Qx ∩ Aᶜ = {y₁, y₂} := by
    ext z; dsimp only [Qx]
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_compl, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | hA', hzA⟩
      · left; rfl
      · right; rfl
      · exact (hzA (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hA'))).elim
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hy₁⟩
      · exact ⟨Or.inr (Or.inl rfl), hy₂⟩
  exact ⟨hcard, by rw [hAc, Finset.card_pair hy12]⟩

/-- For any y₁ ≠ y₂ ∈ Aᶜ and x ∈ A, F(X_x) = 2^D with D ≤ a - 1 and D ≠ a - 2. -/
theorem X_x_exponent_bounds (a : ℕ) (A : Finset (Fin (2 * a)))
    (u v : Finset (Fin (2 * a)) → ℤ) (ha : 3 ≤ a) (hA : A.card = a) (hV : Valid a A u v)
    (y₁ y₂ : Fin (2 * a)) (hy₁ : y₁ ∉ A) (hy₂ : y₂ ∉ A) (hy12 : y₁ ≠ y₂)
    (x : Fin (2 * a)) (hx : x ∈ A) :
    let Xx := insert y₁ (insert y₂ (A.erase x))
    ∃ D : ℕ, 1 ≤ D ∧ D ≤ a - 1 ∧ D ≠ a - 2 ∧
      F a A u Xx = (2 : ℤ) ^ D ∧ G a A v Xx = (2 : ℤ) ^ (a + 1 - D) := by
  intro Xx
  obtain ⟨hXcard, hXA, hXAc⟩ := X_x_cards a A hA y₁ y₂ hy₁ hy₂ hy12 x hx
  obtain ⟨hpow, h12, hR₁n, hR₂n, hinj⟩ := powersetCard_X_x a A hA y₁ y₂ hy₁ hy₂ hy12 x hx
  set R₁ := insert y₁ (A.erase x)
  set R₂ := insert y₂ (A.erase x)
  set Q := fun x' => insert y₁ (insert y₂ ((A.erase x).erase x'))
  have hF_Xx : F a A u Xx = (2 : ℤ) ^ (a - 1) + u R₁ + u R₂ + ∑ x' ∈ A.erase x, u (Q x') := by
    unfold F
    rw [hXA, hpow, Finset.sum_insert (by simp [h12, hR₁n]), Finset.sum_insert hR₂n,
        Finset.sum_image hinj]; ring
  have hG_Xx : G a A v Xx = 4 + v R₁ + v R₂ + ∑ x' ∈ A.erase x, v (Q x') := by
    unfold G
    rw [hXAc, hpow, Finset.sum_insert (by simp [h12, hR₁n]), Finset.sum_insert hR₂n,
        Finset.sum_image hinj]; norm_num; ring
  have hR_cancel : ∀ y, y ∉ A → 4 * u (insert y (A.erase x)) + (2 : ℤ) ^ (a - 1) * v (insert y (A.erase x)) = 0 := by
    intro y hy
    rcases dichotomy_insert_Ac a A u v ha hA hV y hy with h0 | ⟨_, hS⟩
    · obtain ⟨hu0, hv0⟩ := h0 x hx; rw [hu0, hv0]; ring
    · by_cases hmem : x ∈ A.filter (fun z => u (insert y (A.erase z)) ≠ 0)
      · obtain ⟨hu, hv⟩ := hS x hmem
        have h2a1 : (2 : ℤ) ^ (a - 1) = 2 * (2 : ℤ) ^ (a - 2) := by
          calc (2 : ℤ) ^ (a - 1) = (2 : ℤ) ^ ((a - 2) + 1) := by congr 1; omega
            _ = (2 : ℤ) ^ (a - 2) * 2 := by rw [pow_succ]
            _ = 2 * (2 : ℤ) ^ (a - 2) := by ring
        rw [hu, hv, h2a1]; ring
      · simp only [Finset.mem_filter, hx, true_and, not_not] at hmem
        obtain ⟨e, _, hu_eq, hv_eq⟩ := inter_Ac_eq_one_param a A u v ha hV
          (insert y (A.erase x)) (swap_card a A hA y hy x hx) (swap_inter_Ac_card a A y hy x)
        have he0 : e = 0 := by
          have hpow' : (2 : ℤ) ^ (a - 1 - e) = (2 : ℤ) ^ (a - 1) := by linarith
          have hnat : (2 : ℕ) ^ (a - 1 - e) = 2 ^ (a - 1) := by exact_mod_cast hpow'
          have := (Nat.pow_right_injective (by norm_num : 2 ≤ 2)) hnat; omega
        rw [hmem, hv_eq, he0]; norm_num
  have hw_term : ∀ x' ∈ A.erase x,
      let w := 4 * u (Q x') + (2 : ℤ) ^ (a - 1) * v (Q x')
      w = 0 ∨ 3 * (2 : ℤ) ^ (a - 1) ≤ w := by
    intro x' hx'
    obtain ⟨hQc, hQAc⟩ := Q_cards a A hA y₁ y₂ hy₁ hy₂ hy12 x x' hx hx'
    obtain ⟨d, hd1, hda, hu_eq, hv_eq⟩ := inter_Ac_eq_two_param a A u v ha hV (Q x') hQc hQAc
    obtain ⟨h0, hge⟩ := weighted_two_dichotomy a d ha hd1 hda
    rw [hu_eq, hv_eq]
    by_cases h1 : d = a - 1 ∨ d = a - 2
    · left; exact h0 h1
    · right; exact hge (by omega)
  have hW : 4 * F a A u Xx + (2 : ℤ) ^ (a - 1) * G a A v Xx =
      8 * (2 : ℤ) ^ (a - 1) + ∑ x' ∈ A.erase x, (4 * u (Q x') + (2 : ℤ) ^ (a - 1) * v (Q x')) := by
    rw [hF_Xx, hG_Xx, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hc1 := hR_cancel y₁ hy₁
    have hc2 := hR_cancel y₂ hy₂
    linarith
  obtain ⟨D, hDle, hF_eq, hG_eq⟩ := F_G_eq_pow_two a A u v hV Xx
  rw [hXcard] at hDle hG_eq
  obtain ⟨_, _, _, hF1, hG1⟩ := hV Xx
  have hD1 : 1 ≤ D := by
    by_contra h0
    have hD0 : D = 0 := by omega
    rw [hD0, pow_zero] at hF_eq
    have hsub : Xx ⊆ Aᶜ := hF1.mp hF_eq
    have : Xx ∩ Aᶜ = Xx := Finset.inter_eq_left.mpr hsub
    rw [this, hXcard] at hXAc; omega
  have hDa : D ≤ a := by
    by_contra h0
    have hDeq : D = a + 1 := by omega
    rw [hDeq, Nat.sub_self, pow_zero] at hG_eq
    have hsub : Xx ⊆ A := hG1.mp hG_eq
    have : Xx ∩ A = Xx := Finset.inter_eq_left.mpr hsub
    rw [this, hXcard] at hXA; omega
  have hno_two_pow : ∑ x' ∈ A.erase x, (4 * u (Q x') + (2 : ℤ) ^ (a - 1) * v (Q x')) ≠ 2 * (2 : ℤ) ^ (a - 1) := by
    intro hsum
    have hpos : (0 : ℤ) < (2 : ℤ) ^ (a - 1) := by positivity
    by_cases hall : ∀ x' ∈ A.erase x, 4 * u (Q x') + (2 : ℤ) ^ (a - 1) * v (Q x') = 0
    · rw [Finset.sum_eq_zero hall] at hsum; linarith
    · push Not at hall
      obtain ⟨x₀, hx₀, hne0⟩ := hall
      have hge₀ : 3 * (2 : ℤ) ^ (a - 1) ≤ 4 * u (Q x₀) + (2 : ℤ) ^ (a - 1) * v (Q x₀) :=
        (hw_term x₀ hx₀).resolve_left hne0
      have hnonneg : ∀ x' ∈ A.erase x, 0 ≤ 4 * u (Q x') + (2 : ℤ) ^ (a - 1) * v (Q x') := by
        intro x' hx'
        rcases hw_term x' hx' with h0 | h3
        · linarith
        · linarith
      have hle_sum := Finset.single_le_sum hnonneg hx₀
      linarith
  have hD_ne_a : D ≠ a := by
    intro hDeq
    rw [hDeq] at hF_eq hG_eq
    have hsub : a + 1 - a = 1 := by omega
    rw [hsub, pow_one] at hG_eq
    have h2a : (2 : ℤ) ^ a = 2 * (2 : ℤ) ^ (a - 1) := by
      calc (2 : ℤ) ^ a = (2 : ℤ) ^ ((a - 1) + 1) := by congr 1; omega
        _ = (2 : ℤ) ^ (a - 1) * 2 := by rw [pow_succ]
        _ = 2 * (2 : ℤ) ^ (a - 1) := by ring
    rw [hF_eq, hG_eq, h2a] at hW
    exact hno_two_pow (by linarith)
  have hD_ne_a2 : D ≠ a - 2 := by
    intro hDeq
    rw [hDeq] at hF_eq hG_eq
    have hsub : a + 1 - (a - 2) = 3 := by omega
    rw [hsub] at hG_eq
    have h2a1 : (2 : ℤ) ^ (a - 1) = 2 * (2 : ℤ) ^ (a - 2) := by
      calc (2 : ℤ) ^ (a - 1) = (2 : ℤ) ^ ((a - 2) + 1) := by congr 1; omega
        _ = (2 : ℤ) ^ (a - 2) * 2 := by rw [pow_succ]
        _ = 2 * (2 : ℤ) ^ (a - 2) := by ring
    rw [hF_eq, hG_eq] at hW
    norm_num at hW
    exact hno_two_pow (by linarith)
  exact ⟨D, hD1, by omega, hD_ne_a2, hF_eq, hG_eq⟩

/-- Double-counting decomposition of powersetCard a of Y = insert y₁ (insert y₂ A). -/
lemma double_count_Y (a : ℕ) (A : Finset (Fin (2 * a))) (hA : A.card = a)
    (y₁ y₂ : Fin (2 * a)) (hy₁ : y₁ ∉ A) (hy₂ : y₂ ∉ A) (hy12 : y₁ ≠ y₂)
    (w : Finset (Fin (2 * a)) → ℤ) (hwA : w A = 0) :
    let Y := insert y₁ (insert y₂ A)
    let Xx := fun x => insert y₁ (insert y₂ (A.erase x))
    let R₁ := fun x => insert y₁ (A.erase x)
    let R₂ := fun x => insert y₂ (A.erase x)
    ∑ x ∈ A, (∑ R ∈ (Xx x).powersetCard a, w R) =
      2 * (∑ R ∈ Y.powersetCard a, w R) - ∑ x ∈ A, (w (R₁ x) + w (R₂ x)) := by
  intro Y Xx R₁ R₂
  have hsub : ∀ x ∈ A, (Xx x).powersetCard a ⊆ Y.powersetCard a := by
    intro x _ S hS
    rw [Finset.mem_powersetCard] at hS ⊢
    refine ⟨fun z hz => ?_, hS.2⟩
    rcases Finset.mem_insert.mp (hS.1 hz) with hz1 | h1
    · rw [hz1]; exact Finset.mem_insert_self y₁ _
    · rcases Finset.mem_insert.mp h1 with hz2 | h2
      · rw [hz2]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self y₂ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase h2))
  have hlhs : ∑ x ∈ A, (∑ R ∈ (Xx x).powersetCard a, w R) =
      ∑ R ∈ Y.powersetCard a, ((A.filter (fun x => R ∈ (Xx x).powersetCard a)).card : ℤ) * w R := by
    calc ∑ x ∈ A, (∑ R ∈ (Xx x).powersetCard a, w R)
        = ∑ x ∈ A, ∑ R ∈ Y.powersetCard a, if R ∈ (Xx x).powersetCard a then w R else 0 := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hsub x hx)]
      _ = ∑ R ∈ Y.powersetCard a, ∑ x ∈ A, if R ∈ (Xx x).powersetCard a then w R else 0 :=
          Finset.sum_comm
      _ = ∑ R ∈ Y.powersetCard a, ((A.filter (fun x => R ∈ (Xx x).powersetCard a)).card : ℤ) * w R := by
          refine Finset.sum_congr rfl fun R _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hfilt : ∀ R ∈ Y.powersetCard a,
      A.filter (fun x => R ∈ (Xx x).powersetCard a) = A \ R := by
    intro R hR
    rw [Finset.mem_powersetCard] at hR
    ext x
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_sdiff, hR.2, and_true]
    constructor
    · rintro ⟨hxA, hRsub⟩
      refine ⟨hxA, fun hxR => ?_⟩
      rcases Finset.mem_insert.mp (hRsub hxR) with h1 | h1
      · exact hy₁ (h1 ▸ hxA)
      · rcases Finset.mem_insert.mp h1 with h2 | h2
        · exact hy₂ (h2 ▸ hxA)
        · exact (Finset.mem_erase.mp h2).1 rfl
    · rintro ⟨hxA, hxR⟩
      refine ⟨hxA, fun z hz => ?_⟩
      rcases Finset.mem_insert.mp (hR.1 hz) with hz1 | h1
      · rw [hz1]; exact Finset.mem_insert_self y₁ _
      · rcases Finset.mem_insert.mp h1 with hz2 | h2
        · rw [hz2]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self y₂ _)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨fun h => hxR (h ▸ hz), h2⟩))
  have hR_card_sdiff : ∀ R ∈ Y.powersetCard a,
      (A \ R).card = (R ∩ Aᶜ).card := by
    intro R hR
    rw [Finset.mem_powersetCard] at hR
    have h1 : (A \ R).card + (R ∩ A).card = a := by
      have := Finset.card_sdiff_add_card_inter A R
      rw [Finset.inter_comm, hA] at this; exact this
    have h2 := card_inter_add_compl a A R
    omega
  have hR_Ac_sub : ∀ R ∈ Y.powersetCard a, R ∩ Aᶜ ⊆ {y₁, y₂} := by
    intro R hR z hz
    rw [Finset.mem_powersetCard] at hR
    obtain ⟨hzR, hzA⟩ := Finset.mem_inter.mp hz
    rw [Finset.mem_compl] at hzA
    rcases Finset.mem_insert.mp (hR.1 hzR) with hz1 | h1
    · rw [hz1]; simp
    · rcases Finset.mem_insert.mp h1 with hz2 | h2
      · rw [hz2]; simp
      · exact (hzA h2).elim
  have hR_Ac_le : ∀ R ∈ Y.powersetCard a, (R ∩ Aᶜ).card ≤ 2 := fun R hR =>
    le_trans (Finset.card_le_card (hR_Ac_sub R hR)) (by rw [Finset.card_pair hy12])
  have hdiff : 2 * (∑ R ∈ Y.powersetCard a, w R) - ∑ x ∈ A, (∑ R ∈ (Xx x).powersetCard a, w R) =
      ∑ R ∈ Y.powersetCard a, ((2 : ℤ) - ((R ∩ Aᶜ).card : ℤ)) * w R := by
    rw [hlhs, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun R hR => ?_
    rw [hfilt R hR, hR_card_sdiff R hR]; ring
  have hfilt1 : (Y.powersetCard a).filter (fun R => (R ∩ Aᶜ).card = 1) =
      A.image R₁ ∪ A.image R₂ := by
    ext R
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨⟨hRsub, hRc⟩, hAc1⟩
      have hsub12 := hR_Ac_sub R (Finset.mem_powersetCard.mpr ⟨hRsub, hRc⟩)
      obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hAc1
      have hy_mem : y ∈ ({y₁, y₂} : Finset _) := hsub12 (hy_eq ▸ Finset.mem_singleton_self y)
      have hdiff1 : (A \ R).card = 1 := by
        rw [hR_card_sdiff R (Finset.mem_powersetCard.mpr ⟨hRsub, hRc⟩), hAc1]
      obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hdiff1
      have hxA : x ∈ A := (Finset.mem_sdiff.mp (hx_eq ▸ Finset.mem_singleton_self x)).1
      have hxR : x ∉ R := (Finset.mem_sdiff.mp (hx_eq ▸ Finset.mem_singleton_self x)).2
      have hReq : R = insert y (A.erase x) := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          by_cases hzA : z ∈ A
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => hxR (h ▸ hz), hzA⟩)
          · have : z ∈ R ∩ Aᶜ := Finset.mem_inter.mpr ⟨hz, Finset.mem_compl.mpr hzA⟩
            rw [hy_eq, Finset.mem_singleton] at this
            rw [this]; exact Finset.mem_insert_self y _
        · have hyA : y ∉ A := by
            rcases Finset.mem_insert.mp hy_mem with rfl | h2
            · exact hy₁
            · rw [Finset.mem_singleton.mp h2]; exact hy₂
          rw [swap_card a A hA y hyA x hxA, hRc]
      rcases Finset.mem_insert.mp hy_mem with rfl | h2
      · left; exact ⟨x, hxA, hReq.symm⟩
      · right; rw [Finset.mem_singleton.mp h2] at hReq; exact ⟨x, hxA, hReq.symm⟩
    · rintro (⟨x, hxA, rfl⟩ | ⟨x, hxA, rfl⟩)
      · refine ⟨⟨?_, swap_card a A hA y₁ hy₁ x hxA⟩, swap_inter_Ac_card a A y₁ hy₁ x⟩
        intro z hz; rcases Finset.mem_insert.mp hz with hz1 | hA'
        · rw [hz1]; exact Finset.mem_insert_self y₁ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hA'))
      · refine ⟨⟨?_, swap_card a A hA y₂ hy₂ x hxA⟩, swap_inter_Ac_card a A y₂ hy₂ x⟩
        intro z hz; rcases Finset.mem_insert.mp hz with hz2 | hA'
        · rw [hz2]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self y₂ _)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hA'))
  have hdisj : Disjoint (A.image R₁) (A.image R₂) := by
    rw [Finset.disjoint_left]
    intro R h1 h2
    obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨x₂, _, heq⟩ := Finset.mem_image.mp h2
    have : y₁ ∈ R₂ x₂ := heq ▸ Finset.mem_insert_self y₁ _
    rcases Finset.mem_insert.mp this with h | h
    · exact hy12 h
    · exact hy₁ (Finset.mem_of_mem_erase h)
  have hsum_eq : ∑ R ∈ Y.powersetCard a, ((2 : ℤ) - ((R ∩ Aᶜ).card : ℤ)) * w R =
      ∑ x ∈ A, (w (R₁ x) + w (R₂ x)) := by
    have hsub_sum : ∑ R ∈ Y.powersetCard a, ((2 : ℤ) - ((R ∩ Aᶜ).card : ℤ)) * w R =
        ∑ R ∈ (Y.powersetCard a).filter (fun R => (R ∩ Aᶜ).card = 1), w R := by
      rw [← Finset.sum_filter_add_sum_filter_not (Y.powersetCard a) (fun R => (R ∩ Aᶜ).card = 1)]
      have hpart1 : ∑ R ∈ (Y.powersetCard a).filter (fun R => (R ∩ Aᶜ).card = 1),
          ((2 : ℤ) - ((R ∩ Aᶜ).card : ℤ)) * w R =
          ∑ R ∈ (Y.powersetCard a).filter (fun R => (R ∩ Aᶜ).card = 1), w R := by
        refine Finset.sum_congr rfl fun R hR => ?_
        have h1 := (Finset.mem_filter.mp hR).2; rw [h1]; norm_num
      have hpart2 : ∑ R ∈ (Y.powersetCard a).filter (fun R => ¬ (R ∩ Aᶜ).card = 1),
          ((2 : ℤ) - ((R ∩ Aᶜ).card : ℤ)) * w R = 0 := by
        refine Finset.sum_eq_zero fun R hR => ?_
        obtain ⟨hRY, hne1⟩ := Finset.mem_filter.mp hR
        have hle := hR_Ac_le R hRY
        by_cases h0 : (R ∩ Aᶜ).card = 0
        · have hRA : R = A := by
            have hsubA : R ⊆ A := by
              intro z hz; by_contra hzA
              have : z ∈ R ∩ Aᶜ := Finset.mem_inter.mpr ⟨hz, Finset.mem_compl.mpr hzA⟩
              have := Finset.card_pos.mpr ⟨z, this⟩; omega
            exact Finset.eq_of_subset_of_card_le hsubA (by rw [(Finset.mem_powersetCard.mp hRY).2, hA])
          rw [hRA, hwA, mul_zero]
        · have h2 : (R ∩ Aᶜ).card = 2 := by omega
          rw [h2]; norm_num
      rw [hpart1, hpart2, add_zero]
    rw [hsub_sum, hfilt1, Finset.sum_union hdisj,
        Finset.sum_image (swap_injOn a A y₁ hy₁),
        Finset.sum_image (swap_injOn a A y₂ hy₂), Finset.sum_add_distrib]
  linarith

/-- Mod-4 parity on X_x: for any y₁ ≠ y₂ ∈ Aᶜ, the active sets S_{y₁} and S_{y₂}
cannot have one empty and one of size 3. -/
lemma same_activity_pair (a : ℕ) (A : Finset (Fin (2 * a)))
    (u v : Finset (Fin (2 * a)) → ℤ) (ha : 3 ≤ a) (hA : A.card = a) (hV : Valid a A u v)
    (y₁ y₂ : Fin (2 * a)) (hy₁ : y₁ ∉ A) (hy₂ : y₂ ∉ A) (hy12 : y₁ ≠ y₂) :
    let S₁ := A.filter (fun x => u (insert y₁ (A.erase x)) ≠ 0)
    let S₂ := A.filter (fun x => u (insert y₂ (A.erase x)) ≠ 0)
    Even (S₁.card + S₂.card) := by
  intro S₁ S₂
  set Q := fun x x' => insert y₁ (insert y₂ ((A.erase x).erase x'))
  set m := fun x => ((A.erase x).filter (fun x' => v (Q x x') = -2)).card
  set c := fun x => (if x ∈ S₁ then 1 else 0) + (if x ∈ S₂ then 1 else 0)
  have hv_mod4 : ∀ x ∈ A, (4 : ℤ) ∣ G a A v (insert y₁ (insert y₂ (A.erase x))) := by
    intro x hx
    obtain ⟨D, _, hDle, _, _, hGeq⟩ := X_x_exponent_bounds a A u v ha hA hV y₁ y₂ hy₁ hy₂ hy12 x hx
    rw [hGeq]
    have h2le : 2 ≤ a + 1 - D := by omega
    refine ⟨(2 : ℤ) ^ (a + 1 - D - 2), ?_⟩
    calc (2 : ℤ) ^ (a + 1 - D) = (2 : ℤ) ^ (2 + (a + 1 - D - 2)) := by congr 1; omega
      _ = (2 : ℤ) ^ 2 * (2 : ℤ) ^ (a + 1 - D - 2) := by rw [pow_add]
      _ = 4 * (2 : ℤ) ^ (a + 1 - D - 2) := by norm_num
  have hv_R : ∀ y, y ∉ A → ∀ x ∈ A,
      v (insert y (A.erase x)) = if x ∈ A.filter (fun z => u (insert y (A.erase z)) ≠ 0) then 2 else 0 := by
    intro y hy x hx
    rcases dichotomy_insert_Ac a A u v ha hA hV y hy with h0 | ⟨_, hS⟩
    · have hnot : x ∉ A.filter (fun z => u (insert y (A.erase z)) ≠ 0) := by
        simp [hx, (h0 x hx).1]
      simp [hnot, (h0 x hx).2]
    · by_cases hmem : x ∈ A.filter (fun z => u (insert y (A.erase z)) ≠ 0)
      · simp [hmem, (hS x hmem).2]
      · simp only [hmem, ↓reduceIte]
        simp only [Finset.mem_filter, hx, true_and, not_not] at hmem
        obtain ⟨e, _, hu_eq, hv_eq⟩ := inter_Ac_eq_one_param a A u v ha hV
          (insert y (A.erase x)) (swap_card a A hA y hy x hx) (swap_inter_Ac_card a A y hy x)
        have he0 : e = 0 := by
          have hpow' : (2 : ℤ) ^ (a - 1 - e) = (2 : ℤ) ^ (a - 1) := by linarith
          have hnat : (2 : ℕ) ^ (a - 1 - e) = 2 ^ (a - 1) := by exact_mod_cast hpow'
          have := (Nat.pow_right_injective (by norm_num : 2 ≤ 2)) hnat; omega
        rw [hv_eq, he0]; norm_num
  have hv_Q_mod4 : ∀ x ∈ A, ∀ x' ∈ A.erase x,
      (4 : ℤ) ∣ (v (Q x x') + if v (Q x x') = -2 then 2 else 0) := by
    intro x hx x' hx'
    obtain ⟨hQc, hQAc⟩ := Q_cards a A hA y₁ y₂ hy₁ hy₂ hy12 x x' hx hx'
    obtain ⟨d, _, hda, _, hv_eq⟩ := inter_Ac_eq_two_param a A u v ha hV (Q x x') hQc hQAc
    by_cases hd : d = a - 1
    · have hsub : a - d = 1 := by omega
      have hv2 : v (Q x x') = -2 := by rw [hv_eq, hsub]; norm_num
      simp [hv2]
    · have h2le : 2 ≤ a - d := by omega
      have hdvd : (4 : ℤ) ∣ (2 : ℤ) ^ (a - d) := by
        refine ⟨(2 : ℤ) ^ (a - d - 2), ?_⟩
        calc (2 : ℤ) ^ (a - d) = (2 : ℤ) ^ (2 + (a - d - 2)) := by congr 1; omega
          _ = 4 * (2 : ℤ) ^ (a - d - 2) := by rw [pow_add]; norm_num
      have hne : v (Q x x') ≠ -2 := by
        rw [hv_eq]
        have h4le : (4 : ℤ) ≤ (2 : ℤ) ^ (a - d) := by
          calc (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
            _ ≤ (2 : ℤ) ^ (a - d) := pow_le_pow_right₀ (by norm_num) h2le
        linarith
      simp only [hne, ↓reduceIte, add_zero]
      rw [hv_eq]
      exact dvd_sub hdvd (dvd_refl 4)
  have hmc_mod2 : ∀ x ∈ A, (2 : ℤ) ∣ ((c x : ℤ) - (m x : ℤ)) := by
    intro x hx
    obtain ⟨_, _, hXAc⟩ := X_x_cards a A hA y₁ y₂ hy₁ hy₂ hy12 x hx
    obtain ⟨hpow, h12, hR₁n, hR₂n, hinj⟩ := powersetCard_X_x a A hA y₁ y₂ hy₁ hy₂ hy12 x hx
    have hG_eq : G a A v (insert y₁ (insert y₂ (A.erase x))) =
        4 + 2 * (c x : ℤ) + ∑ x' ∈ A.erase x, v (Q x x') := by
      unfold G
      rw [hXAc, hpow, Finset.sum_insert (by simp [h12, hR₁n]), Finset.sum_insert hR₂n,
          Finset.sum_image hinj, hv_R y₁ hy₁ x hx, hv_R y₂ hy₂ x hx]
      dsimp only [c, S₁, S₂]; split_ifs <;> norm_num <;> ring
    have hsum_dvd : (4 : ℤ) ∣ (∑ x' ∈ A.erase x, v (Q x x') + 2 * (m x : ℤ)) := by
      have hm_eq : 2 * (m x : ℤ) = ∑ x' ∈ A.erase x, if v (Q x x') = -2 then (2 : ℤ) else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; dsimp only [m]; ring
      rw [hm_eq, ← Finset.sum_add_distrib]
      exact Finset.dvd_sum fun x' hx' => hv_Q_mod4 x hx x' hx'
    have h4G := hv_mod4 x hx
    rw [hG_eq] at h4G
    have h4diff : (4 : ℤ) ∣ (2 * ((c x : ℤ) - (m x : ℤ))) := by
      have : 2 * ((c x : ℤ) - (m x : ℤ)) =
          (4 + 2 * (c x : ℤ) + ∑ x' ∈ A.erase x, v (Q x x')) -
          (∑ x' ∈ A.erase x, v (Q x x') + 2 * (m x : ℤ)) - 4 := by ring
      rw [this]
      exact dvd_sub (dvd_sub h4G hsum_dvd) (dvd_refl 4)
    obtain ⟨k, hk⟩ := h4diff
    exact ⟨k, by linarith⟩
  have hsum_c : (∑ x ∈ A, (c x : ℤ)) = (S₁.card : ℤ) + (S₂.card : ℤ) := by
    dsimp only [c]
    simp only [Nat.cast_add, Finset.sum_add_distrib, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
               ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h1 : A.filter (fun x => x ∈ S₁) = S₁ := by ext x; simp [S₁]
    have h2 : A.filter (fun x => x ∈ S₂) = S₂ := by ext x; simp [S₂]
    rw [h1, h2]
  have hsum_m_even : Even (∑ x ∈ A, m x) := by
    set P := (A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ v (Q p.1 p.2) = -2)
    have hPcard : P.card = ∑ x ∈ A, m x := by
      have : P.card = ∑ x ∈ A, (A.filter (fun x' => x ≠ x' ∧ v (Q x x') = -2)).card := by
        dsimp only [P]
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.card_filter]
      rw [this]
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1; ext x'
      simp only [Finset.mem_filter, Finset.mem_erase, ne_comm]
      tauto
    rw [← hPcard]
    have hQsym : ∀ x x', Q x x' = Q x' x := by
      intro x x'; dsimp only [Q]; rw [Finset.erase_right_comm]
    set P₁ := P.filter (fun p => p.1 < p.2)
    set P₂ := P.filter (fun p => p.2 < p.1)
    have hP_eq : P = P₁ ∪ P₂ := by
      ext ⟨x, x'⟩
      simp only [P₁, P₂, P, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hmem, hne, hv⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · left; exact ⟨⟨hmem, hne, hv⟩, hlt⟩
        · right; exact ⟨⟨hmem, hne, hv⟩, hgt⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hP_disj : Disjoint P₁ P₂ := by
      rw [Finset.disjoint_left]; intro ⟨x, x'⟩ h1 h2
      have hlt1 := (Finset.mem_filter.mp h1).2
      have hlt2 := (Finset.mem_filter.mp h2).2
      exact lt_asymm hlt1 hlt2
    have hP_bij : P₁.card = P₂.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro ⟨x, x'⟩ h
        simp only [P₁, P₂, P, Finset.mem_filter, Finset.mem_product] at h ⊢
        refine ⟨⟨⟨h.1.1.2, h.1.1.1⟩, h.1.2.1.symm, ?_⟩, h.2⟩
        rw [hQsym]; exact h.1.2.2
      · intro ⟨x₁, x₂⟩ _ ⟨y₁', y₂'⟩ _ heq
        simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.2 heq.1
      · intro ⟨x, x'⟩ h
        refine ⟨(x', x), ?_, rfl⟩
        simp only [P₁, P₂, P, Finset.mem_filter, Finset.mem_product] at h ⊢
        refine ⟨⟨⟨h.1.1.2, h.1.1.1⟩, h.1.2.1.symm, ?_⟩, h.2⟩
        rw [hQsym]; exact h.1.2.2
    rw [hP_eq, Finset.card_union_of_disjoint hP_disj, hP_bij]
    exact ⟨P₂.card, rfl⟩
  have hsum_dvd : (2 : ℤ) ∣ (((S₁.card + S₂.card : ℕ) : ℤ) - ((∑ x ∈ A, m x : ℕ) : ℤ)) := by
    rw [Nat.cast_add, ← hsum_c, Nat.cast_sum, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum hmc_mod2
  obtain ⟨k, hk⟩ := hsum_m_even
  obtain ⟨j, hj⟩ := hsum_dvd
  have hnat_even : 2 ∣ (S₁.card + S₂.card) := by omega
  obtain ⟨t, ht⟩ := hnat_even
  exact ⟨t, by omega⟩

set_option maxHeartbeats 800000 in
/-- Main k = 1 vanishing theorem (all a ≥ 3): every (a-1, 1)-set has u R = 0 ∧ v R = 0. -/
theorem u_v_eq_zero_of_inter_Ac_eq_one (a : ℕ) (A : Finset (Fin (2 * a)))
    (u v : Finset (Fin (2 * a)) → ℤ) (ha : 3 ≤ a) (hA : A.card = a) (hV : Valid a A u v)
    (R : Finset (Fin (2 * a))) (hR : R.card = a) (hRAc : (R ∩ Aᶜ).card = 1) :
    u R = 0 ∧ v R = 0 := by
  obtain ⟨y₁, hy₁_eq⟩ := Finset.card_eq_one.mp hRAc
  have hy₁A : y₁ ∉ A := Finset.mem_compl.mp (Finset.mem_inter.mp (hy₁_eq ▸ Finset.mem_singleton_self y₁)).2
  have hdiff1 : (A \ R).card = 1 := by
    have h1 := Finset.card_sdiff_add_card_inter A R
    have h2 := card_inter_add_compl a A R
    rw [Finset.inter_comm, hA] at h1; omega
  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hdiff1
  have hxA : x ∈ A := (Finset.mem_sdiff.mp (hx_eq ▸ Finset.mem_singleton_self x)).1
  have hxR : x ∉ R := (Finset.mem_sdiff.mp (hx_eq ▸ Finset.mem_singleton_self x)).2
  have hReq : R = insert y₁ (A.erase x) := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      by_cases hzA : z ∈ A
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => hxR (h ▸ hz), hzA⟩)
      · have : z ∈ R ∩ Aᶜ := Finset.mem_inter.mpr ⟨hz, Finset.mem_compl.mpr hzA⟩
        rw [hy₁_eq, Finset.mem_singleton] at this
        rw [this]; exact Finset.mem_insert_self y₁ _
    · rw [swap_card a A hA y₁ hy₁A x hxA, hR]
  rw [hReq]
  rcases dichotomy_insert_Ac a A u v ha hA hV y₁ hy₁A with h0 | ⟨hS₁card, hS₁val⟩
  · exact h0 x hxA
  · exfalso
    have hAc_card : Aᶜ.card = a := card_Ac a A hA
    have hne_er : (Aᶜ.erase y₁).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_compl.mpr hy₁A), hAc_card]; omega
    obtain ⟨y₂, hy₂er⟩ := hne_er
    have hy12 : y₁ ≠ y₂ := (Finset.mem_erase.mp hy₂er).1.symm
    have hy₂A : y₂ ∉ A := Finset.mem_compl.mp (Finset.mem_erase.mp hy₂er).2
    have hS₂_active : (A.filter (fun z => u (insert y₂ (A.erase z)) ≠ 0)).card = 3 ∧
        ∀ z ∈ A.filter (fun z => u (insert y₂ (A.erase z)) ≠ 0),
          u (insert y₂ (A.erase z)) = -((2 : ℤ) ^ (a - 2)) ∧ v (insert y₂ (A.erase z)) = 2 := by
      rcases dichotomy_insert_Ac a A u v ha hA hV y₂ hy₂A with h0 | hact
      · exfalso
        have hS₂0 : (A.filter (fun z => u (insert y₂ (A.erase z)) ≠ 0)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro z hz; simp [(h0 z hz).1]
        have hev := same_activity_pair a A u v ha hA hV y₁ y₂ hy₁A hy₂A hy12
        dsimp only at hev hS₁card
        rw [hS₁card, hS₂0] at hev
        obtain ⟨t, ht⟩ := hev; omega
      · exact hact
    set Y := insert y₁ (insert y₂ A)
    set Xx := fun z => insert y₁ (insert y₂ (A.erase z))
    have hYcard : Y.card = a + 2 := by
      have hy₁n : y₁ ∉ insert y₂ A := by simp [hy12, hy₁A]
      dsimp only [Y]; rw [Finset.card_insert_of_notMem hy₁n, Finset.card_insert_of_notMem hy₂A, hA]
    have hYAc : (Y ∩ Aᶜ).card = 2 := by
      have heq : Y ∩ Aᶜ = {y₁, y₂} := by
        ext z; dsimp only [Y]
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_compl, Finset.mem_singleton]
        constructor
        · rintro ⟨h1 | h2 | h, hzA⟩
          · left; exact h1
          · right; exact h2
          · exact (hzA h).elim
        · rintro (h1 | h2)
          · rw [h1]; exact ⟨Or.inl rfl, hy₁A⟩
          · rw [h2]; exact ⟨Or.inr (Or.inl rfl), hy₂A⟩
      rw [heq, Finset.card_pair hy12]
    have hYA : (Y ∩ A).card = a := by
      have := card_inter_add_compl a A Y; omega
    have hsum_R_u : ∀ y (hy : y ∉ A),
        (A.filter (fun z => u (insert y (A.erase z)) ≠ 0)).card = 3 →
        (∀ z ∈ A.filter (fun z => u (insert y (A.erase z)) ≠ 0),
          u (insert y (A.erase z)) = -((2 : ℤ) ^ (a - 2)) ∧ v (insert y (A.erase z)) = 2) →
        ∑ z ∈ A, u (insert y (A.erase z)) = -3 * (2 : ℤ) ^ (a - 2) ∧
        ∑ z ∈ A, v (insert y (A.erase z)) = 6 := by
      intro y hy hSc hSv
      set Sy := A.filter (fun z => u (insert y (A.erase z)) ≠ 0)
      have hsu : ∑ z ∈ A, u (insert y (A.erase z)) = ∑ z ∈ Sy, u (insert y (A.erase z)) := by
        symm; apply Finset.sum_subset (Finset.filter_subset _ A)
        intro z hzA hnot; simp only [Finset.mem_filter, hzA, true_and, not_not] at hnot; exact hnot
      have hsv : ∑ z ∈ A, v (insert y (A.erase z)) = ∑ z ∈ Sy, v (insert y (A.erase z)) := by
        symm; apply Finset.sum_subset (Finset.filter_subset _ A)
        intro z hzA hnot; simp only [Finset.mem_filter, hzA, true_and, not_not] at hnot
        obtain ⟨e, _, hu_eq, hv_eq⟩ := inter_Ac_eq_one_param a A u v ha hV
          (insert y (A.erase z)) (swap_card a A hA y hy z hzA) (swap_inter_Ac_card a A y hy z)
        have he0 : e = 0 := by
          have hpow' : (2 : ℤ) ^ (a - 1 - e) = (2 : ℤ) ^ (a - 1) := by linarith
          have hnat : (2 : ℕ) ^ (a - 1 - e) = 2 ^ (a - 1) := by exact_mod_cast hpow'
          have := (Nat.pow_right_injective (by norm_num : 2 ≤ 2)) hnat; omega
        rw [hv_eq, he0]; norm_num
      rw [hsu, hsv, Finset.sum_congr rfl (fun z hz => (hSv z hz).1),
          Finset.sum_congr rfl (fun z hz => (hSv z hz).2),
          Finset.sum_const, Finset.sum_const, hSc, nsmul_eq_mul, nsmul_eq_mul]
      exact ⟨by norm_num, by norm_num⟩
    obtain ⟨hsu1, hsv1⟩ := hsum_R_u y₁ hy₁A hS₁card hS₁val
    obtain ⟨hsu2, hsv2⟩ := hsum_R_u y₂ hy₂A hS₂_active.1 hS₂_active.2
    have hdcF := double_count_Y a A hA y₁ y₂ hy₁A hy₂A hy12 u (u_A_eq_zero a A u v hA hV)
    have hdcG := double_count_Y a A hA y₁ y₂ hy₁A hy₂A hy12 v (v_A_eq_zero a A u v hA hV)
    have h2a : (2 : ℤ) ^ a = 2 * (2 : ℤ) ^ (a - 1) := by
      calc (2 : ℤ) ^ a = (2 : ℤ) ^ ((a - 1) + 1) := by congr 1; omega
        _ = 2 * (2 : ℤ) ^ (a - 1) := by rw [pow_succ]; ring
    have h2a1 : (2 : ℤ) ^ (a - 1) = 2 * (2 : ℤ) ^ (a - 2) := by
      calc (2 : ℤ) ^ (a - 1) = (2 : ℤ) ^ ((a - 2) + 1) := by congr 1; omega
        _ = 2 * (2 : ℤ) ^ (a - 2) := by rw [pow_succ]; ring
    have hsum_F : ∑ z ∈ A, ((2 : ℤ) ^ (a - 1) - F a A u (Xx z)) = (2 : ℤ) ^ (a - 1) - 2 * F a A u Y := by
      have hF_X : ∀ z ∈ A, F a A u (Xx z) = (2 : ℤ) ^ (a - 1) + ∑ S ∈ (Xx z).powersetCard a, u S := by
        intro z hz; unfold F; rw [(X_x_cards a A hA y₁ y₂ hy₁A hy₂A hy12 z hz).2.1]
      have hF_Y : F a A u Y = (2 : ℤ) ^ a + ∑ S ∈ Y.powersetCard a, u S := by
        unfold F; rw [hYA]
      rw [Finset.sum_congr rfl (fun z hz => by rw [hF_X z hz])]
      simp only [sub_add_cancel_left, Finset.sum_neg_distrib]
      rw [hdcF, Finset.sum_add_distrib, hsu1, hsu2]
      linarith
    have hsum_G : ∑ z ∈ A, (G a A v (Xx z) - 4) = 2 * G a A v Y - 20 := by
      have hG_X : ∀ z ∈ A, G a A v (Xx z) = 4 + ∑ S ∈ (Xx z).powersetCard a, v S := by
        intro z hz; unfold G; rw [(X_x_cards a A hA y₁ y₂ hy₁A hy₂A hy12 z hz).2.2]; norm_num
      have hG_Y : G a A v Y = 4 + ∑ S ∈ Y.powersetCard a, v S := by
        unfold G; rw [hYAc]; norm_num
      rw [Finset.sum_congr rfl (fun z hz => by rw [hG_X z hz])]
      simp only [add_sub_cancel_left]
      rw [hdcG, Finset.sum_add_distrib, hsv1, hsv2]
      linarith
    set E := A.filter (fun z => F a A u (Xx z) ≠ (2 : ℤ) ^ (a - 1))
    have hE_le : ∀ z ∈ E, F a A u (Xx z) ≤ (2 : ℤ) ^ (a - 3) := by
      intro z hz
      have hzA := (Finset.mem_filter.mp hz).1
      have hne := (Finset.mem_filter.mp hz).2
      obtain ⟨D, _, hDle, hDne2, hFeq, _⟩ := X_x_exponent_bounds a A u v ha hA hV y₁ y₂ hy₁A hy₂A hy12 z hzA
      have hDne1 : D ≠ a - 1 := fun h => hne (h ▸ hFeq)
      rw [hFeq]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hsum_F_E : ∑ z ∈ E, ((2 : ℤ) ^ (a - 1) - F a A u (Xx z)) = (2 : ℤ) ^ (a - 1) - 2 * F a A u Y := by
      rw [← hsum_F]
      apply Finset.sum_subset (Finset.filter_subset _ A)
      intro z hzA hnot
      simp only [Finset.mem_filter, hzA, true_and, not_not] at hnot
      linarith
    have hG_of_not_E : ∀ z ∈ A, z ∉ E → G a A v (Xx z) = 4 := by
      intro z hzA hnot
      dsimp only [E] at hnot
      simp only [Finset.mem_filter, hzA, true_and, not_not] at hnot
      obtain ⟨_, _, hmul, _, _⟩ := hV (Xx z)
      rw [(X_x_cards a A hA y₁ y₂ hy₁A hy₂A hy12 z hzA).1, hnot] at hmul
      have h2a1' : (2 : ℤ) ^ (a + 1) = (2 : ℤ) ^ (a - 1) * 4 := by
        calc (2 : ℤ) ^ (a + 1) = (2 : ℤ) ^ ((a - 1) + 2) := by congr 1; omega
          _ = (2 : ℤ) ^ (a - 1) * 4 := by rw [pow_add]; norm_num
      have hpos : (0 : ℤ) < (2 : ℤ) ^ (a - 1) := by positivity
      nlinarith [hmul, h2a1', hpos]
    have hsum_G_E : ∑ z ∈ E, (G a A v (Xx z) - 4) = 2 * G a A v Y - 20 := by
      rw [← hsum_G]
      apply Finset.sum_subset (Finset.filter_subset _ A)
      intro z hzA hnot; rw [hG_of_not_E z hzA hnot]; norm_num
    have h2a1_3 : (2 : ℤ) ^ (a - 1) = 4 * (2 : ℤ) ^ (a - 3) := by
      calc (2 : ℤ) ^ (a - 1) = (2 : ℤ) ^ ((a - 3) + 2) := by congr 1; omega
        _ = 4 * (2 : ℤ) ^ (a - 3) := by rw [pow_add]; ring
    have hFYpos : 0 < F a A u Y := (hV Y).1
    have hEcard_le : E.card ≤ 1 := by
      have hterm : ∀ z ∈ E, 3 * (2 : ℤ) ^ (a - 3) ≤ (2 : ℤ) ^ (a - 1) - F a A u (Xx z) := by
        intro z hz; have := hE_le z hz; linarith
      have hsum_ge : (E.card : ℤ) * (3 * (2 : ℤ) ^ (a - 3)) ≤ (2 : ℤ) ^ (a - 1) - 2 * F a A u Y := by
        calc (E.card : ℤ) * (3 * (2 : ℤ) ^ (a - 3))
            = ∑ _z ∈ E, (3 * (2 : ℤ) ^ (a - 3)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ z ∈ E, ((2 : ℤ) ^ (a - 1) - F a A u (Xx z)) := Finset.sum_le_sum hterm
          _ = (2 : ℤ) ^ (a - 1) - 2 * F a A u Y := hsum_F_E
      have hpos : (0 : ℤ) < (2 : ℤ) ^ (a - 3) := by positivity
      have hlt : (E.card : ℤ) < 2 := by nlinarith [hsum_ge, h2a1_3, hFYpos, hpos]
      exact_mod_cast (show (E.card : ℤ) ≤ 1 by omega)
    interval_cases hEc : E.card
    · have hEe : E = ∅ := Finset.card_eq_zero.mp hEc
      rw [hEe, Finset.sum_empty] at hsum_F_E hsum_G_E
      have hGY : G a A v Y = 10 := by linarith
      obtain ⟨_, _, hmulY, _, _⟩ := hV Y
      rw [hYcard, hGY] at hmulY
      have hFY : 2 * F a A u Y = (2 : ℤ) ^ (a - 1) := by linarith
      have h2a2' : (2 : ℤ) ^ (a + 2) = 8 * (2 : ℤ) ^ (a - 1) := by
        calc (2 : ℤ) ^ (a + 2) = (2 : ℤ) ^ ((a - 1) + 3) := by congr 1; omega
          _ = 8 * (2 : ℤ) ^ (a - 1) := by rw [pow_add]; ring
      have hpos : (0 : ℤ) < (2 : ℤ) ^ (a - 1) := by positivity
      nlinarith [hmulY, hFY, h2a2', hpos]
    · obtain ⟨x₀, hEe⟩ := Finset.card_eq_one.mp hEc
      have hx₀A : x₀ ∈ A := (Finset.mem_filter.mp (hEe ▸ Finset.mem_singleton_self x₀)).1
      rw [hEe, Finset.sum_singleton] at hsum_F_E hsum_G_E
      have hFrel : F a A u (Xx x₀) = 2 * F a A u Y := by linarith
      obtain ⟨_, _, hmulX, _, _⟩ := hV (Xx x₀)
      obtain ⟨_, _, hmulY, _, _⟩ := hV Y
      rw [(X_x_cards a A hA y₁ y₂ hy₁A hy₂A hy12 x₀ hx₀A).1, hFrel] at hmulX
      rw [hYcard] at hmulY
      have h2a2 : (2 : ℤ) ^ (a + 2) = 2 * (2 : ℤ) ^ (a + 1) := by rw [pow_succ]; ring
      have hGrel : G a A v Y = 4 * G a A v (Xx x₀) := by nlinarith [hmulX, hmulY, h2a2, hFYpos]
      omega

/-- Symmetric k = 1 vanishing theorem (all a ≥ 3): every (1, a-1)-set has u R = 0 ∧ v R = 0. -/
theorem u_v_eq_zero_of_inter_A_eq_one (a : ℕ) (A : Finset (Fin (2 * a)))
    (u v : Finset (Fin (2 * a)) → ℤ) (ha : 3 ≤ a) (hA : A.card = a) (hV : Valid a A u v)
    (R : Finset (Fin (2 * a))) (hR : R.card = a) (hRA : (R ∩ A).card = 1) :
    u R = 0 ∧ v R = 0 := by
  have hV' := valid_symm a A u v hV
  have hAc := card_Ac a A hA
  have hRA' : (R ∩ Aᶜᶜ).card = 1 := by simpa [compl_compl] using hRA
  obtain ⟨hv, hu⟩ := u_v_eq_zero_of_inter_Ac_eq_one a Aᶜ v u ha hAc hV' R hR hRA'
  exact ⟨hu, hv⟩

/-- Integer Cauchy-Schwarz for a Finset S of positive pairs with constant product P:
(S.card : ℤ)^2 * P ≤ (∑ x ∈ S, f x) * (∑ x ∈ S, g x). -/
lemma finset_cauchy_schwarz_const_prod {α : Type*} (S : Finset α) (f g : α → ℤ) (P : ℤ)
    (hf : ∀ x ∈ S, 0 < f x) (hg : ∀ x ∈ S, 0 < g x) (hP : ∀ x ∈ S, f x * g x = P) :
    (S.card : ℤ) ^ 2 * P ≤ (∑ x ∈ S, f x) * (∑ x ∈ S, g x) := by
  have h1 : (∑ x ∈ S, f x) * (∑ y ∈ S, g y) = ∑ x ∈ S, ∑ y ∈ S, f x * g y := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => Finset.mul_sum ..
  have h2 : (S.card : ℤ) ^ 2 * P = ∑ x ∈ S, ∑ y ∈ S, P := by
    simp [Finset.sum_const]; ring
  have hsym : 2 * ((∑ x ∈ S, f x) * (∑ y ∈ S, g y) - (S.card : ℤ) ^ 2 * P) =
      ∑ x ∈ S, ∑ y ∈ S, (f x * g y + f y * g x - 2 * P) := by
    have hcomm : ∑ x ∈ S, ∑ y ∈ S, f y * g x = ∑ x ∈ S, ∑ y ∈ S, f x * g y := Finset.sum_comm
    rw [h1, h2]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hcomm]
    ring
  have hnonneg : ∀ x ∈ S, ∀ y ∈ S, 0 ≤ f x * g y + f y * g x - 2 * P := by
    intro x hx y hy
    have hfx := hf x hx; have hfy := hf y hy
    have hgx := hg x hx; have hgy := hg y hy
    have hPx := hP x hx; have hPy := hP y hy
    have hsq : 0 ≤ (f x * g y - f y * g x) ^ 2 := sq_nonneg _
    have hprod : (f x * g y) * (f y * g x) = P ^ 2 := by
      calc (f x * g y) * (f y * g x) = (f x * g x) * (f y * g y) := by ring
        _ = P * P := by rw [hPx, hPy]
        _ = P ^ 2 := by ring
    have hsum_pos : 0 < f x * g y + f y * g x := by nlinarith
    have hP_pos : 0 < P := by nlinarith
    nlinarith
  have hsum_nn : 0 ≤ ∑ x ∈ S, ∑ y ∈ S, (f x * g y + f y * g x - 2 * P) :=
    Finset.sum_nonneg fun x hx => Finset.sum_nonneg fun y hy => hnonneg x hx y hy
  linarith


set_option maxHeartbeats 800000 in
private lemma F_Xx_eq_pow_of_inter_Ac_eq_two (a : ℕ) (A : Finset (Fin (2 * a)))
    (u v : Finset (Fin (2 * a)) → ℤ) (ha : 4 ≤ a) (hA : A.card = a) (hV : Valid a A u v)
    (y₁ y₂ : Fin (2 * a)) (hy₁A : y₁ ∉ A) (hy₂A : y₂ ∉ A) (hy12 : y₁ ≠ y₂)
    (x₁ : Fin (2 * a)) (hx₁A : x₁ ∈ A) :
    F a A u (insert y₁ (insert y₂ (A.erase x₁))) = (2 : ℤ) ^ (a - 1) := by
  have ha3 : 3 ≤ a := by omega
  set Y := insert y₁ (insert y₂ A)
  set Xx := fun z => insert y₁ (insert y₂ (A.erase z))
  set R₁ := fun z => insert y₁ (A.erase z)
  set R₂ := fun z => insert y₂ (A.erase z)
  have hR1_zero : ∀ z ∈ A, u (R₁ z) = 0 ∧ v (R₁ z) = 0 := fun z hz =>
    u_v_eq_zero_of_inter_Ac_eq_one a A u v ha3 hA hV (R₁ z)
      (swap_card a A hA y₁ hy₁A z hz) (swap_inter_Ac_card a A y₁ hy₁A z)
  have hR2_zero : ∀ z ∈ A, u (R₂ z) = 0 ∧ v (R₂ z) = 0 := fun z hz =>
    u_v_eq_zero_of_inter_Ac_eq_one a A u v ha3 hA hV (R₂ z)
      (swap_card a A hA y₂ hy₂A z hz) (swap_inter_Ac_card a A y₂ hy₂A z)
  have hYcard : Y.card = a + 2 := by
    have hy₁n : y₁ ∉ insert y₂ A := by simp [hy12, hy₁A]
    dsimp only [Y]; rw [Finset.card_insert_of_notMem hy₁n, Finset.card_insert_of_notMem hy₂A, hA]
  have hYAc : (Y ∩ Aᶜ).card = 2 := by
    have heq : Y ∩ Aᶜ = {y₁, y₂} := by
      ext z; dsimp only [Y]
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_compl, Finset.mem_singleton]
      constructor
      · rintro ⟨h1 | h2 | h, hzA⟩
        · left; exact h1
        · right; exact h2
        · exact (hzA h).elim
      · rintro (h1 | h2)
        · rw [h1]; exact ⟨Or.inl rfl, hy₁A⟩
        · rw [h2]; exact ⟨Or.inr (Or.inl rfl), hy₂A⟩
    rw [heq, Finset.card_pair hy12]
  have hYA : (Y ∩ A).card = a := by
    have := card_inter_add_compl a A Y; omega
  have hdcF := double_count_Y a A hA y₁ y₂ hy₁A hy₂A hy12 u (u_A_eq_zero a A u v hA hV)
  have hdcG := double_count_Y a A hA y₁ y₂ hy₁A hy₂A hy12 v (v_A_eq_zero a A u v hA hV)
  have hsu0 : ∑ z ∈ A, (u (R₁ z) + u (R₂ z)) = 0 :=
    Finset.sum_eq_zero fun z hz => by rw [(hR1_zero z hz).1, (hR2_zero z hz).1, add_zero]
  have hsv0 : ∑ z ∈ A, (v (R₁ z) + v (R₂ z)) = 0 :=
    Finset.sum_eq_zero fun z hz => by rw [(hR1_zero z hz).2, (hR2_zero z hz).2, add_zero]
  have h2a : (2 : ℤ) ^ a = 2 * (2 : ℤ) ^ (a - 1) := by
    calc (2 : ℤ) ^ a = (2 : ℤ) ^ ((a - 1) + 1) := by congr 1; omega
      _ = 2 * (2 : ℤ) ^ (a - 1) := by rw [pow_succ]; ring
  have hsum_F : ∑ z ∈ A, ((2 : ℤ) ^ (a - 1) - F a A u (Xx z)) = 4 * (2 : ℤ) ^ (a - 1) - 2 * F a A u Y := by
    have hF_X : ∀ z ∈ A, F a A u (Xx z) = (2 : ℤ) ^ (a - 1) + ∑ S ∈ (Xx z).powersetCard a, u S := by
      intro z hz; unfold F; rw [(X_x_cards a A hA y₁ y₂ hy₁A hy₂A hy12 z hz).2.1]
    have hF_Y : F a A u Y = (2 : ℤ) ^ a + ∑ S ∈ Y.powersetCard a, u S := by
      unfold F; rw [hYA]
    rw [Finset.sum_congr rfl (fun z hz => by rw [hF_X z hz])]
    simp only [sub_add_cancel_left, Finset.sum_neg_distrib]
    rw [hdcF, hsu0]; linarith
  have hsum_G : ∑ z ∈ A, (G a A v (Xx z) - 4) = 2 * G a A v Y - 8 := by
    have hG_X : ∀ z ∈ A, G a A v (Xx z) = 4 + ∑ S ∈ (Xx z).powersetCard a, v S := by
      intro z hz; unfold G; rw [(X_x_cards a A hA y₁ y₂ hy₁A hy₂A hy12 z hz).2.2]; norm_num
    have hG_Y : G a A v Y = 4 + ∑ S ∈ Y.powersetCard a, v S := by
      unfold G; rw [hYAc]; norm_num
    rw [Finset.sum_congr rfl (fun z hz => by rw [hG_X z hz])]
    simp only [add_sub_cancel_left]
    rw [hdcG, hsv0]; linarith
  set E := A.filter (fun z => F a A u (Xx z) ≠ (2 : ℤ) ^ (a - 1))
  have hE_empty : E = ∅ := by
    by_contra hne
    have hE_pos : 1 ≤ E.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    have hE_le : ∀ z ∈ E, F a A u (Xx z) ≤ (2 : ℤ) ^ (a - 3) ∧ 16 ≤ G a A v (Xx z) := by
      intro z hz
      have hzA := (Finset.mem_filter.mp hz).1
      have hne' := (Finset.mem_filter.mp hz).2
      obtain ⟨D, _, hDle, hDne2, hFeq, hGeq⟩ := X_x_exponent_bounds a A u v ha3 hA hV y₁ y₂ hy₁A hy₂A hy12 z hzA
      have hDne1 : D ≠ a - 1 := fun h => hne' (h ▸ hFeq)
      have hD3 : D ≤ a - 3 := by omega
      rw [hFeq, hGeq]
      refine ⟨pow_le_pow_right₀ (by norm_num) hD3, ?_⟩
      calc (16 : ℤ) = (2 : ℤ) ^ 4 := by norm_num
        _ ≤ (2 : ℤ) ^ (a + 1 - D) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hsum_F_E : ∑ z ∈ E, ((2 : ℤ) ^ (a - 1) - F a A u (Xx z)) = 4 * (2 : ℤ) ^ (a - 1) - 2 * F a A u Y := by
      rw [← hsum_F]
      apply Finset.sum_subset (Finset.filter_subset _ A)
      intro z hzA hnot; simp only [Finset.mem_filter, hzA, true_and, not_not] at hnot; linarith
    have hG_not_E : ∀ z ∈ A, z ∉ E → G a A v (Xx z) = 4 := by
      intro z hzA hnot
      dsimp only [E] at hnot
      simp only [Finset.mem_filter, hzA, true_and, not_not] at hnot
      obtain ⟨_, _, hmul, _, _⟩ := hV (Xx z)
      rw [(X_x_cards a A hA y₁ y₂ hy₁A hy₂A hy12 z hzA).1, hnot] at hmul
      have h2a1' : (2 : ℤ) ^ (a + 1) = (2 : ℤ) ^ (a - 1) * 4 := by
        calc (2 : ℤ) ^ (a + 1) = (2 : ℤ) ^ ((a - 1) + 2) := by congr 1; omega
          _ = (2 : ℤ) ^ (a - 1) * 4 := by rw [pow_add]; norm_num
      have hpos : (0 : ℤ) < (2 : ℤ) ^ (a - 1) := by positivity
      nlinarith [hmul, h2a1', hpos]
    have hsum_G_E : ∑ z ∈ E, (G a A v (Xx z) - 4) = 2 * G a A v Y - 8 := by
      rw [← hsum_G]
      apply Finset.sum_subset (Finset.filter_subset _ A)
      intro z hzA hnot; rw [hG_not_E z hzA hnot]; norm_num
    have h2a1_3 : (2 : ℤ) ^ (a - 1) = 4 * (2 : ℤ) ^ (a - 3) := by
      calc (2 : ℤ) ^ (a - 1) = (2 : ℤ) ^ ((a - 3) + 2) := by congr 1; omega
        _ = 4 * (2 : ℤ) ^ (a - 3) := by rw [pow_add]; ring
    have hFYpos : 0 < F a A u Y := (hV Y).1
    have hEcard_le : E.card ≤ 5 := by
      have hterm : ∀ z ∈ E, 3 * (2 : ℤ) ^ (a - 3) ≤ (2 : ℤ) ^ (a - 1) - F a A u (Xx z) := by
        intro z hz; have := (hE_le z hz).1; linarith
      have hsum_ge : (E.card : ℤ) * (3 * (2 : ℤ) ^ (a - 3)) ≤ 4 * (2 : ℤ) ^ (a - 1) - 2 * F a A u Y := by
        calc (E.card : ℤ) * (3 * (2 : ℤ) ^ (a - 3))
            = ∑ _z ∈ E, (3 * (2 : ℤ) ^ (a - 3)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ z ∈ E, ((2 : ℤ) ^ (a - 1) - F a A u (Xx z)) := Finset.sum_le_sum hterm
          _ = 4 * (2 : ℤ) ^ (a - 1) - 2 * F a A u Y := hsum_F_E
      have hpos : (0 : ℤ) < (2 : ℤ) ^ (a - 3) := by positivity
      have hlt : (E.card : ℤ) * 3 < 16 := by nlinarith [hsum_ge, h2a1_3, hFYpos, hpos]
      exact_mod_cast (show (E.card : ℤ) ≤ 5 by omega)
    have hsumF_eq : ∑ z ∈ E, F a A u (Xx z) = ((E.card : ℤ) - 4) * (2 : ℤ) ^ (a - 1) + 2 * F a A u Y := by
      have hsub : ∑ z ∈ E, ((2 : ℤ) ^ (a - 1) - F a A u (Xx z)) =
          (E.card : ℤ) * (2 : ℤ) ^ (a - 1) - ∑ z ∈ E, F a A u (Xx z) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      linarith
    have hsumG_eq : ∑ z ∈ E, G a A v (Xx z) = 4 * (E.card : ℤ) + 2 * G a A v Y - 8 := by
      have hsub : ∑ z ∈ E, (G a A v (Xx z) - 4) =
          (∑ z ∈ E, G a A v (Xx z)) - 4 * (E.card : ℤ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
      linarith
    have hG_ge : 12 * (E.card : ℤ) ≤ 2 * G a A v Y - 8 := by
      have h1 : (E.card : ℤ) * 12 ≤ ∑ z ∈ E, (G a A v (Xx z) - 4) := by
        calc (E.card : ℤ) * 12 = ∑ _z ∈ E, (12 : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ z ∈ E, (G a A v (Xx z) - 4) := Finset.sum_le_sum fun z hz => by
              have := (hE_le z hz).2; linarith
      linarith
    obtain ⟨_, hGYpos, hmulY, _, _⟩ := hV Y
    rw [hYcard] at hmulY
    by_cases hle3 : E.card ≤ 3
    · have hsumF_pos : 0 < ∑ z ∈ E, F a A u (Xx z) :=
        Finset.sum_pos (fun z _ => (hV (Xx z)).1) (Finset.card_pos.mp hE_pos)
      have h2FY : (2 : ℤ) ^ (a - 1) < 2 * F a A u Y := by
        have h1 : (1 : ℤ) ≤ 4 - (E.card : ℤ) := by omega
        have hpos : (0 : ℤ) < (2 : ℤ) ^ (a - 1) := by positivity
        nlinarith [hsumF_pos, hsumF_eq, h1, hpos]
      have h2a2 : (2 : ℤ) ^ (a + 2) = 8 * (2 : ℤ) ^ (a - 1) := by
        calc (2 : ℤ) ^ (a + 2) = (2 : ℤ) ^ ((a - 1) + 3) := by congr 1; omega
          _ = 8 * (2 : ℤ) ^ (a - 1) := by rw [pow_add]; ring
      have hGY_lt : G a A v Y < 16 := by
        have hpos : (0 : ℤ) < (2 : ℤ) ^ (a - 1) := by positivity
        have h1 : (2 : ℤ) ^ (a - 1) * G a A v Y < (2 * F a A u Y) * G a A v Y := mul_lt_mul_of_pos_right h2FY hGYpos
        have h2 : (2 * F a A u Y) * G a A v Y = 16 * (2 : ℤ) ^ (a - 1) := by rw [mul_assoc, hmulY, h2a2]; ring
        rw [h2] at h1
        exact lt_of_mul_lt_mul_right (by linarith : G a A v Y * (2 : ℤ) ^ (a - 1) < 16 * (2 : ℤ) ^ (a - 1)) (le_of_lt hpos)
      obtain ⟨kY, _, _, hGYpow⟩ := F_G_eq_pow_two a A u v hV Y
      have hGY_le8 : G a A v Y ≤ 8 := by
        rw [hGYpow] at hGY_lt ⊢
        have hk3 : Y.card - kY ≤ 3 := by
          by_contra h4
          have : (16 : ℤ) ≤ (2 : ℤ) ^ (Y.card - kY) := by
            calc (16 : ℤ) = (2 : ℤ) ^ 4 := by norm_num
              _ ≤ (2 : ℤ) ^ (Y.card - kY) := pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
        calc (2 : ℤ) ^ (Y.card - kY) ≤ (2 : ℤ) ^ 3 := pow_le_pow_right₀ (by norm_num) hk3
          _ = 8 := by norm_num
      have : (1 : ℤ) ≤ (E.card : ℤ) := by exact_mod_cast hE_pos
      linarith
    · by_cases h4 : E.card = 4
      · have hcs := finset_cauchy_schwarz_const_prod E
          (fun z => F a A u (Xx z)) (fun z => G a A v (Xx z)) ((2 : ℤ) ^ (a + 1))
          (fun z _ => (hV (Xx z)).1) (fun z _ => (hV (Xx z)).2.1)
          (fun z hz => by
            have := (hV (Xx z)).2.2.1
            rw [(X_x_cards a A hA y₁ y₂ hy₁A hy₂A hy12 z (Finset.mem_filter.mp hz).1).1] at this
            exact this)
        rw [hsumF_eq, hsumG_eq, h4] at hcs
        have h2a2 : (2 : ℤ) ^ (a + 2) = 2 * (2 : ℤ) ^ (a + 1) := by rw [pow_succ]; ring
        have h2a1' : (2 : ℤ) ^ (a + 1) = 2 * (2 : ℤ) ^ a := by rw [pow_succ]; ring
        have hFY_ge : (2 : ℤ) ^ a ≤ F a A u Y := by
          have hexp : (2 * F a A u Y) * (16 + 2 * G a A v Y - 8) = 4 * (F a A u Y * G a A v Y) + 16 * F a A u Y := by ring
          norm_num at hcs
          rw [hexp, hmulY, h2a2] at hcs
          linarith
        have hGY_le4 : G a A v Y ≤ 4 := by
          have hpos : (0 : ℤ) < (2 : ℤ) ^ a := by positivity
          have h2a2' : (2 : ℤ) ^ (a + 2) = 4 * (2 : ℤ) ^ a := by
            calc (2 : ℤ) ^ (a + 2) = (2 : ℤ) ^ a * 4 := by rw [pow_add]; norm_num
              _ = 4 * (2 : ℤ) ^ a := by ring
          nlinarith [hmulY, hFY_ge, h2a2', hGYpos, hpos]
        rw [h4] at hG_ge; norm_num at hG_ge; linarith
      · have h5 : E.card = 5 := by omega
        rw [h5] at hsumF_eq hsumG_eq
        norm_num at hsumF_eq hsumG_eq
        set E3 := E.filter (fun z => F a A u (Xx z) = (2 : ℤ) ^ (a - 3))
        set E4 := E.filter (fun z => F a A u (Xx z) ≠ (2 : ℤ) ^ (a - 3))
        have hE4_le : ∀ z ∈ E4, F a A u (Xx z) ≤ (2 : ℤ) ^ (a - 4) := by
          intro z hz
          have hzE := (Finset.mem_filter.mp hz).1
          have hne3 := (Finset.mem_filter.mp hz).2
          have hzA := (Finset.mem_filter.mp hzE).1
          have hne1 := (Finset.mem_filter.mp hzE).2
          obtain ⟨D, _, hDle, hDne2, hFeq, _⟩ := X_x_exponent_bounds a A u v ha3 hA hV y₁ y₂ hy₁A hy₂A hy12 z hzA
          have hDne1 : D ≠ a - 1 := fun h => hne1 (h ▸ hFeq)
          have hDne3 : D ≠ a - 3 := fun h => hne3 (h ▸ hFeq)
          rw [hFeq]; exact pow_le_pow_right₀ (by norm_num) (by omega)
        have h2a3_4 : (2 : ℤ) ^ (a - 3) = 2 * (2 : ℤ) ^ (a - 4) := by
          calc (2 : ℤ) ^ (a - 3) = (2 : ℤ) ^ ((a - 4) + 1) := by congr 1; omega
            _ = 2 * (2 : ℤ) ^ (a - 4) := by rw [pow_succ]; ring
        have hcard34 : E3.card + E4.card = 5 := by
          rw [← h5]
          exact Finset.card_filter_add_card_filter_not (s := E) (p := fun z => F a A u (Xx z) = (2 : ℤ) ^ (a - 3))
        have hsum34 : ∑ z ∈ E, F a A u (Xx z) = (E3.card : ℤ) * (2 : ℤ) ^ (a - 3) + ∑ z ∈ E4, F a A u (Xx z) := by
          rw [← Finset.sum_filter_add_sum_filter_not E (fun z => F a A u (Xx z) = (2 : ℤ) ^ (a - 3))]
          congr 1
          rw [Finset.sum_congr rfl (fun z hz => (Finset.mem_filter.mp hz).2), Finset.sum_const, nsmul_eq_mul]
        have hE3_ge4 : 4 ≤ E3.card := by
          by_contra hlt
          have hle3' : E3.card ≤ 3 := by omega
          have hsum4_le : ∑ z ∈ E4, F a A u (Xx z) ≤ (E4.card : ℤ) * (2 : ℤ) ^ (a - 4) := by
            calc ∑ z ∈ E4, F a A u (Xx z) ≤ ∑ _z ∈ E4, (2 : ℤ) ^ (a - 4) := Finset.sum_le_sum hE4_le
              _ = (E4.card : ℤ) * (2 : ℤ) ^ (a - 4) := by rw [Finset.sum_const, nsmul_eq_mul]
          have hpos : (0 : ℤ) < (2 : ℤ) ^ (a - 4) := by positivity
          have : (E3.card : ℤ) ≤ 3 := by exact_mod_cast hle3'
          have h34z : (E3.card : ℤ) + (E4.card : ℤ) = 5 := by exact_mod_cast hcard34
          have h3z : (E3.card : ℤ) ≤ 3 := by exact_mod_cast hle3'
          nlinarith [hsumF_eq, hsum34, hsum4_le, h2a1_3, h2a3_4, hFYpos, hpos, h34z, h3z]
        obtain ⟨E3', hE3'sub, hE3'card⟩ := Finset.exists_subset_card_eq hE3_ge4
        have hE3'E : E3' ⊆ E := Finset.Subset.trans hE3'sub (Finset.filter_subset _ E)
        have hdiff_card : (E \ E3').card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hE3'E, h5, hE3'card]
        obtain ⟨x₅, hx₅_eq⟩ := Finset.card_eq_one.mp hdiff_card
        have hx₅E : x₅ ∈ E := (Finset.mem_sdiff.mp (hx₅_eq ▸ Finset.mem_singleton_self x₅)).1
        have hx₅A : x₅ ∈ A := (Finset.mem_filter.mp hx₅E).1
        have hE_split : E = insert x₅ E3' := by
          ext z
          simp only [Finset.mem_insert]
          constructor
          · intro hz
            by_cases hz' : z ∈ E3'
            · right; exact hz'
            · left
              have : z ∈ E \ E3' := Finset.mem_sdiff.mpr ⟨hz, hz'⟩
              rw [hx₅_eq, Finset.mem_singleton] at this; exact this
          · rintro (rfl | hz')
            · exact hx₅E
            · exact hE3'E hz'
        have hx₅_not : x₅ ∉ E3' := (Finset.mem_sdiff.mp (hx₅_eq ▸ Finset.mem_singleton_self x₅)).2
        have hF_E3' : ∀ z ∈ E3', F a A u (Xx z) = (2 : ℤ) ^ (a - 3) ∧ G a A v (Xx z) = 16 := by
          intro z hz
          have hFz : F a A u (Xx z) = (2 : ℤ) ^ (a - 3) := (Finset.mem_filter.mp (hE3'sub hz)).2
          refine ⟨hFz, ?_⟩
          have hzA := (Finset.mem_filter.mp (hE3'E hz)).1
          obtain ⟨_, _, hmulz, _, _⟩ := hV (Xx z)
          rw [(X_x_cards a A hA y₁ y₂ hy₁A hy₂A hy12 z hzA).1, hFz] at hmulz
          have h2a1_4 : (2 : ℤ) ^ (a + 1) = (2 : ℤ) ^ (a - 3) * 16 := by
            calc (2 : ℤ) ^ (a + 1) = (2 : ℤ) ^ ((a - 3) + 4) := by congr 1; omega
              _ = (2 : ℤ) ^ (a - 3) * 16 := by rw [pow_add]; norm_num
          have hpos : (0 : ℤ) < (2 : ℤ) ^ (a - 3) := by positivity
          nlinarith [hmulz, h2a1_4, hpos]
        rw [hE_split, Finset.sum_insert hx₅_not] at hsumF_eq hsumG_eq
        rw [Finset.sum_congr rfl (fun z hz => (hF_E3' z hz).1), Finset.sum_const, hE3'card, nsmul_eq_mul] at hsumF_eq
        rw [Finset.sum_congr rfl (fun z hz => (hF_E3' z hz).2), Finset.sum_const, hE3'card, nsmul_eq_mul] at hsumG_eq
        have h4z : ((4 : ℕ) : ℤ) = 4 := rfl
        rw [h4z] at hsumF_eq hsumG_eq
        have hFrel : F a A u (Xx x₅) = 2 * F a A u Y := by linarith only [hsumF_eq, h2a1_3]
        obtain ⟨_, _, hmul5, _, _⟩ := hV (Xx x₅)
        rw [(X_x_cards a A hA y₁ y₂ hy₁A hy₂A hy12 x₅ hx₅A).1, hFrel] at hmul5
        have h2a2 : (2 : ℤ) ^ (a + 2) = 2 * (2 : ℤ) ^ (a + 1) := by rw [pow_succ]; ring
        have hGrel : G a A v Y = 4 * G a A v (Xx x₅) := by
          have h1 : F a A u Y * G a A v Y = F a A u Y * (4 * G a A v (Xx x₅)) := by
            calc F a A u Y * G a A v Y = (2 : ℤ) ^ (a + 2) := hmulY
              _ = 2 * (2 : ℤ) ^ (a + 1) := h2a2
              _ = 2 * (2 * F a A u Y * G a A v (Xx x₅)) := by rw [← hmul5]
              _ = F a A u Y * (4 * G a A v (Xx x₅)) := by ring
          exact mul_left_cancel₀ (ne_of_gt hFYpos) h1
        have h7 : 7 * G a A v (Xx x₅) = 52 := by linarith only [hsumG_eq, hGrel]
        omega
  have hFx₁ : F a A u (Xx x₁) = (2 : ℤ) ^ (a - 1) := by
    by_contra hne
    have : x₁ ∈ E := Finset.mem_filter.mpr ⟨hx₁A, hne⟩
    rw [hE_empty] at this; exact Finset.notMem_empty x₁ this
  exact hFx₁

/-- Main k = 2 vanishing theorem (all a ≥ 4): every (a-2, 2)-set has u R = 0 ∧ v R = 0. -/
theorem u_v_eq_zero_of_inter_Ac_eq_two (a : ℕ) (A : Finset (Fin (2 * a)))
    (u v : Finset (Fin (2 * a)) → ℤ) (ha : 4 ≤ a) (hA : A.card = a) (hV : Valid a A u v)
    (R : Finset (Fin (2 * a))) (hR : R.card = a) (hRAc : (R ∩ Aᶜ).card = 2) :
    u R = 0 ∧ v R = 0 := by
  have ha3 : 3 ≤ a := by omega
  obtain ⟨y₁, y₂, hy12, hy12_eq⟩ := Finset.card_eq_two.mp hRAc
  have hy₁_in : y₁ ∈ R ∩ Aᶜ := hy12_eq ▸ (by simp : y₁ ∈ ({y₁, y₂} : Finset _))
  have hy₂_in : y₂ ∈ R ∩ Aᶜ := hy12_eq ▸ (by simp : y₂ ∈ ({y₁, y₂} : Finset _))
  have hy₁A : y₁ ∉ A := Finset.mem_compl.mp (Finset.mem_inter.mp hy₁_in).2
  have hy₂A : y₂ ∉ A := Finset.mem_compl.mp (Finset.mem_inter.mp hy₂_in).2
  have hdiff2 : (A \ R).card = 2 := by
    have h1 := Finset.card_sdiff_add_card_inter A R
    have h2 := card_inter_add_compl a A R
    rw [Finset.inter_comm, hA] at h1; omega
  obtain ⟨x₁, x₂, hx12, hx12_eq⟩ := Finset.card_eq_two.mp hdiff2
  have hx₁_in : x₁ ∈ A \ R := hx12_eq ▸ (by simp : x₁ ∈ ({x₁, x₂} : Finset _))
  have hx₂_in : x₂ ∈ A \ R := hx12_eq ▸ (by simp : x₂ ∈ ({x₁, x₂} : Finset _))
  have hx₁A : x₁ ∈ A := (Finset.mem_sdiff.mp hx₁_in).1
  have hx₂A : x₂ ∈ A := (Finset.mem_sdiff.mp hx₂_in).1
  have hx₁R : x₁ ∉ R := (Finset.mem_sdiff.mp hx₁_in).2
  have hx₂R : x₂ ∉ R := (Finset.mem_sdiff.mp hx₂_in).2
  have hx₂er : x₂ ∈ A.erase x₁ := Finset.mem_erase.mpr ⟨hx12.symm, hx₂A⟩
  have hReq : R = insert y₁ (insert y₂ ((A.erase x₁).erase x₂)) := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      by_cases hzA : z ∈ A
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨fun h => hx₂R (h ▸ hz),
            Finset.mem_erase.mpr ⟨fun h => hx₁R (h ▸ hz), hzA⟩⟩))
      · have : z ∈ R ∩ Aᶜ := Finset.mem_inter.mpr ⟨hz, Finset.mem_compl.mpr hzA⟩
        rw [hy12_eq] at this; simp at this
        rcases this with hz1 | hz2
        · rw [hz1]; exact Finset.mem_insert_self y₁ _
        · rw [hz2]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self y₂ _)
    · rw [(Q_cards a A hA y₁ y₂ hy₁A hy₂A hy12 x₁ x₂ hx₁A hx₂er).1, hR]
  set Xx := fun z => insert y₁ (insert y₂ (A.erase z))
  set R₁ := fun z => insert y₁ (A.erase z)
  set R₂ := fun z => insert y₂ (A.erase z)
  have hR1_zero : ∀ z ∈ A, u (R₁ z) = 0 ∧ v (R₁ z) = 0 := fun z hz =>
    u_v_eq_zero_of_inter_Ac_eq_one a A u v ha3 hA hV (R₁ z)
      (swap_card a A hA y₁ hy₁A z hz) (swap_inter_Ac_card a A y₁ hy₁A z)
  have hR2_zero : ∀ z ∈ A, u (R₂ z) = 0 ∧ v (R₂ z) = 0 := fun z hz =>
    u_v_eq_zero_of_inter_Ac_eq_one a A u v ha3 hA hV (R₂ z)
      (swap_card a A hA y₂ hy₂A z hz) (swap_inter_Ac_card a A y₂ hy₂A z)
  have hFx₁ : F a A u (Xx x₁) = (2 : ℤ) ^ (a - 1) :=
    F_Xx_eq_pow_of_inter_Ac_eq_two a A u v ha hA hV y₁ y₂ hy₁A hy₂A hy12 x₁ hx₁A
  have hGx₁ : G a A v (Xx x₁) = 4 := by
    obtain ⟨_, _, hmul, _, _⟩ := hV (Xx x₁)
    rw [(X_x_cards a A hA y₁ y₂ hy₁A hy₂A hy12 x₁ hx₁A).1, hFx₁] at hmul
    have h2a1' : (2 : ℤ) ^ (a + 1) = (2 : ℤ) ^ (a - 1) * 4 := by
      calc (2 : ℤ) ^ (a + 1) = (2 : ℤ) ^ ((a - 1) + 2) := by congr 1; omega
        _ = (2 : ℤ) ^ (a - 1) * 4 := by rw [pow_add]; norm_num
    have hpos : (0 : ℤ) < (2 : ℤ) ^ (a - 1) := by positivity
    exact mul_left_cancel₀ (ne_of_gt hpos) (hmul.trans h2a1')
  obtain ⟨hpow, h12, hR₁n, hR₂n, hinj⟩ := powersetCard_X_x a A hA y₁ y₂ hy₁A hy₂A hy12 x₁ hx₁A
  set Q₁ := fun x' => insert y₁ (insert y₂ ((A.erase x₁).erase x'))
  have hF_sum : ∑ x' ∈ A.erase x₁, u (Q₁ x') = 0 := by
    have : F a A u (Xx x₁) = (2 : ℤ) ^ (a - 1) + u (R₁ x₁) + u (R₂ x₁) + ∑ x' ∈ A.erase x₁, u (Q₁ x') := by
      unfold F; rw [(X_x_cards a A hA y₁ y₂ hy₁A hy₂A hy12 x₁ hx₁A).2.1,
                    hpow, Finset.sum_insert (by simp [h12, hR₁n]), Finset.sum_insert hR₂n,
                    Finset.sum_image hinj]; ring
    rw [(hR1_zero x₁ hx₁A).1, (hR2_zero x₁ hx₁A).1] at this; linarith only [this, hFx₁]
  have hG_sum : ∑ x' ∈ A.erase x₁, v (Q₁ x') = 0 := by
    have : G a A v (Xx x₁) = 4 + v (R₁ x₁) + v (R₂ x₁) + ∑ x' ∈ A.erase x₁, v (Q₁ x') := by
      unfold G; rw [(X_x_cards a A hA y₁ y₂ hy₁A hy₂A hy12 x₁ hx₁A).2.2,
                    hpow, Finset.sum_insert (by simp [h12, hR₁n]), Finset.sum_insert hR₂n,
                    Finset.sum_image hinj]; norm_num; ring
    rw [(hR1_zero x₁ hx₁A).2, (hR2_zero x₁ hx₁A).2] at this; linarith only [this, hGx₁]
  have hW_sum : ∑ x' ∈ A.erase x₁, (4 * u (Q₁ x') + (2 : ℤ) ^ (a - 1) * v (Q₁ x')) = 0 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hF_sum, hG_sum]; ring
  have hw_nn : ∀ x' ∈ A.erase x₁, 0 ≤ 4 * u (Q₁ x') + (2 : ℤ) ^ (a - 1) * v (Q₁ x') := by
    intro x' hx'
    obtain ⟨hQc, hQAc⟩ := Q_cards a A hA y₁ y₂ hy₁A hy₂A hy12 x₁ x' hx₁A hx'
    obtain ⟨d, hd1, hda, hu_eq, hv_eq⟩ := inter_Ac_eq_two_param a A u v ha3 hV (Q₁ x') hQc hQAc
    obtain ⟨h0, hge⟩ := weighted_two_dichotomy a d ha3 hd1 hda
    rw [hu_eq, hv_eq]
    by_cases h : d = a - 1 ∨ d = a - 2
    · rw [h0 h]
    · have h1 := hge (by omega)
      have h2 : (0 : ℤ) < (2 : ℤ) ^ (a - 1) := by positivity
      linarith
  have hv_nonpos : ∀ x' ∈ A.erase x₁, v (Q₁ x') ≤ 0 := by
    intro x' hx'
    have hw0 := (Finset.sum_eq_zero_iff_of_nonneg hw_nn).mp hW_sum x' hx'
    obtain ⟨hQc, hQAc⟩ := Q_cards a A hA y₁ y₂ hy₁A hy₂A hy12 x₁ x' hx₁A hx'
    obtain ⟨d, hd1, hda, hu_eq, hv_eq⟩ := inter_Ac_eq_two_param a A u v ha3 hV (Q₁ x') hQc hQAc
    obtain ⟨_, hge⟩ := weighted_two_dichotomy a d ha3 hd1 hda
    have hd_ge : a - 2 ≤ d := by
      by_contra hlt
      have := hge (by omega)
      rw [hu_eq, hv_eq] at hw0
      have : (0 : ℤ) < (2 : ℤ) ^ (a - 1) := by positivity
      linarith
    rw [hv_eq]
    have : (2 : ℤ) ^ (a - d) ≤ 4 := by
      calc (2 : ℤ) ^ (a - d) ≤ (2 : ℤ) ^ 2 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 4 := by norm_num
    linarith
  have hv_all_zero : ∀ x' ∈ A.erase x₁, v (Q₁ x') = 0 := by
    intro x' hx'
    have hneg_sum : ∑ z ∈ A.erase x₁, (-v (Q₁ z)) = 0 := by
      rw [Finset.sum_neg_distrib, hG_sum]; norm_num
    have hnn : ∀ z ∈ A.erase x₁, 0 ≤ -v (Q₁ z) := fun z hz => by linarith [hv_nonpos z hz]
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hneg_sum x' hx'
    linarith
  have hvR : v R = 0 := by rw [hReq]; exact hv_all_zero x₂ hx₂er
  have huR : u R = 0 := by
    have hw0 := (Finset.sum_eq_zero_iff_of_nonneg hw_nn).mp hW_sum x₂ hx₂er
    dsimp only [Q₁] at hw0; rw [← hReq, hvR, mul_zero, add_zero] at hw0; linarith
  exact ⟨huR, hvR⟩

/-- Symmetric k = 2 vanishing theorem (all a ≥ 4): every (2, a-2)-set has u R = 0 ∧ v R = 0. -/
theorem u_v_eq_zero_of_inter_A_eq_two (a : ℕ) (A : Finset (Fin (2 * a)))
    (u v : Finset (Fin (2 * a)) → ℤ) (ha : 4 ≤ a) (hA : A.card = a) (hV : Valid a A u v)
    (R : Finset (Fin (2 * a))) (hR : R.card = a) (hRA : (R ∩ A).card = 2) :
    u R = 0 ∧ v R = 0 := by
  have hV' := valid_symm a A u v hV
  have hAc := card_Ac a A hA
  have hRA' : (R ∩ Aᶜᶜ).card = 2 := by simpa [compl_compl] using hRA
  obtain ⟨hv, hu⟩ := u_v_eq_zero_of_inter_Ac_eq_two a Aᶜ v u ha hAc hV' R hR hRA'
  exact ⟨hu, hv⟩


end BalancedPolyZeroEdge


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


/-! ### Uniform 2-level S_neg exclusion and ALL-k, ALL-a rigidity (brick 2js) -/

lemma two_mul_pred_le_two_pow_sub_one {k : ℕ} (hk : 2 ≤ k) :
    2 * (k - 1) ≤ 2 ^ k - 1 := by
  induction k with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ (by omega : 1 < n + 1)) with rfl | hn
    · norm_num
    · have hih := ih (by omega)
      have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega

lemma mul_succ_le_two_pow {r : ℕ} (hr : 5 ≤ r) : r * (r + 1) ≤ 2 ^ r := by
  induction r with
  | zero => omega
  | succ n ih =>
    by_cases h5 : n = 4
    · subst h5; norm_num
    · have hn : 5 ≤ n := by omega
      have hih := ih hn
      have h2 : 2 * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right (n + 1) (by omega)
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; ring
      nlinarith

/-- Uniform ALL-k ≥ 3, ALL-r ∈ [(k + 1) / 2, k - 2] 2-level inequality:
    4 * r * (r + 1) * (2 ^ (k - 3) - 1) ≤ (2 ^ r + 1) * (2 ^ r - 1) * (2 ^ (r + 1) - 1). -/
lemma two_level_ineq {k r : ℕ} (hk : 3 ≤ k) (hr_lo : (k + 1) / 2 ≤ r) (hr_hi : r ≤ k - 2) :
    4 * r * (r + 1) * (2 ^ (k - 3) - 1) ≤ (2 ^ r + 1) * (2 ^ r - 1) * (2 ^ (r + 1) - 1) := by
  have hk_le : k ≤ 2 * r := by omega
  by_cases hr5 : r ≤ 4
  · have hr2 : 2 ≤ r := by omega
    have hk8 : k ≤ 8 := by omega
    interval_cases r <;> interval_cases k <;> norm_num
  · have hr_ge : 5 ≤ r := by omega
    have hmul : r * (r + 1) ≤ 2 ^ r := mul_succ_le_two_pow hr_ge
    have h1 : 2 ^ (k - 3) - 1 ≤ 2 ^ (k - 3) := Nat.sub_le _ _
    have h2 : 2 ^ (k - 3) ≤ 2 ^ (2 * r - 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hlhs : 4 * r * (r + 1) * (2 ^ (k - 3) - 1) ≤ 2 ^ (3 * r - 1) := by
      calc 4 * r * (r + 1) * (2 ^ (k - 3) - 1)
          ≤ 4 * r * (r + 1) * 2 ^ (2 * r - 3) :=
            Nat.mul_le_mul_left _ (le_trans h1 h2)
        _ = r * (r + 1) * (4 * 2 ^ (2 * r - 3)) := by ring
        _ = r * (r + 1) * 2 ^ (2 * r - 1) := by
            congr 1
            have : 2 * r - 1 = (2 * r - 3) + 2 := by omega
            rw [this, pow_add]; ring
        _ ≤ 2 ^ r * 2 ^ (2 * r - 1) := Nat.mul_le_mul_right _ hmul
        _ = 2 ^ (3 * r - 1) := by rw [← pow_add]; congr 1; omega
    have hsq : 2 ^ (2 * r - 1) ≤ (2 ^ r + 1) * (2 ^ r - 1) := by
      have hpow : (2 ^ r + 1) * (2 ^ r - 1) = 2 ^ (2 * r) - 1 := by
        zify [Nat.one_le_two_pow (n := r), Nat.one_le_two_pow (n := 2 * r)]
        have : ((2 : ℤ) ^ (2 * r)) = (2 : ℤ) ^ r * (2 : ℤ) ^ r := by rw [← pow_add]; congr 1; omega
        linarith
      rw [hpow]
      have h2r : 2 ^ (2 * r) = 2 * 2 ^ (2 * r - 1) := by
        conv_lhs => rw [show 2 * r = (2 * r - 1) + 1 by omega]
        rw [pow_succ]; ring
      have hpos : 1 ≤ 2 ^ (2 * r - 1) := Nat.one_le_two_pow
      omega
    have hr1 : 2 ^ r ≤ 2 ^ (r + 1) - 1 := by
      have : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ]; ring
      have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      omega
    have hrhs : 2 ^ (3 * r - 1) ≤ (2 ^ r + 1) * (2 ^ r - 1) * (2 ^ (r + 1) - 1) := by
      calc 2 ^ (3 * r - 1) = 2 ^ (2 * r - 1) * 2 ^ r := by
            rw [← pow_add]; congr 1; omega
        _ ≤ (2 ^ r + 1) * (2 ^ r - 1) * (2 ^ (r + 1) - 1) :=
            Nat.mul_le_mul hsq hr1
    exact le_trans hlhs hrhs

/-- Divisibility lower bound: if S_neg is nonempty in a positive r-step subcube, then 2 ^ r ≤ |S_neg|. -/
lemma S_neg_card_ge_two_pow {α : Type*} [DecidableEq α] {m k r : ℕ}
    (hm : 1 ≤ m) (hr : 2 ≤ r)
    (S : Finset α) (q : ℕ) (p : α → ℕ)
    (hp : ∀ x ∈ S, (1 ≤ p x ∧ p x ≤ m - 1) ∨ p x = m + r - 1 ∨
      (m + r ≤ p x ∧ p x ≤ m + k + r - 2))
    (hq_lo : m + r + 1 ≤ q)
    (hF : ∑ x ∈ S, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + r - 1)) =
      (r : ℤ) * ((2 : ℤ) ^ q - (2 : ℤ) ^ (m + r)))
    (hQ_ne : (S.filter (fun x => p x ≤ m - 1)).Nonempty) :
    2 ^ r ≤ (S.filter (fun x => p x ≤ m - 1)).card := by
  let S_neg := S.filter (fun x => p x ≤ m - 1)
  let S_pos := S.filter (fun x => m + r ≤ p x)
  have hdisj : Disjoint S_neg S_pos := Finset.disjoint_left.mpr fun x h1 h2 => by
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  have hsub : S_neg ∪ S_pos ⊆ S :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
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
  have hdvd_sum : (2 : ℤ) ^ (m + r - 1) ∣ ∑ x ∈ S_neg, (2 : ℤ) ^ (p x) := by
    have hdvd_pos : (2 : ℤ) ^ (m + r - 1) ∣
        ∑ x ∈ S_pos, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + r - 1)) := by
      apply Finset.dvd_sum
      intro x hx
      have hpx := (Finset.mem_filter.mp hx).2
      exact dvd_sub (pow_dvd_pow (2 : ℤ) (by omega)) (dvd_refl _)
    have hdvd_rhs : (2 : ℤ) ^ (m + r - 1) ∣ (r : ℤ) * ((2 : ℤ) ^ q - (2 : ℤ) ^ (m + r)) :=
      dvd_mul_of_dvd_right (dvd_sub (pow_dvd_pow (2 : ℤ) (by omega)) (pow_dvd_pow (2 : ℤ) (by omega))) _
    have hdvd_neg : (2 : ℤ) ^ (m + r - 1) ∣
        ∑ x ∈ S_neg, ((2 : ℤ) ^ (p x) - (2 : ℤ) ^ (m + r - 1)) := by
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
  have hgeK : (2 : ℤ) ^ r * K ≤ (S_neg.card : ℤ) := le_of_mul_le_mul_right hle h2m1
  have hge1 : (2 : ℤ) ^ r ≤ (S_neg.card : ℤ) := by
    have : (0 : ℤ) < (2 : ℤ) ^ r := pow_two_int_pos r
    nlinarith only [hgeK, hK_pos, this]
  exact_mod_cast hge1

/-- 2-level S_neg exclusion: if S_hi (size m + r + 1) is positive with S_neg(S_hi) = ∅,
    y ∈ S_hi gives a positive child S_lo = S_hi.erase y (size m + r), and
    4 * r * (r + 1) * (2 ^ (q_hi - (m + r + 1)) - 1) ≤ (2 ^ r + 1) * (2 ^ r - 1) * (2 ^ (r + 1) - 1),
    then S_neg(S_lo) = ∅ as well! -/
theorem two_level_no_Sneg {a m k r : ℕ} (hmk : m + k = a)
    (hm : 1 ≤ m) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ) (hV : Valid a A u v)
    (hprev : ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card < k → u R = 0 ∧ v R = 0)
    (B S_hi : Finset (Fin (2 * a))) (hBsub : B ⊆ Aᶜ) (hBcard : B.card = k)
    (hShi_sub : S_hi ⊆ A) (hShi_card : S_hi.card = m + (r + 1))
    (q_hi : ℕ) (hqhi_lo : m + (r + 1) + 1 ≤ q_hi)
    (hFq_hi : F a A u (S_hi ∪ B) = (2 : ℤ) ^ q_hi)
    (hShi_noneg : ∀ z ∈ S_hi, ∀ pz : ℕ, F a A u ((S_hi.erase z) ∪ B) = (2 : ℤ) ^ pz → m + r ≤ pz)
    (y : Fin (2 * a)) (hy : y ∈ S_hi)
    (q_lo : ℕ) (hqlo_lo : m + r + 1 ≤ q_lo)
    (hFq_lo : F a A u ((S_hi.erase y) ∪ B) = (2 : ℤ) ^ q_lo)
    (hbound2 : 4 * r * (r + 1) * (2 ^ (q_hi - (m + r + 1)) - 1) ≤
      (2 ^ r + 1) * (2 ^ r - 1) * (2 ^ (r + 1) - 1)) :
    ∀ x ∈ S_hi.erase y, ∀ px : ℕ, F a A u (((S_hi.erase y).erase x) ∪ B) = (2 : ℤ) ^ px →
      m + r - 1 ≤ px := by
  set S_lo := S_hi.erase y with hSlo_def
  have hSlo_sub : S_lo ⊆ A := (Finset.erase_subset y S_hi).trans hShi_sub
  have hSlo_card : S_lo.card = m + r := by rw [Finset.card_erase_of_mem hy, hShi_card]; omega
  obtain ⟨q_lo', p_lo, hqlo'_dich, hplo_dich, hFlo_eq, hGlo_eq, hFqlo', _, _, _⟩ :=
    r_step_setup hmk hm (by omega) hr A u v hV hprev B S_lo hBsub hBcard hSlo_sub hSlo_card
  have hqlo_eq : q_lo' = q_lo := by
    have h2 : (2 : ℤ) ^ q_lo' = (2 : ℤ) ^ q_lo := by linarith
    exact Nat.pow_right_injective (by norm_num : 1 < 2) (by exact_mod_cast h2)
  rw [hqlo_eq] at hqlo'_dich hFlo_eq hGlo_eq
  -- Setup for S_hi
  obtain ⟨q_hi', p_hi, hqhi'_dich, hphi_dich, hFhi_eq, _, hFqhi', _, _, _⟩ :=
    r_step_setup hmk hm (by omega) (by omega : 2 ≤ r + 1) A u v hV hprev B S_hi
      hBsub hBcard hShi_sub hShi_card
  have hqhi_eq : q_hi' = q_hi := by
    have h2 : (2 : ℤ) ^ q_hi' = (2 : ℤ) ^ q_hi := by linarith
    exact Nat.pow_right_injective (by norm_num : 1 < 2) (by exact_mod_cast h2)
  rw [hqhi_eq] at hqhi'_dich hFhi_eq
  -- Assume for contradiction some x0 ∈ S_lo has px0 < m + r - 1 (hence ≤ m - 1)
  intro x0 hx0 px0 hFpx0
  by_contra hlt
  have hpx0_eq : p_lo x0 = px0 := by
    have h2 : (2 : ℤ) ^ (p_lo x0) = (2 : ℤ) ^ px0 := by linarith [(hplo_dich x0 hx0).2]
    exact Nat.pow_right_injective (by norm_num : 1 < 2) (by exact_mod_cast h2)
  have hpx0_le : p_lo x0 ≤ m - 1 := by
    rcases (hplo_dich x0 hx0).1 with h | h | h <;> omega
  let N := S_lo.filter (fun x => p_lo x ≤ m - 1)
  have hN_ne : N.Nonempty := ⟨x0, Finset.mem_filter.mpr ⟨hx0, hpx0_le⟩⟩
  have hN_card : 2 ^ r ≤ N.card :=
    S_neg_card_ge_two_pow hm hr S_lo q_lo p_lo (fun x hx => (hplo_dich x hx).1) hqlo_lo hFlo_eq hN_ne
  -- Let W = insert y N ⊆ S_hi; since y ∉ S_lo, y ∉ N, so |W| = |N| + 1 ≥ 2^r + 1.
  let W := insert y N
  have hy_not_N : y ∉ N := fun hyN => (Finset.mem_erase.mp (Finset.mem_filter.mp hyN).1).1 rfl
  have hW_card : 2 ^ r + 1 ≤ W.card := by
    rw [Finset.card_insert_of_notMem hy_not_N]; omega
  have hW_sub : W ⊆ S_hi := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzN
    · exact hy
    · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp hzN).1
  -- Key claim: for EVERY z ∈ W, S_hi.erase z is positive AND has nonempty S_neg,
  -- hence (2^r - 1) * (2^(r + 1) - 1) < 2 * r * (2^(p_hi z - (m + r)) - 1).
  have hW_lb : ∀ z ∈ W,
      m + r + 1 ≤ p_hi z ∧
      (2 ^ r - 1) * (2 ^ (r + 1) - 1) < 2 * r * (2 ^ (p_hi z - (m + r)) - 1) := by
    intro z hz
    have hz_hi : z ∈ S_hi := hW_sub hz
    have hSz_sub : S_hi.erase z ⊆ A := (Finset.erase_subset z S_hi).trans hShi_sub
    have hSz_card : (S_hi.erase z).card = m + r := by
      rw [Finset.card_erase_of_mem hz_hi, hShi_card]; omega
    obtain ⟨qz, pz, hqz_dich, hpz_dich, hFz_eq, hGz_eq, hFqz, _, hqz_zero, _⟩ :=
      r_step_setup hmk hm (by omega) hr A u v hV hprev B (S_hi.erase z) hBsub hBcard hSz_sub hSz_card
    have hqz_eq : qz = p_hi z := by
      have h2 : (2 : ℤ) ^ qz = (2 : ℤ) ^ (p_hi z) := by linarith [(hphi_dich z hz_hi).2]
      exact Nat.pow_right_injective (by norm_num : 1 < 2) (by exact_mod_cast h2)
    rw [hqz_eq] at hqz_dich hFz_eq hGz_eq hqz_zero
    -- Show S_hi.erase z has a negative child AND p_hi z ≥ m + r + 1
    have hz_neg_child : ((S_hi.erase z).filter (fun w => pz w ≤ m - 1)).Nonempty := by
      rcases Finset.mem_insert.mp hz with rfl | hzN
      · -- z = y: x0 ∈ S_lo = S_hi.erase y has p_lo x0 ≤ m - 1
        refine ⟨x0, Finset.mem_filter.mpr ⟨hx0, ?_⟩⟩
        have h2 : (2 : ℤ) ^ (pz x0) = (2 : ℤ) ^ (p_lo x0) := by
          linarith [(hpz_dich x0 hx0).2, (hplo_dich x0 hx0).2]
        have : pz x0 = p_lo x0 := Nat.pow_right_injective (by norm_num : 1 < 2) (by exact_mod_cast h2)
        omega
      · -- z ∈ N: y ∈ S_hi.erase z and (S_hi.erase z).erase y = S_lo.erase z has neg exponent
        have hz_lo : z ∈ S_lo := (Finset.mem_filter.mp hzN).1
        have hz_ne_y : z ≠ y := (Finset.mem_erase.mp hz_lo).1
        have hy_in : y ∈ S_hi.erase z := Finset.mem_erase.mpr ⟨hz_ne_y.symm, hy⟩
        have herase_comm : (S_hi.erase z).erase y = S_lo.erase z := by
          rw [hSlo_def, Finset.erase_right_comm]
        have h2 : (2 : ℤ) ^ (pz y) = (2 : ℤ) ^ (p_lo z) := by
          have hA1 := (hpz_dich y hy_in).2
          rw [herase_comm] at hA1
          linarith [hA1, (hplo_dich z hz_lo).2]
        have heq : pz y = p_lo z := Nat.pow_right_injective (by norm_num : 1 < 2) (by exact_mod_cast h2)
        exact ⟨y, Finset.mem_filter.mpr ⟨hy_in, by rw [heq]; exact (Finset.mem_filter.mp hzN).2⟩⟩
    -- Now show p_hi z ≥ m + r + 1:
    -- It cannot be ≤ m - 1 by hShi_noneg; it cannot be m + r because hqz_zero would force all children zero!
    have hphi_ge : m + r ≤ p_hi z := hShi_noneg z hz_hi (p_hi z) (hphi_dich z hz_hi).2
    have hphi_ne : p_hi z ≠ m + r := by
      intro hzero
      obtain ⟨w, hw⟩ := hz_neg_child
      have hw_mem : w ∈ S_hi.erase z := (Finset.mem_filter.mp hw).1
      have hw_le : pz w ≤ m - 1 := (Finset.mem_filter.mp hw).2
      have h0all := hqz_zero hzero
      have hFsum := (sum_powerset_eq_sum_m hmk A u v hprev B ((S_hi.erase z).erase w) hBsub hBcard
        ((Finset.erase_subset w _).trans hSz_sub)).1
      have hsum0 : ∑ T ∈ ((S_hi.erase z).erase w).powersetCard m, u (T ∪ B) = 0 := by
        apply Finset.sum_eq_zero
        intro T hT
        have hT' : T ∈ (S_hi.erase z).powersetCard m := by
          rw [Finset.mem_powersetCard] at hT ⊢
          exact ⟨hT.1.trans (Finset.erase_subset w _), hT.2⟩
        exact (h0all T hT').1
      have hcard_w : ((S_hi.erase z).erase w).card = m + r - 1 := by
        rw [Finset.card_erase_of_mem hw_mem, hSz_card]
      have hinter : (((S_hi.erase z).erase w) ∪ B) ∩ A = (S_hi.erase z).erase w := by
        ext t; simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨ht | ht, htA⟩
          · exact ht
          · exact absurd htA (Finset.mem_compl.mp (hBsub ht))
        · intro ht; exact ⟨Or.inl ht, ((Finset.erase_subset w _).trans hSz_sub) ht⟩
      have hFw : F a A u (((S_hi.erase z).erase w) ∪ B) = (2 : ℤ) ^ (m + r - 1) := by
        unfold F; rw [hinter, hcard_w, hFsum, hsum0, add_zero]
      have h2 : (2 : ℤ) ^ (pz w) = (2 : ℤ) ^ (m + r - 1) := by linarith [(hpz_dich w hw_mem).2, hFw]
      have : pz w = m + r - 1 := Nat.pow_right_injective (by norm_num : 1 < 2) (by exact_mod_cast h2)
      omega
    have hphi_pos : m + r + 1 ≤ p_hi z := by omega
    have hphi_hi : p_hi z ≤ m + k + r - 1 := by rcases hqz_dich with h | h | h <;> omega
    refine ⟨hphi_pos, ?_⟩
    by_contra hle
    push Not at hle
    exact r_step_pos_Q_pos_uncond_contra hm (by omega) hr (S_hi.erase z) (p_hi z) pz
      (fun w hw => (hpz_dich w hw).1) hphi_pos hphi_hi hFz_eq hGz_eq hz_neg_child hle
  -- Now sum over W ⊆ S_hi inside hFhi_eq!
  -- Every z ∈ S_hi has p_hi z ≥ m + r (by hShi_noneg), so every term is ≥ 0.
  have hterm_nn : ∀ z ∈ S_hi, (0 : ℤ) ≤ (2 : ℤ) ^ (p_hi z) - (2 : ℤ) ^ (m + r) := by
    intro z hz
    have hge : m + r ≤ p_hi z := hShi_noneg z hz (p_hi z) (hphi_dich z hz).2
    have : (2 : ℤ) ^ (m + r) ≤ (2 : ℤ) ^ (p_hi z) := pow_le_pow_right₀ (by norm_num) hge
    linarith
  have hsum_le : ∑ z ∈ W, ((2 : ℤ) ^ (p_hi z) - (2 : ℤ) ^ (m + r)) ≤
      ((r + 1 : ℕ) : ℤ) * ((2 : ℤ) ^ q_hi - (2 : ℤ) ^ (m + (r + 1))) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hW_sub (fun z hz _ => hterm_nn z hz)
    have hFhi' : ∑ z ∈ S_hi, ((2 : ℤ) ^ (p_hi z) - (2 : ℤ) ^ (m + r)) =
        ((r + 1 : ℕ) : ℤ) * ((2 : ℤ) ^ q_hi - (2 : ℤ) ^ (m + (r + 1))) := by
      simpa [show m + (r + 1) - 1 = m + r by omega] using hFhi_eq
    linarith
  -- Factor out (2 : ℤ) ^ (m + r) from both sides!
  have hW_factor : ∑ z ∈ W, ((2 : ℤ) ^ (p_hi z) - (2 : ℤ) ^ (m + r)) =
      (2 : ℤ) ^ (m + r) * ∑ z ∈ W, ((2 : ℤ) ^ (p_hi z - (m + r)) - 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z hz
    have hge : m + r ≤ p_hi z := le_of_lt (hW_lb z hz).1
    have hp : (2 : ℤ) ^ (p_hi z) = (2 : ℤ) ^ (m + r) * (2 : ℤ) ^ (p_hi z - (m + r)) := by
      rw [← pow_add, Nat.add_sub_of_le hge]
    rw [hp]; ring
  set d_hi := q_hi - (m + r + 1)
  have hrhs_factor : ((r + 1 : ℕ) : ℤ) * ((2 : ℤ) ^ q_hi - (2 : ℤ) ^ (m + (r + 1))) =
      (2 : ℤ) ^ (m + r) * (2 * ((r + 1 : ℕ) : ℤ) * ((2 : ℤ) ^ d_hi - 1)) := by
    have hq1 : (2 : ℤ) ^ q_hi = (2 : ℤ) ^ (m + r) * (2 * (2 : ℤ) ^ d_hi) := by
      have : q_hi = (m + r) + (d_hi + 1) := by omega
      rw [this, pow_add, pow_succ]; ring
    have hq2 : (2 : ℤ) ^ (m + (r + 1)) = (2 : ℤ) ^ (m + r) * 2 := by
      have : m + (r + 1) = (m + r) + 1 := by omega
      rw [this, pow_succ]
    rw [hq1, hq2]; ring
  rw [hW_factor, hrhs_factor] at hsum_le
  have hsum_Z : ∑ z ∈ W, ((2 : ℤ) ^ (p_hi z - (m + r)) - 1) ≤
      2 * ((r + 1 : ℕ) : ℤ) * ((2 : ℤ) ^ d_hi - 1) :=
    le_of_mul_le_mul_left hsum_le (pow_two_int_pos (m + r))
  -- Convert to ℕ and multiply by 2 * r!
  have hsum_N : ∑ z ∈ W, (2 ^ (p_hi z - (m + r)) - 1) ≤ 2 * (r + 1) * (2 ^ d_hi - 1) := by
    have hZ1 : (∑ z ∈ W, (2 ^ (p_hi z - (m + r)) - 1) : ℕ) =
        ∑ z ∈ W, ((2 : ℤ) ^ (p_hi z - (m + r)) - 1) := by
      push_cast
      apply Finset.sum_congr rfl
      intro z _
      rw [Nat.cast_sub (Nat.one_le_two_pow)]; push_cast; rfl
    have hZ2 : ((2 * (r + 1) * (2 ^ d_hi - 1) : ℕ) : ℤ) =
        2 * ((r + 1 : ℕ) : ℤ) * ((2 : ℤ) ^ d_hi - 1) := by
      push_cast [Nat.cast_sub (Nat.one_le_two_pow (n := d_hi))]; ring
    have hleZ : ((∑ z ∈ W, (2 ^ (p_hi z - (m + r)) - 1) : ℕ) : ℤ) ≤ ((2 * (r + 1) * (2 ^ d_hi - 1) : ℕ) : ℤ) := by
      rw [hZ1, hZ2]; exact hsum_Z
    exact_mod_cast hleZ
  have hmul_ub : ∑ z ∈ W, (2 * r * (2 ^ (p_hi z - (m + r)) - 1)) ≤
      4 * r * (r + 1) * (2 ^ d_hi - 1) := by
    rw [← Finset.mul_sum]
    calc 2 * r * ∑ z ∈ W, (2 ^ (p_hi z - (m + r)) - 1)
        ≤ 2 * r * (2 * (r + 1) * (2 ^ d_hi - 1)) := Nat.mul_le_mul_left _ hsum_N
      _ = 4 * r * (r + 1) * (2 ^ d_hi - 1) := by ring
  have hW_ne : W.Nonempty := ⟨y, Finset.mem_insert_self y N⟩
  have hmul_lb : W.card * ((2 ^ r - 1) * (2 ^ (r + 1) - 1)) <
      ∑ z ∈ W, (2 * r * (2 ^ (p_hi z - (m + r)) - 1)) := by
    have hlt' : ∑ _z ∈ W, ((2 ^ r - 1) * (2 ^ (r + 1) - 1)) <
        ∑ z ∈ W, (2 * r * (2 ^ (p_hi z - (m + r)) - 1)) :=
      Finset.sum_lt_sum_of_nonempty hW_ne (fun z hz => (hW_lb z hz).2)
    simpa [Finset.sum_const, smul_eq_mul] using hlt'
  have hcard_lb : (2 ^ r + 1) * ((2 ^ r - 1) * (2 ^ (r + 1) - 1)) ≤
      W.card * ((2 ^ r - 1) * (2 ^ (r + 1) - 1)) :=
    Nat.mul_le_mul_right _ hW_card
  have hcomb : (2 ^ r + 1) * (2 ^ r - 1) * (2 ^ (r + 1) - 1) <
      4 * r * (r + 1) * (2 ^ d_hi - 1) := by
    calc (2 ^ r + 1) * (2 ^ r - 1) * (2 ^ (r + 1) - 1)
        = (2 ^ r + 1) * ((2 ^ r - 1) * (2 ^ (r + 1) - 1)) := by ring
      _ < 4 * r * (r + 1) * (2 ^ d_hi - 1) := lt_of_le_of_lt hcard_lb (lt_of_lt_of_le hmul_lb hmul_ub)
  omega

/-- Uniform ALL-k ≥ 3, ALL-m ≥ 1 descent: no (m + k - 1)-subset of A can be positive. -/
theorem no_pos_k_minus_one_all_k {a m k : ℕ} (hmk : m + k = a)
    (hm : 1 ≤ m) (hk : 3 ≤ k)
    (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ) (hV : Valid a A u v)
    (hprev : ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card < k → u R = 0 ∧ v R = 0)
    (B : Finset (Fin (2 * a))) (hBsub : B ⊆ Aᶜ) (hBcard : B.card = k) :
    ∀ S : Finset (Fin (2 * a)), S ⊆ A → S.card = m + (k - 1) →
      ∀ q : ℕ, m + (k - 1) + 1 ≤ q → F a A u (S ∪ B) = (2 : ℤ) ^ q → False := by
  -- Helper: from any positive S of size m + r with S_neg(S) = ∅, produce a positive child with q' ≥ q + 1.
  have hstep_jump : ∀ r : ℕ, 2 ≤ r →
      ∀ S : Finset (Fin (2 * a)), S ⊆ A → S.card = m + r →
        ∀ q : ℕ, m + r + 1 ≤ q → F a A u (S ∪ B) = (2 : ℤ) ^ q →
          (∀ z ∈ S, ∀ pz : ℕ, F a A u ((S.erase z) ∪ B) = (2 : ℤ) ^ pz → m + r - 1 ≤ pz) →
          ∃ y ∈ S, ∃ q' : ℕ, q + 1 ≤ q' ∧ q' ≤ m + k + r - 2 ∧
            F a A u ((S.erase y) ∪ B) = (2 : ℤ) ^ q' := by
    intro r hr S hSsub hScard q hq_lo hFq hS_noneg
    obtain ⟨q', p, hq'_dich, hp_dich, hF_eq, hG_eq, hFq', _, _, hcover⟩ :=
      r_step_setup hmk hm (by omega) hr A u v hV hprev B S hBsub hBcard hSsub hScard
    have hqq' : q' = q := by
      have h2 : (2 : ℤ) ^ q' = (2 : ℤ) ^ q := by linarith
      exact Nat.pow_right_injective (by norm_num : 1 < 2) (by exact_mod_cast h2)
    rw [hqq'] at hq'_dich hF_eq hG_eq hcover
    have hq_hi : q ≤ m + k + r - 1 := by rcases hq'_dich with h | h | h <;> omega
    have hp_noneg : ∀ x ∈ S, p x = m + r - 1 ∨ (m + r ≤ p x ∧ p x ≤ m + k + r - 2) := by
      intro x hx
      have hge := hS_noneg x hx (p x) (hp_dich x hx).2
      rcases (hp_dich x hx).1 with hneg | h0 | hpos
      · omega
      · exact Or.inl h0
      · exact Or.inr hpos
    have hcov : r ≤ (S.filter (fun x => p x ≠ m + r - 1)).card := by
      by_contra hlt
      have hqeq : q = m + r := hcover (by omega)
      omega
    obtain ⟨y, hyS, hpy_ge⟩ :=
      r_step_pos_Q_zero_forces_shift_jump hm (by omega) (by omega) S q p hp_noneg hq_lo hq_hi
        hF_eq hG_eq hcov
    have hpy_hi : p y ≤ m + k + r - 2 := by
      rcases hp_noneg y hyS with h | h <;> omega
    exact ⟨y, hyS, p y, hpy_ge, hpy_hi, (hp_dich y hyS).2⟩
  -- Start from S of size m + (k - 1)
  intro S0 hS0sub hS0card q0 hq0_lo hFq0
  -- First establish S_neg(S0) = ∅ via single-level bound at r = k - 1!
  have hS0_noneg : ∀ z ∈ S0, ∀ pz : ℕ, F a A u ((S0.erase z) ∪ B) = (2 : ℤ) ^ pz →
      m + (k - 1) - 1 ≤ pz := by
    obtain ⟨q0', p0, hq0'_dich, hp0_dich, hF0_eq, hG0_eq, hFq0', _, _, _⟩ :=
      r_step_setup hmk hm (by omega) (by omega : 2 ≤ k - 1) A u v hV hprev B S0
        hBsub hBcard hS0sub hS0card
    have hqq' : q0' = q0 := by
      have h2 : (2 : ℤ) ^ q0' = (2 : ℤ) ^ q0 := by linarith
      exact Nat.pow_right_injective (by norm_num : 1 < 2) (by exact_mod_cast h2)
    rw [hqq'] at hq0'_dich hF0_eq hG0_eq
    have hq0_hi : q0 ≤ m + k + (k - 1) - 1 := by rcases hq0'_dich with h | h | h <;> omega
    intro z hz pz hFpz
    by_contra hlt
    have hpz_eq : p0 z = pz := by
      have h2 : (2 : ℤ) ^ (p0 z) = (2 : ℤ) ^ pz := by linarith [(hp0_dich z hz).2]
      exact Nat.pow_right_injective (by norm_num : 1 < 2) (by exact_mod_cast h2)
    have hpz_le : p0 z ≤ m - 1 := by rcases (hp0_dich z hz).1 with h | h | h <;> omega
    have hQne : (S0.filter (fun w => p0 w ≤ m - 1)).Nonempty :=
      ⟨z, Finset.mem_filter.mpr ⟨hz, hpz_le⟩⟩
    have hd_le : q0 - (m + (k - 1)) ≤ k - 1 := by omega
    have hbd : 2 * (k - 1) * (2 ^ (q0 - (m + (k - 1))) - 1) ≤
        (2 ^ (k - 1) - 1) * (2 ^ ((k - 1) + 1) - 1) := by
      have h1 : 2 ^ (q0 - (m + (k - 1))) - 1 ≤ 2 ^ (k - 1) - 1 :=
        Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) hd_le) 1
      have h2 : 2 * (k - 1) ≤ 2 ^ k - 1 := two_mul_pred_le_two_pow_sub_one (by omega)
      have hk1 : (k - 1) + 1 = k := by omega
      rw [hk1]
      calc 2 * (k - 1) * (2 ^ (q0 - (m + (k - 1))) - 1)
          ≤ 2 * (k - 1) * (2 ^ (k - 1) - 1) := Nat.mul_le_mul_left _ h1
        _ = (2 ^ (k - 1) - 1) * (2 * (k - 1)) := by ring
        _ ≤ (2 ^ (k - 1) - 1) * (2 ^ k - 1) := Nat.mul_le_mul_left _ h2
    exact r_step_pos_Q_pos_uncond_contra hm (by omega) (by omega : 2 ≤ k - 1) S0 q0 p0
      (fun w hw => (hp0_dich w hw).1) hq0_lo hq0_hi hF0_eq hG0_eq hQne hbd
  -- Now descend t steps from r = k - 1 down to r0 = (k + 1) / 2!
  set r0 := (k + 1) / 2
  have hr0_ge : 2 ≤ r0 := by omega
  have hr0_le : r0 ≤ k - 1 := by omega
  have hdesc : ∀ t : ℕ, t ≤ (k - 1) - r0 →
      ∃ S : Finset (Fin (2 * a)), S ⊆ A ∧ S.card = m + ((k - 1) - t) ∧
        ∃ q : ℕ, m + k + t ≤ q ∧ F a A u (S ∪ B) = (2 : ℤ) ^ q ∧
          (∀ z ∈ S, ∀ pz : ℕ, F a A u ((S.erase z) ∪ B) = (2 : ℤ) ^ pz →
            m + ((k - 1) - t) - 1 ≤ pz) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨S0, hS0sub, by simpa using hS0card, q0, by omega, hFq0, by simpa using hS0_noneg⟩
    | succ t ih =>
      intro ht
      obtain ⟨S_hi, hShi_sub, hShi_card, q_hi, hqhi_ge, hFq_hi, hShi_noneg⟩ := ih (by omega)
      set r := (k - 1) - (t + 1) with hr_def
      have hr_lo : r0 ≤ r := by omega
      have hr_hi : r ≤ k - 2 := by omega
      have hr_ge2 : 2 ≤ r := by omega
      have hr_succ : (k - 1) - t = r + 1 := by omega
      rw [hr_succ] at hShi_card hShi_noneg
      obtain ⟨y, hy, q_lo, hqlo_ge, hqlo_hi, hFq_lo⟩ :=
        hstep_jump (r + 1) (by omega) S_hi hShi_sub hShi_card q_hi (by omega) hFq_hi
          (by simpa [show m + (r + 1) - 1 = m + r by omega] using hShi_noneg)
      have hd_hi_le : q_hi - (m + r + 1) ≤ k - 3 := by omega
      have hbd2 : 4 * r * (r + 1) * (2 ^ (q_hi - (m + r + 1)) - 1) ≤
          (2 ^ r + 1) * (2 ^ r - 1) * (2 ^ (r + 1) - 1) :=
        le_trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) hd_hi_le) 1))
          (two_level_ineq hk hr_lo hr_hi)
      have hSlo_noneg := two_level_no_Sneg hmk hm (by omega) hr_ge2 A u v hV hprev B S_hi
        hBsub hBcard hShi_sub hShi_card q_hi (by omega) hFq_hi
        (by simpa [show m + (r + 1) - 1 = m + r by omega] using hShi_noneg)
        y hy q_lo (by omega) hFq_lo hbd2
      exact ⟨S_hi.erase y, (Finset.erase_subset y S_hi).trans hShi_sub,
        by rw [Finset.card_erase_of_mem hy, hShi_card]; omega,
        q_lo, by omega, hFq_lo, hSlo_noneg⟩
  -- Apply hdesc at t = (k - 1) - r0, reaching r = r0 with q ≥ m + k + (k - 1 - r0)!
  obtain ⟨Sr, hSr_sub, hSr_card, qr, hqr_ge, hFqr, hSr_noneg⟩ := hdesc ((k - 1) - r0) (le_refl _)
  have hr_eq : (k - 1) - ((k - 1) - r0) = r0 := by omega
  rw [hr_eq] at hSr_card hSr_noneg
  -- One final jump from r0 to r0 - 1 gives q' ≥ qr + 1 ≥ m + k + (k - r0) > m + k + r0 - 2!
  obtain ⟨_, _, q', hq'_ge, hq'_hi, _⟩ :=
    hstep_jump r0 hr0_ge Sr hSr_sub hSr_card qr (by omega) hFqr hSr_noneg
  omega

/-- Uniform ALL-k ≥ 3, ALL-a > k layer vanishing (ZERO upper bound on a!). -/
theorem uv_eq_zero_of_k_ge_three {a k : ℕ} (hk : 3 ≤ k) (hka : k < a)
    (A : Finset (Fin (2 * a))) (hA : A.card = a)
    (u v : Finset (Fin (2 * a)) → ℤ) (hV : Valid a A u v)
    (hprev : ∀ R : Finset (Fin (2 * a)), R.card = a → (R ∩ Aᶜ).card < k → u R = 0 ∧ v R = 0)
    (T : Finset (Fin (2 * a))) (hT : T.card = a) (hTk : (T ∩ Aᶜ).card = k) :
    u T = 0 ∧ v T = 0 :=
  uv_eq_zero_of_no_pos_k_minus_one (m := a - k) (k := k) (by omega) (by omega) hk A hA u v hV
    hprev (T ∩ Aᶜ) Finset.inter_subset_right hTk
    (no_pos_k_minus_one_all_k (m := a - k) (k := k) (by omega) (by omega) hk A u v hV hprev
      (T ∩ Aᶜ) Finset.inter_subset_right hTk)
    T hT rfl

/-- Complete rigidity for ALL a ≥ 3: EVERY a-subset R satisfies u R = 0 ∧ v R = 0! -/
theorem all_zero_all_a {a : ℕ} (ha : 3 ≤ a)
    (A : Finset (Fin (2 * a))) (hA : A.card = a)
    (u v : Finset (Fin (2 * a)) → ℤ) (hV : Valid a A u v) :
    ∀ R : Finset (Fin (2 * a)), R.card = a → u R = 0 ∧ v R = 0 := by
  have hV_ze : BalancedPolyZeroEdge.Valid a A u v := hV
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
    by_cases hk0 : k = 0
    · have hsub : R ⊆ A := by
        have hRA : (R ∩ A).card = a := by
          have := card_inter_add_compl a A R; omega
        have : R ∩ A = R := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        rw [← this]; exact Finset.inter_subset_right
      have hRA : R = A := Finset.eq_of_subset_of_card_le hsub (by omega)
      rw [hRA]
      exact ⟨BalancedPolyZeroEdge.u_A_eq_zero a A u v hA hV_ze,
             BalancedPolyZeroEdge.v_A_eq_zero a A u v hA hV_ze⟩
    · by_cases hk1 : k = 1
      · exact BalancedPolyZeroEdge.u_v_eq_zero_of_inter_Ac_eq_one a A u v ha hA hV_ze R hR (by omega)
      · by_cases hk2 : k = 2
        · by_cases ha3 : a = 3
          · have hRA1 : (R ∩ A).card = 1 := by
              have := card_inter_add_compl a A R; omega
            exact BalancedPolyZeroEdge.u_v_eq_zero_of_inter_A_eq_one a A u v ha hA hV_ze R hR hRA1
          · exact BalancedPolyZeroEdge.u_v_eq_zero_of_inter_Ac_eq_two a A u v (by omega) hA hV_ze R hR (by omega)
        · by_cases htop : k = a
          · exact uv_Ac_eq_zero A hA u v hV R hR (by omega)
          · have hprev : ∀ R' : Finset (Fin (2 * a)), R'.card = a → (R' ∩ Aᶜ).card < k →
                u R' = 0 ∧ v R' = 0 := fun R' hR' hlt' =>
              ih (R' ∩ Aᶜ).card hlt' (by omega) R' hR' rfl
            exact uv_eq_zero_of_k_ge_three (by omega) (by omega) A hA u v hV hprev R hR hRk

end BalancedPolyLowStrip

/-- Complete unconditional proof of OpenGoat pnp row d3cc2a9dd8f7 for ALL a ≥ 3. -/
theorem balanced_exception_d3cc2a9dd8f7 :
    ∀ (a : ℕ) (A : Finset (Fin (2 * a))) (u v : Finset (Fin (2 * a)) → ℤ),
    let B := Finset (Fin (2 * a))
    let F := fun X : B => (2 : ℤ) ^ (X ∩ A).card + ∑ R ∈ X.powersetCard a, u R
    let G := fun X : B => (2 : ℤ) ^ (X ∩ Aᶜ).card + ∑ R ∈ X.powersetCard a, v R
    3 ≤ a → A.card = a →
    (∀ X : B, 0 < F X ∧ 0 < G X ∧ F X * G X = 2 ^ X.card ∧
      (F X = 1 ↔ X ⊆ Aᶜ) ∧ (G X = 1 ↔ X ⊆ A)) →
    ∀ T : B, T.card = a → ¬ T ⊆ A → u T < 0 → False := by
  intro a A u v _ _ _ ha hA hV T hT _ hu
  have h0 := (BalancedPolyLowStrip.all_zero_all_a ha A hA u v hV T hT).1
  omega
