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

/-- Complete proof of row d3cc2a9dd8f7 for all 3 ≤ a ≤ 5: every a-set T has u T = 0,
hence no T ⊈ A can have u T < 0. -/
theorem no_neg_u_of_a_le_five (a : ℕ) (A : Finset (Fin (2 * a)))
    (u v : Finset (Fin (2 * a)) → ℤ) (ha3 : 3 ≤ a) (ha5 : a ≤ 5) (hA : A.card = a)
    (hV : Valid a A u v) (T : Finset (Fin (2 * a))) (hT : T.card = a) (hTnA : ¬ T ⊆ A)
    (hu : u T < 0) : False := by
  have hsum := card_inter_add_compl a A T
  rw [hT] at hsum
  have hTAc_pos : 1 ≤ (T ∩ Aᶜ).card := by
    by_contra h0
    have hzero : (T ∩ Aᶜ).card = 0 := by omega
    apply hTnA; intro z hz; by_contra hzA
    have : z ∈ T ∩ Aᶜ := Finset.mem_inter.mpr ⟨hz, Finset.mem_compl.mpr hzA⟩
    have := Finset.card_pos.mpr ⟨z, this⟩; omega
  have hTA_pos : 1 ≤ (T ∩ A).card := by
    by_contra h0
    have hzero : (T ∩ A).card = 0 := by omega
    have hsubAc : T ⊆ Aᶜ := by
      intro z hz; rw [Finset.mem_compl]; intro hzA
      have : z ∈ T ∩ A := Finset.mem_inter.mpr ⟨hz, hzA⟩
      have := Finset.card_pos.mpr ⟨z, this⟩; omega
    have hTeq : T = Aᶜ := Finset.eq_of_subset_of_card_le hsubAc (by rw [card_Ac a A hA, hT])
    have hu0 : u T = 0 := by
      rw [hTeq]
      exact (v_A_eq_zero a Aᶜ v u (card_Ac a A hA) (valid_symm a A u v hV))
    linarith
  by_cases h1 : (T ∩ Aᶜ).card = 1
  · linarith [(u_v_eq_zero_of_inter_Ac_eq_one a A u v ha3 hA hV T hT h1).1]
  · by_cases h2 : (T ∩ A).card = 1
    · linarith [(u_v_eq_zero_of_inter_A_eq_one a A u v ha3 hA hV T hT h2).1]
    · have ha4 : 4 ≤ a := by omega
      by_cases h3 : (T ∩ Aᶜ).card = 2
      · linarith [(u_v_eq_zero_of_inter_Ac_eq_two a A u v ha4 hA hV T hT h3).1]
      · have h4 : (T ∩ A).card = 2 := by omega
        linarith [(u_v_eq_zero_of_inter_A_eq_two a A u v ha4 hA hV T hT h4).1]

end BalancedPolyZeroEdge
