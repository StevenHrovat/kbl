import Mathlib

/-!
# Standalone Punctured MRRW1 (Hamming Scheme Spectral Gap Bound)

Proves the punctured MRRW1 / Delsarte-style spectral gap inequality (statement of pnp
957e506b4b9d) completely standalone over Q using only the orthogonal projections E_S / B_k
of the Hamming scheme H(W, Q) and elementary Cauchy-Schwarz.

Created with AI assistance.
-/

namespace PuncturedMRRW1

section HammingScheme

variable {F : Type} [Fintype F] [DecidableEq F]

/-- 1D centered Hamming kernel on F: (Q - 1) on the diagonal, -1 off-diagonal. -/
noncomputable def h1 (a b : F) : ℚ :=
  if a = b then (Fintype.card F : ℚ) - 1 else -1

lemma h1_symm (a b : F) : h1 a b = h1 b a := by
  unfold h1
  by_cases h : a = b
  · subst h; simp
  · have h' : b ≠ a := Ne.symm h
    simp [h, h']

lemma h1_self (a : F) : h1 a a = (Fintype.card F : ℚ) - 1 := by
  simp [h1]

lemma sum_h1 (a : F) : ∑ c : F, h1 a c = 0 := by
  have hmem : a ∈ (Finset.univ : Finset F) := Finset.mem_univ a
  rw [← Finset.add_sum_erase _ _ hmem]
  have hrest : ∑ c ∈ Finset.univ.erase a, h1 a c = ∑ _c ∈ Finset.univ.erase a, (-1 : ℚ) := by
    apply Finset.sum_congr rfl
    intro c hc
    have hne : a ≠ c := (Finset.mem_erase.mp hc).1.symm
    simp [h1, hne]
  rw [hrest, Finset.sum_const, Finset.card_erase_of_mem hmem, Finset.card_univ]
  have hpos : 1 ≤ Fintype.card F := Fintype.card_pos_iff.mpr ⟨a⟩
  rw [h1_self, nsmul_eq_mul, Nat.cast_sub hpos]
  push_cast
  ring

lemma sum_h1_mul_h1 (a b : F) : ∑ c : F, h1 a c * h1 c b = (Fintype.card F : ℚ) * h1 a b := by
  by_cases hab : a = b
  · subst hab
    have hmem : a ∈ (Finset.univ : Finset F) := Finset.mem_univ a
    rw [← Finset.add_sum_erase _ _ hmem]
    have hrest : ∑ c ∈ Finset.univ.erase a, h1 a c * h1 c a =
        ∑ _c ∈ Finset.univ.erase a, (1 : ℚ) := by
      apply Finset.sum_congr rfl
      intro c hc
      have hne : a ≠ c := (Finset.mem_erase.mp hc).1.symm
      have hne' : c ≠ a := hne.symm
      simp [h1, hne, hne']
    rw [hrest, Finset.sum_const, Finset.card_erase_of_mem hmem, Finset.card_univ]
    have hpos : 1 ≤ Fintype.card F := Fintype.card_pos_iff.mpr ⟨a⟩
    rw [h1_self, nsmul_eq_mul, Nat.cast_sub hpos]
    push_cast
    ring
  · have hmemA : a ∈ (Finset.univ : Finset F) := Finset.mem_univ a
    have hmemB : b ∈ (Finset.univ.erase a : Finset F) :=
      Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩
    rw [← Finset.add_sum_erase _ _ hmemA, ← Finset.add_sum_erase _ _ hmemB]
    have hrest : ∑ c ∈ (Finset.univ.erase a).erase b, h1 a c * h1 c b =
        ∑ _c ∈ (Finset.univ.erase a).erase b, (1 : ℚ) := by
      apply Finset.sum_congr rfl
      intro c hc
      have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
      have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      simp [h1, hca.symm, hcb]
    rw [hrest, Finset.sum_const, Finset.card_erase_of_mem hmemB, Finset.card_erase_of_mem hmemA,
      Finset.card_univ]
    have h2 : 2 ≤ Fintype.card F := by
      have : ({a, b} : Finset F).card ≤ Fintype.card F := Finset.card_le_univ _
      rw [Finset.card_pair hab] at this
      exact this
    have h1le : 1 ≤ Fintype.card F := by omega
    have h1sub : 1 ≤ Fintype.card F - 1 := by omega
    rw [h1_self, h1_self, nsmul_eq_mul, Nat.cast_sub h1sub, Nat.cast_sub h1le]
    simp only [h1, hab, ite_false, Nat.cast_one]
    ring

lemma h1_sq (a b : F) :
    h1 a b * h1 a b = ((Fintype.card F : ℚ) - 2) * h1 a b + ((Fintype.card F : ℚ) - 1) := by
  unfold h1
  by_cases h : a = b <;> simp [h] <;> ring

lemma q_ne_ind (a b : F) :
    (if a ≠ b then (Fintype.card F : ℚ) else 0) = ((Fintype.card F : ℚ) - 1) - h1 a b := by
  unfold h1
  by_cases h : a = b <;> simp [h]

/-- Subset projection kernel E_S on F^W. -/
noncomputable def E {W : ℕ} (S : Finset (Fin W)) (x y : Fin W → F) : ℚ :=
  ((Fintype.card F : ℚ) ^ W)⁻¹ * ∏ i ∈ S, h1 (x i) (y i)

lemma E_symm {W : ℕ} (S : Finset (Fin W)) (x y : Fin W → F) : E S x y = E S y x := by
  unfold E
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact h1_symm (x i) (y i)

lemma E_self {W : ℕ} (S : Finset (Fin W)) (x : Fin W → F) :
    E S x x = ((Fintype.card F : ℚ) ^ W)⁻¹ * ((Fintype.card F : ℚ) - 1) ^ S.card := by
  unfold E
  congr 1
  rw [Finset.prod_congr rfl (fun i _ => h1_self (x i)), Finset.prod_const]

lemma sum_E_mul_E {W : ℕ} (hQ : 2 ≤ Fintype.card F) (S T : Finset (Fin W)) (x y : Fin W → F) :
    ∑ z : Fin W → F, E S x z * E T z y = if S = T then E S x y else 0 := by
  set q : ℚ := (Fintype.card F : ℚ)
  have hq0 : q ≠ 0 := by
    have : (0 : ℚ) < q := by dsimp [q]; exact_mod_cast (show 0 < Fintype.card F by omega)
    exact ne_of_gt this
  have hqW0 : q ^ W ≠ 0 := pow_ne_zero W hq0
  have hrewrite : ∀ z : Fin W → F,
      E S x z * E T z y =
        (q ^ W)⁻¹ * (q ^ W)⁻¹ *
          ∏ i : Fin W, ((if i ∈ S then h1 (x i) (z i) else 1) *
            (if i ∈ T then h1 (z i) (y i) else 1)) := by
    intro z
    unfold E
    rw [Finset.prod_mul_distrib]
    have h1S : ∏ i : Fin W, (if i ∈ S then h1 (x i) (z i) else 1) = ∏ i ∈ S, h1 (x i) (z i) := by
      rw [← Finset.prod_filter]
      congr 1
      ext i; simp
    have h1T : ∏ i : Fin W, (if i ∈ T then h1 (z i) (y i) else 1) = ∏ i ∈ T, h1 (z i) (y i) := by
      rw [← Finset.prod_filter]
      congr 1
      ext i; simp
    rw [h1S, h1T]
    ring
  simp_rw [hrewrite, ← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun (i : Fin W) (a : F) => (if i ∈ S then h1 (x i) a else 1) * (if i ∈ T then h1 a (y i) else 1))]
  by_cases hST : S = T
  · subst hST
    simp only [ite_true]
    have hfac : ∀ i : Fin W,
        ∑ a : F, (if i ∈ S then h1 (x i) a else 1) * (if i ∈ S then h1 a (y i) else 1) =
          q * (if i ∈ S then h1 (x i) (y i) else 1) := by
      intro i
      by_cases hi : i ∈ S
      · simp only [hi, ite_true]
        exact sum_h1_mul_h1 (x i) (y i)
      · simp only [hi, ite_false, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hprodS : ∏ i : Fin W, (if i ∈ S then h1 (x i) (y i) else 1) = ∏ i ∈ S, h1 (x i) (y i) := by
      rw [← Finset.prod_filter]
      congr 1
      ext i; simp
    rw [hprodS]
    unfold E
    dsimp [q] at hqW0 ⊢
    field_simp [hqW0]
  · simp only [hST, ite_false]
    have hex : ∃ i : Fin W, (i ∈ S ∧ i ∉ T) ∨ (i ∉ S ∧ i ∈ T) := by
      by_contra hall
      push Not at hall
      apply hST
      ext i
      have hi := hall i
      tauto
    rcases hex with ⟨i0, ⟨hS, hT⟩ | ⟨hS, hT⟩⟩
    · have hzero : ∑ a : F, (if i0 ∈ S then h1 (x i0) a else 1) *
          (if i0 ∈ T then h1 a (y i0) else 1) = 0 := by
        simp only [hS, hT, ite_true, ite_false, mul_one]
        exact sum_h1 (x i0)
      rw [Finset.prod_eq_zero (Finset.mem_univ i0) hzero, mul_zero]
    · have hzero : ∑ a : F, (if i0 ∈ S then h1 (x i0) a else 1) *
          (if i0 ∈ T then h1 a (y i0) else 1) = 0 := by
        simp only [hS, hT, ite_true, ite_false, one_mul]
        have : ∑ a : F, h1 a (y i0) = ∑ a : F, h1 (y i0) a :=
          Finset.sum_congr rfl (fun a _ => h1_symm a (y i0))
        rw [this]
        exact sum_h1 (y i0)
      rw [Finset.prod_eq_zero (Finset.mem_univ i0) hzero, mul_zero]

/-- Degree-k Hamming scheme projection B_k on F^W. -/
noncomputable def B {W : ℕ} (k : ℕ) (x y : Fin W → F) : ℚ :=
  ∑ S ∈ (Finset.univ : Finset (Fin W)).powersetCard k, E S x y

lemma B_symm {W : ℕ} (k : ℕ) (x y : Fin W → F) : B k x y = B k y x := by
  unfold B
  apply Finset.sum_congr rfl
  intro S _
  exact E_symm S x y

lemma B_self {W : ℕ} (k : ℕ) (x : Fin W → F) :
    B k x x = ((Fintype.card F : ℚ) ^ W)⁻¹ * (Nat.choose W k : ℚ) *
      ((Fintype.card F : ℚ) - 1) ^ k := by
  unfold B
  have hterm : ∀ S ∈ (Finset.univ : Finset (Fin W)).powersetCard k,
      E S x x = ((Fintype.card F : ℚ) ^ W)⁻¹ * ((Fintype.card F : ℚ) - 1) ^ k := by
    intro S hS
    rw [E_self, (Finset.mem_powersetCard.mp hS).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma sum_B_mul_B {W : ℕ} (hQ : 2 ≤ Fintype.card F) (k j : ℕ) (x y : Fin W → F) :
    ∑ z : Fin W → F, B k x z * B j z y = if k = j then B k x y else 0 := by
  unfold B
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ S ∈ (Finset.univ : Finset (Fin W)).powersetCard k,
      ∑ z : Fin W → F, ∑ T ∈ (Finset.univ : Finset (Fin W)).powersetCard j,
        E S x z * E T z y =
      ∑ T ∈ (Finset.univ : Finset (Fin W)).powersetCard j,
        if S = T then E S x y else 0 := by
    intro S _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro T _
    exact sum_E_mul_E hQ S T x y
  rw [Finset.sum_congr rfl hinner]
  by_cases hkj : k = j
  · subst hkj
    simp only [ite_true]
    apply Finset.sum_congr rfl
    intro S hS
    simp [hS]
  · simp only [hkj, ite_false]
    apply Finset.sum_eq_zero
    intro S hS
    apply Finset.sum_eq_zero
    intro T hT
    have hne : S ≠ T := by
      intro heq
      subst heq
      have h1 := (Finset.mem_powersetCard.mp hS).2
      have h2 := (Finset.mem_powersetCard.mp hT).2
      exact hkj (h1.symm.trans h2)
    simp [hne]

lemma coord_mul_E_not_mem {W : ℕ} (S : Finset (Fin W)) (i : Fin W) (hi : i ∉ S) (x y : Fin W → F) :
    (if x i ≠ y i then (Fintype.card F : ℚ) else 0) * E S x y =
      ((Fintype.card F : ℚ) - 1) * E S x y - E (insert i S) x y := by
  rw [q_ne_ind]
  unfold E
  rw [Finset.prod_insert hi]
  ring

lemma coord_mul_E_mem {W : ℕ} (S : Finset (Fin W)) (i : Fin W) (hi : i ∈ S) (x y : Fin W → F) :
    (if x i ≠ y i then (Fintype.card F : ℚ) else 0) * E S x y =
      E S x y - ((Fintype.card F : ℚ) - 1) * E (S.erase i) x y := by
  rw [q_ne_ind]
  unfold E
  have hprod : ∏ j ∈ S, h1 (x j) (y j) = h1 (x i) (y i) * ∏ j ∈ S.erase i, h1 (x j) (y j) :=
    (Finset.mul_prod_erase S _ hi).symm
  rw [hprod]
  have hsq := h1_sq (x i) (y i)
  calc
    (((Fintype.card F : ℚ) - 1) - h1 (x i) (y i)) *
        (((Fintype.card F : ℚ) ^ W)⁻¹ * (h1 (x i) (y i) * ∏ j ∈ S.erase i, h1 (x j) (y j)))
      = ((Fintype.card F : ℚ) ^ W)⁻¹ * (∏ j ∈ S.erase i, h1 (x j) (y j)) *
          ((((Fintype.card F : ℚ) - 1) * h1 (x i) (y i)) - h1 (x i) (y i) * h1 (x i) (y i)) := by ring
    _ = ((Fintype.card F : ℚ) ^ W)⁻¹ * (∏ j ∈ S.erase i, h1 (x j) (y j)) *
          (h1 (x i) (y i) - ((Fintype.card F : ℚ) - 1)) := by rw [hsq]; ring
    _ = ((Fintype.card F : ℚ) ^ W)⁻¹ * (h1 (x i) (y i) * ∏ j ∈ S.erase i, h1 (x j) (y j)) -
          ((Fintype.card F : ℚ) - 1) * (((Fintype.card F : ℚ) ^ W)⁻¹ * ∏ j ∈ S.erase i, h1 (x j) (y j)) := by ring

lemma dist_mul_E {W : ℕ} (S : Finset (Fin W)) (x y : Fin W → F) :
    (Fintype.card F : ℚ) * (hammingDist x y : ℚ) * E S x y =
      (((W - S.card : ℕ) : ℚ) * ((Fintype.card F : ℚ) - 1) + (S.card : ℚ)) * E S x y
        - ∑ i ∈ Sᶜ, E (insert i S) x y
        - ((Fintype.card F : ℚ) - 1) * ∑ i ∈ S, E (S.erase i) x y := by
  have hdist : (Fintype.card F : ℚ) * (hammingDist x y : ℚ) =
      ∑ i : Fin W, (if x i ≠ y i then (Fintype.card F : ℚ) else 0) := by
    rw [hammingDist, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero,
      nsmul_eq_mul, mul_comm]
  rw [hdist, Finset.sum_mul]
  have hsplit : ∑ i : Fin W, (if x i ≠ y i then (Fintype.card F : ℚ) else 0) * E S x y =
      (∑ i ∈ S, (if x i ≠ y i then (Fintype.card F : ℚ) else 0) * E S x y) +
      (∑ i ∈ Sᶜ, (if x i ≠ y i then (Fintype.card F : ℚ) else 0) * E S x y) := by
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  rw [hsplit]
  have hS : ∑ i ∈ S, (if x i ≠ y i then (Fintype.card F : ℚ) else 0) * E S x y =
      (S.card : ℚ) * E S x y - ((Fintype.card F : ℚ) - 1) * ∑ i ∈ S, E (S.erase i) x y := by
    rw [Finset.sum_congr rfl (fun i hi => coord_mul_E_mem S i hi x y),
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have hSc : ∑ i ∈ Sᶜ, (if x i ≠ y i then (Fintype.card F : ℚ) else 0) * E S x y =
      ((W - S.card : ℕ) : ℚ) * ((Fintype.card F : ℚ) - 1) * E S x y - ∑ i ∈ Sᶜ, E (insert i S) x y := by
    rw [Finset.sum_congr rfl (fun i hi => coord_mul_E_not_mem S i (Finset.mem_compl.mp hi) x y),
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_compl, Fintype.card_fin]
    ring
  rw [hS, hSc]
  ring

lemma sum_powersetCard_insert {W : ℕ} (k : ℕ) (x y : Fin W → F) :
    ∑ S ∈ (Finset.univ : Finset (Fin W)).powersetCard k, ∑ i ∈ Sᶜ, E (insert i S) x y =
      ((k + 1 : ℕ) : ℚ) * B (k + 1) x y := by
  unfold B
  rw [← Finset.sum_sigma _ _ (fun (p : Σ _ : Finset (Fin W), Fin W) => E (insert p.2 p.1) x y)]
  have hrhs : ((k + 1 : ℕ) : ℚ) * ∑ T ∈ (Finset.univ : Finset (Fin W)).powersetCard (k + 1), E T x y =
      ∑ T ∈ (Finset.univ : Finset (Fin W)).powersetCard (k + 1), ∑ _i ∈ T, E T x y := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro T hT
    rw [Finset.sum_const, (Finset.mem_powersetCard.mp hT).2, nsmul_eq_mul]
  rw [hrhs, ← Finset.sum_sigma _ _ (fun (q : Σ _ : Finset (Fin W), Fin W) => E q.1 x y)]
  refine Finset.sum_bij'
    (fun (p : Σ _ : Finset (Fin W), Fin W) _ => (⟨insert p.2 p.1, p.2⟩ : Σ _ : Finset (Fin W), Fin W))
    (fun (q : Σ _ : Finset (Fin W), Fin W) _ => (⟨q.1.erase q.2, q.2⟩ : Σ _ : Finset (Fin W), Fin W))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hS, hi⟩
    have hi' : p.2 ∉ p.1 := Finset.mem_compl.mp hi
    rw [Finset.mem_sigma]
    refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self p.2 p.1⟩
    rw [Finset.card_insert_of_notMem hi', (Finset.mem_powersetCard.mp hS).2]
  · intro q hq
    rcases Finset.mem_sigma.mp hq with ⟨hT, hi⟩
    rw [Finset.mem_sigma]
    refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
      Finset.mem_compl.mpr (Finset.notMem_erase q.2 q.1)⟩
    have hcard := (Finset.mem_powersetCard.mp hT).2
    rw [Finset.card_erase_of_mem hi, hcard]
    omega
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨_, hi⟩
    have hi' : p.2 ∉ p.1 := Finset.mem_compl.mp hi
    ext1
    · exact Finset.erase_insert hi'
    · rfl
  · intro q hq
    rcases Finset.mem_sigma.mp hq with ⟨_, hi⟩
    ext1
    · exact Finset.insert_erase hi
    · rfl
  · intro p _; rfl

lemma sum_powersetCard_erase {W : ℕ} (k : ℕ) (hk : 1 ≤ k) (x y : Fin W → F) :
    ∑ S ∈ (Finset.univ : Finset (Fin W)).powersetCard k, ∑ i ∈ S, E (S.erase i) x y =
      ((W - (k - 1) : ℕ) : ℚ) * B (k - 1) x y := by
  unfold B
  rw [← Finset.sum_sigma _ _ (fun (p : Σ _ : Finset (Fin W), Fin W) => E (p.1.erase p.2) x y)]
  have hrhs : ((W - (k - 1) : ℕ) : ℚ) *
        ∑ T ∈ (Finset.univ : Finset (Fin W)).powersetCard (k - 1), E T x y =
      ∑ T ∈ (Finset.univ : Finset (Fin W)).powersetCard (k - 1), ∑ _i ∈ Tᶜ, E T x y := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro T hT
    rw [Finset.sum_const, Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp hT).2,
      nsmul_eq_mul]
  rw [hrhs, ← Finset.sum_sigma _ _ (fun (q : Σ _ : Finset (Fin W), Fin W) => E q.1 x y)]
  refine Finset.sum_bij'
    (fun (p : Σ _ : Finset (Fin W), Fin W) _ => (⟨p.1.erase p.2, p.2⟩ : Σ _ : Finset (Fin W), Fin W))
    (fun (q : Σ _ : Finset (Fin W), Fin W) _ => (⟨insert q.2 q.1, q.2⟩ : Σ _ : Finset (Fin W), Fin W))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hS, hi⟩
    rw [Finset.mem_sigma]
    refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
      Finset.mem_compl.mpr (Finset.notMem_erase p.2 p.1)⟩
    rw [Finset.card_erase_of_mem hi, (Finset.mem_powersetCard.mp hS).2]
  · intro q hq
    rcases Finset.mem_sigma.mp hq with ⟨hT, hi⟩
    have hi' : q.2 ∉ q.1 := Finset.mem_compl.mp hi
    rw [Finset.mem_sigma]
    refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self q.2 q.1⟩
    rw [Finset.card_insert_of_notMem hi', (Finset.mem_powersetCard.mp hT).2]
    omega
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨_, hi⟩
    ext1
    · exact Finset.insert_erase hi
    · rfl
  · intro q hq
    rcases Finset.mem_sigma.mp hq with ⟨_, hi⟩
    have hi' : q.2 ∉ q.1 := Finset.mem_compl.mp hi
    ext1
    · exact Finset.erase_insert hi'
    · rfl
  · intro p _; rfl

lemma dist_mul_B {W : ℕ} (D k : ℕ) (hkW : k ≤ W) (x y : Fin W → F) :
    ((Fintype.card F : ℚ) * (D : ℚ) - (Fintype.card F : ℚ) * (hammingDist x y : ℚ)) * B k x y =
      ((Fintype.card F : ℚ) * (D : ℚ) - ((Fintype.card F : ℚ) - 1) * (W : ℚ) +
        (k : ℚ) * ((Fintype.card F : ℚ) - 2)) * B k x y
      + ((k + 1 : ℕ) : ℚ) * B (k + 1) x y
      + (if k = 0 then 0 else ((Fintype.card F : ℚ) - 1) * ((W - (k - 1) : ℕ) : ℚ) * B (k - 1) x y) := by
  set q : ℚ := (Fintype.card F : ℚ)
  have h1 : q * (hammingDist x y : ℚ) * B k x y =
      (((W - k : ℕ) : ℚ) * (q - 1) + (k : ℚ)) * B k x y
      - ((k + 1 : ℕ) : ℚ) * B (k + 1) x y
      - (if k = 0 then 0 else (q - 1) * ((W - (k - 1) : ℕ) : ℚ) * B (k - 1) x y) := by
    conv_lhs => unfold B
    rw [Finset.mul_sum]
    have hterm : ∀ S ∈ (Finset.univ : Finset (Fin W)).powersetCard k,
        q * (hammingDist x y : ℚ) * E S x y =
          (((W - k : ℕ) : ℚ) * (q - 1) + (k : ℚ)) * E S x y
            - ∑ i ∈ Sᶜ, E (insert i S) x y
            - (q - 1) * ∑ i ∈ S, E (S.erase i) x y := by
      intro S hS
      have hcard := (Finset.mem_powersetCard.mp hS).2
      rw [dist_mul_E S x y, hcard]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, sum_powersetCard_insert k x y]
    change (((W - k : ℕ) : ℚ) * (q - 1) + (k : ℚ)) * B k x y - ((k + 1 : ℕ) : ℚ) * B (k + 1) x y -
        (q - 1) * ∑ S ∈ (Finset.univ : Finset (Fin W)).powersetCard k, ∑ i ∈ S, E (S.erase i) x y = _
    by_cases hk0 : k = 0
    · subst hk0
      simp only [ite_true]
      have hzero : ∑ S ∈ (Finset.univ : Finset (Fin W)).powersetCard 0, ∑ i ∈ S, E (S.erase i) x y = 0 := by
        apply Finset.sum_eq_zero
        intro S hS
        have hSc : S = ∅ := Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp hS).2
        subst hSc
        simp
      rw [hzero, mul_zero]
    · simp only [hk0, ite_false]
      rw [sum_powersetCard_erase k (Nat.pos_of_ne_zero hk0) x y]
      ring
  have hWk : ((W - k : ℕ) : ℚ) = (W : ℚ) - (k : ℚ) := Nat.cast_sub hkW
  rw [sub_mul, h1, hWk]
  ring

lemma sum_code_B_mul_B_nonneg {W : ℕ} (hQ : 2 ≤ Fintype.card F)
    (CW : Finset (Fin W → F)) (k j : ℕ) :
    0 ≤ ∑ x ∈ CW, ∑ y ∈ CW, B k x y * B j x y := by
  have hsq : ∑ x ∈ CW, ∑ y ∈ CW, B k x y * B j x y =
      ∑ z : Fin W → F, ∑ w : Fin W → F, (∑ x ∈ CW, B k z x * B j x w) ^ 2 := by
    have h1 : ∀ x y : Fin W → F,
        B k x y * B j x y = ∑ z : Fin W → F, ∑ w : Fin W → F,
          (B k z x * B j x w) * (B k z y * B j y w) := by
      intro x y
      have hBk : B k x y = ∑ z : Fin W → F, B k z x * B k z y := by
        have h := sum_B_mul_B hQ k k x y
        simp only [ite_true] at h
        rw [← h]
        apply Finset.sum_congr rfl
        intro z _
        rw [B_symm k x z]
      have hBj : B j x y = ∑ w : Fin W → F, B j x w * B j y w := by
        have h := sum_B_mul_B hQ j j x y
        simp only [ite_true] at h
        rw [← h]
        apply Finset.sum_congr rfl
        intro w _
        rw [B_symm j w y]
      rw [hBk, hBj, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have hswap : ∀ y ∈ CW,
        ∑ x ∈ CW, ∑ z : Fin W → F, ∑ w : Fin W → F, (B k z x * B j x w) * (B k z y * B j y w) =
        ∑ z : Fin W → F, ∑ w : Fin W → F, (∑ x ∈ CW, B k z x * B j x w) * (B k z y * B j y w) := by
      intro y _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w _
      rw [Finset.sum_mul]
    rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    rw [← Finset.mul_sum, sq]
  rw [hsq]
  apply Finset.sum_nonneg
  intro z _
  apply Finset.sum_nonneg
  intro w _
  exact sq_nonneg _

lemma cauchy_schwarz_B {W : ℕ} (hQ : 2 ≤ Fintype.card F)
    (CW : Finset (Fin W → F)) (k : ℕ) :
    let q : ℚ := (Fintype.card F : ℚ)
    let rk : ℚ := (Nat.choose W k : ℚ) * (q - 1) ^ k
    ((CW.card : ℚ) * (rk * (q ^ W)⁻¹)) ^ 2 ≤
      (∑ x ∈ CW, ∑ y ∈ CW, B k x y * B k x y) * rk := by
  intro q rk
  have hq0 : q ≠ 0 := by
    have : (0 : ℚ) < q := by dsimp [q]; exact_mod_cast (show 0 < Fintype.card F by omega)
    exact ne_of_gt this
  have hqW0 : q ^ W ≠ 0 := pow_ne_zero W hq0
  set A : (Fin W → F) → (Fin W → F) → ℚ := fun z w => ∑ x ∈ CW, B k z x * B k x w
  set α : ℚ := (CW.card : ℚ) * (rk * (q ^ W)⁻¹)
  set γ : ℚ := ∑ x ∈ CW, ∑ y ∈ CW, B k x y * B k x y
  have hα : ∑ z : Fin W → F, ∑ w : Fin W → F, A z w * B k z w = α := by
    simp only [A, Finset.sum_mul]
    have h1 : ∑ z : Fin W → F, ∑ w : Fin W → F, ∑ x ∈ CW, B k z x * B k x w * B k z w =
        ∑ x ∈ CW, ∑ z : Fin W → F, B k z x * ∑ w : Fin W → F, B k x w * B k w z := by
      rw [Finset.sum_comm]
      calc
        ∑ w : Fin W → F, ∑ z : Fin W → F, ∑ x ∈ CW, B k z x * B k x w * B k z w
          = ∑ w : Fin W → F, ∑ x ∈ CW, ∑ z : Fin W → F, B k z x * B k x w * B k z w := by
              apply Finset.sum_congr rfl; intro w _; rw [Finset.sum_comm]
        _ = ∑ x ∈ CW, ∑ w : Fin W → F, ∑ z : Fin W → F, B k z x * B k x w * B k z w := by
              rw [Finset.sum_comm]
        _ = ∑ x ∈ CW, ∑ z : Fin W → F, ∑ w : Fin W → F, B k z x * B k x w * B k z w := by
              apply Finset.sum_congr rfl; intro x _; rw [Finset.sum_comm]
        _ = ∑ x ∈ CW, ∑ z : Fin W → F, B k z x * ∑ w : Fin W → F, B k x w * B k w z := by
              apply Finset.sum_congr rfl; intro x _
              apply Finset.sum_congr rfl; intro z _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro w _
              rw [B_symm k z w]; ring
    rw [h1]
    have h2 : ∀ x ∈ CW, ∑ z : Fin W → F, B k z x * ∑ w : Fin W → F, B k x w * B k w z =
        rk * (q ^ W)⁻¹ := by
      intro x _
      have hinner : ∀ z : Fin W → F, ∑ w : Fin W → F, B k x w * B k w z = B k x z := by
        intro z
        simpa using sum_B_mul_B hQ k k x z
      simp_rw [hinner]
      have houter : ∑ z : Fin W → F, B k z x * B k x z = B k x x := by
        have := sum_B_mul_B hQ k k x x
        simp only [ite_true] at this
        rw [← this]
        apply Finset.sum_congr rfl
        intro z _
        rw [B_symm k z x, mul_comm]
      rw [houter, B_self]
      dsimp [rk, q]
      ring
    rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]
  have hβ : ∑ z : Fin W → F, ∑ w : Fin W → F, B k z w * B k z w = rk := by
    have hinner : ∀ z : Fin W → F, ∑ w : Fin W → F, B k z w * B k z w = B k z z := by
      intro z
      have := sum_B_mul_B hQ k k z z
      simp only [ite_true] at this
      rw [← this]
      apply Finset.sum_congr rfl
      intro w _
      rw [B_symm k w z]
    simp_rw [hinner, B_self]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    dsimp [rk, q]
    field_simp [hqW0]
  have hγ : ∑ z : Fin W → F, ∑ w : Fin W → F, A z w * A z w = γ := by
    have h0 : γ = ∑ z : Fin W → F, ∑ w : Fin W → F, (A z w) ^ 2 := by
      have h1 : ∀ x y : Fin W → F,
          B k x y * B k x y = ∑ z : Fin W → F, ∑ w : Fin W → F,
            (B k z x * B k x w) * (B k z y * B k y w) := by
        intro x y
        have hBk1 : B k x y = ∑ z : Fin W → F, B k z x * B k z y := by
          have := sum_B_mul_B hQ k k x y
          simp only [ite_true] at this
          rw [← this]
          apply Finset.sum_congr rfl; intro z _; rw [B_symm k x z]
        have hBk2 : B k x y = ∑ w : Fin W → F, B k x w * B k y w := by
          have := sum_B_mul_B hQ k k x y
          simp only [ite_true] at this
          rw [← this]
          apply Finset.sum_congr rfl; intro w _; rw [B_symm k w y]
        rw [show B k x y * B k x y = (∑ z : Fin W → F, B k z x * B k z y) * (∑ w : Fin W → F, B k x w * B k y w) from congrArg₂ (· * ·) hBk1 hBk2]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro z _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro w _
        ring
      dsimp [γ, A]
      simp_rw [h1]
      rw [Finset.sum_comm]
      have hswap : ∀ y ∈ CW,
          ∑ x ∈ CW, ∑ z : Fin W → F, ∑ w : Fin W → F, (B k z x * B k x w) * (B k z y * B k y w) =
          ∑ z : Fin W → F, ∑ w : Fin W → F, (∑ x ∈ CW, B k z x * B k x w) * (B k z y * B k y w) := by
        intro y _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro z _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro w _
        rw [Finset.sum_mul]
      rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro z _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro w _
      rw [← Finset.mul_sum, sq]
    simpa [sq] using h0.symm
  by_cases hrk0 : rk = 0
  · simp [hrk0, α]
  · have hrk_nonneg : 0 ≤ rk := by
      dsimp [rk, q]
      have hq1 : (0 : ℚ) ≤ (Fintype.card F : ℚ) - 1 := by
        have : (2 : ℚ) ≤ (Fintype.card F : ℚ) := by exact_mod_cast hQ
        linarith
      positivity
    have hrk_pos : 0 < rk := lt_of_le_of_ne hrk_nonneg (Ne.symm hrk0)
    have hnonneg : 0 ≤ ∑ z : Fin W → F, ∑ w : Fin W → F, (rk * A z w - α * B k z w) ^ 2 := by
      apply Finset.sum_nonneg; intro z _
      apply Finset.sum_nonneg; intro w _
      exact sq_nonneg _
    have hexpand : ∑ z : Fin W → F, ∑ w : Fin W → F, (rk * A z w - α * B k z w) ^ 2 =
        rk * (γ * rk - α ^ 2) := by
      have hterm : ∀ z w : Fin W → F,
          (rk * A z w - α * B k z w) ^ 2 =
            rk ^ 2 * (A z w * A z w) - 2 * rk * α * (A z w * B k z w) +
            α ^ 2 * (B k z w * B k z w) := fun z w => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hγ, hα, hβ]
      ring
    rw [hexpand] at hnonneg
    nlinarith

lemma cauchy_schwarz_weighted (s : Finset ℕ) (g r : ℕ → ℚ)
    (hr : ∀ k ∈ s, 0 ≤ r k) :
    (∑ k ∈ s, g k * r k) ^ 2 ≤ (∑ k ∈ s, g k ^ 2 * r k) * (∑ k ∈ s, r k) := by
  have hnonneg : 0 ≤ ∑ k ∈ s, ∑ j ∈ s, r k * r j * (g k - g j) ^ 2 := by
    apply Finset.sum_nonneg; intro k hk
    apply Finset.sum_nonneg; intro j hj
    exact mul_nonneg (mul_nonneg (hr k hk) (hr j hj)) (sq_nonneg _)
  have hexpand : ∑ k ∈ s, ∑ j ∈ s, r k * r j * (g k - g j) ^ 2 =
      2 * ((∑ k ∈ s, g k ^ 2 * r k) * (∑ j ∈ s, r j) - (∑ k ∈ s, g k * r k) ^ 2) := by
    have hterm : ∀ k j : ℕ,
        r k * r j * (g k - g j) ^ 2 =
          (g k ^ 2 * r k) * r j - 2 * ((g k * r k) * (g j * r j)) + r k * (g j ^ 2 * r j) :=
      fun k j => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  rw [hexpand] at hnonneg
  linarith

/-- Unpunctured (R = W) MRRW1 spectral-gap bound. -/
theorem mrrw1_same_length
    (hQ : 2 ≤ Fintype.card F)
    (W L D : ℕ) (hLW : L ≤ W)
    (CW : Finset (Fin W → F))
    (hdist : ∀ x ∈ CW, ∀ y ∈ CW, x ≠ y → D ≤ hammingDist x y)
    (g : ℕ → ℚ) (eps : ℚ)
    (hg_nonneg : ∀ k : ℕ, 0 ≤ g k)
    (hg_zero : ∀ k : ℕ, L + 1 ≤ k → g k = 0)
    (hg_pos : ∃ k : ℕ, k ≤ L ∧ 0 ≤ g k ∧ g k ≠ 0)
    (heps_nonneg : 0 ≤ eps) (_heps_ne : eps ≠ 0)
    (hrec : ∀ k : ℕ, k ≤ L →
      let q : ℚ := (Fintype.card F : ℚ)
      eps * g k ≤
        (q * (D : ℚ) - (q - 1) * (W : ℚ) + (k : ℚ) * (q - 2)) * g k +
        (if k = 0 then 0 else (k : ℚ) * g (k - 1)) +
        (q - 1) * ((W - k : ℕ) : ℚ) * g (k + 1)) :
    let Q := Fintype.card F
    (CW.card : ℚ) * eps ≤
      (Q : ℚ) * (D : ℚ) *
        ∑ k ∈ Finset.range (L + 1), (Nat.choose W k : ℚ) * (((Q - 1 : ℕ) : ℚ) ^ k) := by
  intro Q
  set q : ℚ := (Q : ℚ)
  have hq_ge2 : (2 : ℚ) ≤ q := by dsimp [q]; exact_mod_cast hQ
  have hq1_nn : (0 : ℚ) ≤ q - 1 := by linarith
  have hq_pos : (0 : ℚ) < q := by linarith
  have hqW_pos : (0 : ℚ) < q ^ W := pow_pos hq_pos W
  have hq1_eq : ((Q - 1 : ℕ) : ℚ) = q - 1 := Nat.cast_sub (by omega)
  simp_rw [hq1_eq]
  set r : ℕ → ℚ := fun k => (Nat.choose W k : ℚ) * (q - 1) ^ k
  set NL : ℚ := ∑ k ∈ Finset.range (L + 1), r k
  by_cases hCW0 : CW.card = 0
  · rw [hCW0, Nat.cast_zero, zero_mul]
    have hNL_nonneg : 0 ≤ NL := Finset.sum_nonneg (fun k _ => by dsimp [r]; positivity)
    exact mul_nonneg (mul_nonneg (le_of_lt hq_pos) (Nat.cast_nonneg D)) hNL_nonneg
  have hCW_pos : (0 : ℚ) < (CW.card : ℚ) := by
    exact_mod_cast Nat.pos_of_ne_zero hCW0
  set G : (Fin W → F) → (Fin W → F) → ℚ := fun x y => ∑ k ∈ Finset.range (L + 1), g k * B k x y
  -- Define spectral coefficients c_k of (q*D - q*dist) * G
  set c : ℕ → ℚ := fun k =>
    (q * (D : ℚ) - (q - 1) * (W : ℚ) + (k : ℚ) * (q - 2)) * g k +
    (if k = 0 then 0 else (k : ℚ) * g (k - 1)) +
    (q - 1) * ((W - k : ℕ) : ℚ) * g (k + 1)
  -- Identity: (q*D - q*dist(x,y)) * G(x,y) = ∑_{k=0}^L c_k B_k(x,y) + (L+1)*g(L)*B_{L+1}(x,y)
  have hMG : ∀ x y : Fin W → F,
      (q * (D : ℚ) - q * (hammingDist x y : ℚ)) * G x y =
        (∑ k ∈ Finset.range (L + 1), c k * B k x y) + ((L + 1 : ℕ) : ℚ) * g L * B (L + 1) x y := by
    intro x y
    dsimp only [G]
    rw [Finset.mul_sum]
    have hstep : ∀ k ∈ Finset.range (L + 1),
        (q * (D : ℚ) - q * (hammingDist x y : ℚ)) * (g k * B k x y) =
          (q * (D : ℚ) - (q - 1) * (W : ℚ) + (k : ℚ) * (q - 2)) * g k * B k x y +
          ((k + 1 : ℕ) : ℚ) * g k * B (k + 1) x y +
          (if k = 0 then 0 else (q - 1) * ((W - (k - 1) : ℕ) : ℚ) * g k * B (k - 1) x y) := by
      intro k hk
      have hkL : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hkW : k ≤ W := le_trans hkL hLW
      have hB := dist_mul_B D k hkW x y
      calc
        (q * (D : ℚ) - q * (hammingDist x y : ℚ)) * (g k * B k x y)
          = g k * ((q * (D : ℚ) - q * (hammingDist x y : ℚ)) * B k x y) := by ring
        _ = g k * (((q * (D : ℚ) - (q - 1) * (W : ℚ) + (k : ℚ) * (q - 2)) * B k x y +
              ((k + 1 : ℕ) : ℚ) * B (k + 1) x y +
              (if k = 0 then 0 else (q - 1) * ((W - (k - 1) : ℕ) : ℚ) * B (k - 1) x y))) := by
              rw [hB]
        _ = _ := by
              split_ifs <;> ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_add_distrib]
    -- Re-index the B(k+1) sum:
    have hshift1 : ∑ k ∈ Finset.range (L + 1), ((k + 1 : ℕ) : ℚ) * g k * B (k + 1) x y =
        (∑ k ∈ Finset.range (L + 1), (if k = 0 then 0 else (k : ℚ) * g (k - 1)) * B k x y) +
        ((L + 1 : ℕ) : ℚ) * g L * B (L + 1) x y := by
      rw [Finset.sum_range_succ]
      congr 1
      rw [Finset.sum_range_succ']
      simp only [ite_true, zero_mul, add_zero]
      apply Finset.sum_congr rfl
      intro k _
      simp
    -- Re-index the B(k-1) sum:
    have hshift2 : ∑ k ∈ Finset.range (L + 1),
          (if k = 0 then 0 else (q - 1) * ((W - (k - 1) : ℕ) : ℚ) * g k * B (k - 1) x y) =
        ∑ k ∈ Finset.range (L + 1), (q - 1) * ((W - k : ℕ) : ℚ) * g (k + 1) * B k x y := by
      rw [Finset.sum_range_succ']
      simp only [ite_true, add_zero]
      rw [Finset.sum_range_succ]
      have hlast : g (L + 1) = 0 := hg_zero (L + 1) (le_refl _)
      simp only [hlast, mul_zero, zero_mul, add_zero]
      apply Finset.sum_congr rfl
      intro k _
      simp
    rw [hshift1, hshift2]
    have hcomb : ∀ k ∈ Finset.range (L + 1),
        (q * (D : ℚ) - (q - 1) * (W : ℚ) + (k : ℚ) * (q - 2)) * g k * B k x y +
        (if k = 0 then 0 else (k : ℚ) * g (k - 1)) * B k x y +
        (q - 1) * ((W - k : ℕ) : ℚ) * g (k + 1) * B k x y = c k * B k x y := by
      intro k _; dsimp [c]; ring
    rw [← add_assoc, add_right_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl hcomb]
  -- Upper bound on ∑_{x,y ∈ CW} (q*D - q*dist(x,y)) * G(x,y)^2
  set G0 : ℚ := (q ^ W)⁻¹ * ∑ k ∈ Finset.range (L + 1), g k * r k
  have hGxx : ∀ x : Fin W → F, G x x = G0 := by
    intro x
    dsimp [G, G0, r]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [B_self]
    dsimp [q]
    ring
  have hUpper : ∑ x ∈ CW, ∑ y ∈ CW, (q * (D : ℚ) - q * (hammingDist x y : ℚ)) * (G x y * G x y) ≤
      (CW.card : ℚ) * q * (D : ℚ) * G0 ^ 2 := by
    have hpt : ∀ x ∈ CW, ∑ y ∈ CW, (q * (D : ℚ) - q * (hammingDist x y : ℚ)) * (G x y * G x y) ≤
        q * (D : ℚ) * G0 ^ 2 := by
      intro x hx
      rw [← Finset.add_sum_erase _ _ hx]
      have hdiag : (q * (D : ℚ) - q * (hammingDist x x : ℚ)) * (G x x * G x x) =
          q * (D : ℚ) * G0 ^ 2 := by
        rw [hammingDist_self, Nat.cast_zero, mul_zero, sub_zero, hGxx x, sq]
      have hoff : ∑ y ∈ CW.erase x, (q * (D : ℚ) - q * (hammingDist x y : ℚ)) * (G x y * G x y) ≤ 0 := by
        apply Finset.sum_nonpos
        intro y hy
        have hne : x ≠ y := (Finset.mem_erase.mp hy).1.symm
        have hyCW : y ∈ CW := (Finset.mem_erase.mp hy).2
        have hD : (D : ℚ) ≤ (hammingDist x y : ℚ) := by exact_mod_cast hdist x hx y hyCW hne
        have hcoeff : q * (D : ℚ) - q * (hammingDist x y : ℚ) ≤ 0 := by nlinarith
        exact mul_nonpos_of_nonpos_of_nonneg hcoeff (mul_self_nonneg _)
      linarith
    calc
      ∑ x ∈ CW, ∑ y ∈ CW, (q * (D : ℚ) - q * (hammingDist x y : ℚ)) * (G x y * G x y)
        ≤ ∑ _x ∈ CW, (q * (D : ℚ) * G0 ^ 2) := Finset.sum_le_sum hpt
      _ = (CW.card : ℚ) * q * (D : ℚ) * G0 ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  -- Lower bound 1 (Schur product): ∑ (M - eps*G) * G ≥ 0
  have hLower1 : eps * ∑ x ∈ CW, ∑ y ∈ CW, G x y * G x y ≤
      ∑ x ∈ CW, ∑ y ∈ CW, (q * (D : ℚ) - q * (hammingDist x y : ℚ)) * (G x y * G x y) := by
    have hdiff : ∑ x ∈ CW, ∑ y ∈ CW, (q * (D : ℚ) - q * (hammingDist x y : ℚ)) * (G x y * G x y) -
        eps * ∑ x ∈ CW, ∑ y ∈ CW, G x y * G x y =
        (∑ k ∈ Finset.range (L + 1), ∑ j ∈ Finset.range (L + 1),
          (c k - eps * g k) * g j * ∑ x ∈ CW, ∑ y ∈ CW, B k x y * B j x y) +
        (∑ j ∈ Finset.range (L + 1),
          ((L + 1 : ℕ) : ℚ) * g L * g j * ∑ x ∈ CW, ∑ y ∈ CW, B (L + 1) x y * B j x y) := by
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      have hsub : ∀ x y : Fin W → F,
          (q * (D : ℚ) - q * (hammingDist x y : ℚ)) * (G x y * G x y) - eps * (G x y * G x y) =
          (∑ k ∈ Finset.range (L + 1), ∑ j ∈ Finset.range (L + 1),
            (c k - eps * g k) * g j * (B k x y * B j x y)) +
          (∑ j ∈ Finset.range (L + 1),
            ((L + 1 : ℕ) : ℚ) * g L * g j * (B (L + 1) x y * B j x y)) := by
        intro x y
        have h1 : (q * (D : ℚ) - q * (hammingDist x y : ℚ)) * (G x y * G x y) - eps * (G x y * G x y) =
            ((q * (D : ℚ) - q * (hammingDist x y : ℚ)) * G x y - eps * G x y) * G x y := by ring
        rw [h1, hMG x y]
        have h2 : (∑ k ∈ Finset.range (L + 1), c k * B k x y) +
              ((L + 1 : ℕ) : ℚ) * g L * B (L + 1) x y - eps * G x y =
            (∑ k ∈ Finset.range (L + 1), (c k - eps * g k) * B k x y) +
              ((L + 1 : ℕ) : ℚ) * g L * B (L + 1) x y := by
          dsimp [G]
          rw [Finset.mul_sum, add_sub_right_comm, ← Finset.sum_sub_distrib]
          congr 1
          apply Finset.sum_congr rfl; intro k _; ring
        rw [h2, add_mul]
        congr 1
        · dsimp [G]
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro k _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _
          ring
        · dsimp [G]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _
          ring
      have hxy : ∀ x ∈ CW,
          ∑ y ∈ CW, ((q * (D : ℚ) - q * (hammingDist x y : ℚ)) * (G x y * G x y) - eps * (G x y * G x y)) =
          (∑ k ∈ Finset.range (L + 1), ∑ j ∈ Finset.range (L + 1),
            (c k - eps * g k) * g j * ∑ y ∈ CW, B k x y * B j x y) +
          (∑ j ∈ Finset.range (L + 1),
            ((L + 1 : ℕ) : ℚ) * g L * g j * ∑ y ∈ CW, B (L + 1) x y * B j x y) := by
        intro x _
        simp_rw [hsub, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro k _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.mul_sum]
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.mul_sum]
      simp_rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_congr rfl hxy, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro k _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        rw [← Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _; rw [Finset.mul_sum]
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        rw [← Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _; rw [Finset.mul_sum]
    have hpos1 : 0 ≤ ∑ k ∈ Finset.range (L + 1), ∑ j ∈ Finset.range (L + 1),
        (c k - eps * g k) * g j * ∑ x ∈ CW, ∑ y ∈ CW, B k x y * B j x y := by
      apply Finset.sum_nonneg; intro k hk
      apply Finset.sum_nonneg; intro j _
      have hkL : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hc : 0 ≤ c k - eps * g k := sub_nonneg.mpr (hrec k hkL)
      exact mul_nonneg (mul_nonneg hc (hg_nonneg j)) (sum_code_B_mul_B_nonneg hQ CW k j)
    have hpos2 : 0 ≤ ∑ j ∈ Finset.range (L + 1),
        ((L + 1 : ℕ) : ℚ) * g L * g j * ∑ x ∈ CW, ∑ y ∈ CW, B (L + 1) x y * B j x y := by
      apply Finset.sum_nonneg; intro j _
      exact mul_nonneg
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hg_nonneg L)) (hg_nonneg j))
        (sum_code_B_mul_B_nonneg hQ CW (L + 1) j)
    linarith
  -- Lower bound 2: NL * ∑_{x,y ∈ CW} G(x,y)^2 ≥ (CW.card * G0)^2
  have hLower2 : ((CW.card : ℚ) * G0) ^ 2 ≤ NL * ∑ x ∈ CW, ∑ y ∈ CW, G x y * G x y := by
    have hGsq_ge : ∑ k ∈ Finset.range (L + 1), g k ^ 2 * ∑ x ∈ CW, ∑ y ∈ CW, B k x y * B k x y ≤
        ∑ x ∈ CW, ∑ y ∈ CW, G x y * G x y := by
      have hexp : ∑ x ∈ CW, ∑ y ∈ CW, G x y * G x y =
          ∑ k ∈ Finset.range (L + 1), ∑ j ∈ Finset.range (L + 1),
            g k * g j * ∑ x ∈ CW, ∑ y ∈ CW, B k x y * B j x y := by
        have hxy : ∀ x y : Fin W → F,
            G x y * G x y = ∑ k ∈ Finset.range (L + 1), ∑ j ∈ Finset.range (L + 1),
              g k * g j * (B k x y * B j x y) := by
          intro x y; dsimp [G]
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro k _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _; ring
        simp_rw [hxy]
        have hinner : ∀ x ∈ CW,
            ∑ y ∈ CW, ∑ k ∈ Finset.range (L + 1), ∑ j ∈ Finset.range (L + 1),
              g k * g j * (B k x y * B j x y) =
            ∑ k ∈ Finset.range (L + 1), ∑ j ∈ Finset.range (L + 1),
              g k * g j * ∑ y ∈ CW, B k x y * B j x y := by
          intro x _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro k _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.mul_sum]
        rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro k _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.mul_sum]
      rw [hexp]
      apply Finset.sum_le_sum
      intro k hk
      rw [← Finset.add_sum_erase _ _ hk]
      have hdiag : g k ^ 2 * ∑ x ∈ CW, ∑ y ∈ CW, B k x y * B k x y =
          g k * g k * ∑ x ∈ CW, ∑ y ∈ CW, B k x y * B k x y := by ring
      have hoff : 0 ≤ ∑ j ∈ (Finset.range (L + 1)).erase k,
          g k * g j * ∑ x ∈ CW, ∑ y ∈ CW, B k x y * B j x y := by
        apply Finset.sum_nonneg; intro j _
        exact mul_nonneg (mul_nonneg (hg_nonneg k) (hg_nonneg j)) (sum_code_B_mul_B_nonneg hQ CW k j)
      linarith
    have hdiag_ge : ((CW.card : ℚ) * (q ^ W)⁻¹) ^ 2 * ∑ k ∈ Finset.range (L + 1), g k ^ 2 * r k ≤
        ∑ k ∈ Finset.range (L + 1), g k ^ 2 * ∑ x ∈ CW, ∑ y ∈ CW, B k x y * B k x y := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k hk
      have hkL : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hkW : k ≤ W := le_trans hkL hLW
      have hrk_pos : 0 < r k := by
        dsimp [r]
        have hch : 0 < Nat.choose W k := Nat.choose_pos hkW
        have hq1 : (0 : ℚ) < q - 1 := by linarith
        positivity
      have hcs := cauchy_schwarz_B hQ CW k
      have hcs' : ((CW.card : ℚ) * (q ^ W)⁻¹) ^ 2 * r k ≤
          ∑ x ∈ CW, ∑ y ∈ CW, B k x y * B k x y := by
        have hmul : ((CW.card : ℚ) * (q ^ W)⁻¹) ^ 2 * r k * r k ≤
            (∑ x ∈ CW, ∑ y ∈ CW, B k x y * B k x y) * r k := by
          have : ((CW.card : ℚ) * (r k * (q ^ W)⁻¹)) ^ 2 =
              ((CW.card : ℚ) * (q ^ W)⁻¹) ^ 2 * r k * r k := by ring
          linarith
        exact le_of_mul_le_mul_right hmul hrk_pos
      have hgk2 : 0 ≤ g k ^ 2 := sq_nonneg _
      calc
        ((CW.card : ℚ) * (q ^ W)⁻¹) ^ 2 * (g k ^ 2 * r k)
          = g k ^ 2 * (((CW.card : ℚ) * (q ^ W)⁻¹) ^ 2 * r k) := by ring
        _ ≤ g k ^ 2 * ∑ x ∈ CW, ∑ y ∈ CW, B k x y * B k x y :=
          mul_le_mul_of_nonneg_left hcs' hgk2
    have hNL_nonneg : 0 ≤ NL := Finset.sum_nonneg (fun k _ => by dsimp [r]; positivity)
    have hcs_w := cauchy_schwarz_weighted (Finset.range (L + 1)) g r
      (fun k _ => by dsimp [r]; positivity)
    have hG0_sq : ((CW.card : ℚ) * G0) ^ 2 =
        ((CW.card : ℚ) * (q ^ W)⁻¹) ^ 2 * (∑ k ∈ Finset.range (L + 1), g k * r k) ^ 2 := by
      dsimp [G0]; ring
    rw [hG0_sq]
    calc
      ((CW.card : ℚ) * (q ^ W)⁻¹) ^ 2 * (∑ k ∈ Finset.range (L + 1), g k * r k) ^ 2
        ≤ ((CW.card : ℚ) * (q ^ W)⁻¹) ^ 2 *
            ((∑ k ∈ Finset.range (L + 1), g k ^ 2 * r k) * NL) :=
          mul_le_mul_of_nonneg_left hcs_w (sq_nonneg _)
      _ = NL * (((CW.card : ℚ) * (q ^ W)⁻¹) ^ 2 * ∑ k ∈ Finset.range (L + 1), g k ^ 2 * r k) := by
          ring
      _ ≤ NL * ∑ k ∈ Finset.range (L + 1), g k ^ 2 * ∑ x ∈ CW, ∑ y ∈ CW, B k x y * B k x y :=
          mul_le_mul_of_nonneg_left hdiag_ge hNL_nonneg
      _ ≤ NL * ∑ x ∈ CW, ∑ y ∈ CW, G x y * G x y :=
          mul_le_mul_of_nonneg_left hGsq_ge hNL_nonneg
  -- Combine hUpper, hLower1, hLower2 and cancel CW.card * G0^2 > 0
  have hG0_pos : 0 < G0 := by
    rcases hg_pos with ⟨k0, hk0L, hk0_nn, hk0_ne⟩
    have hk0_pos : 0 < g k0 := lt_of_le_of_ne hk0_nn (Ne.symm hk0_ne)
    have hk0W : k0 ≤ W := le_trans hk0L hLW
    have hrk0_pos : 0 < r k0 := by
      dsimp [r]
      have hch : 0 < Nat.choose W k0 := Nat.choose_pos hk0W
      have hq1 : (0 : ℚ) < q - 1 := by linarith
      positivity
    have hsum_pos : 0 < ∑ k ∈ Finset.range (L + 1), g k * r k := by
      have hmem : k0 ∈ Finset.range (L + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk0L)
      have hle : g k0 * r k0 ≤ ∑ k ∈ Finset.range (L + 1), g k * r k :=
        Finset.single_le_sum (fun k _ => mul_nonneg (hg_nonneg k) (by dsimp [r]; positivity)) hmem
      exact lt_of_lt_of_le (mul_pos hk0_pos hrk0_pos) hle
    exact mul_pos (inv_pos.mpr hqW_pos) hsum_pos
  have hNL_nonneg : 0 ≤ NL := Finset.sum_nonneg (fun k _ => by dsimp [r]; positivity)
  have hcomb : eps * ((CW.card : ℚ) * G0) ^ 2 ≤ NL * ((CW.card : ℚ) * q * (D : ℚ) * G0 ^ 2) := by
    calc
      eps * ((CW.card : ℚ) * G0) ^ 2
        ≤ eps * (NL * ∑ x ∈ CW, ∑ y ∈ CW, G x y * G x y) :=
          mul_le_mul_of_nonneg_left hLower2 heps_nonneg
      _ = NL * (eps * ∑ x ∈ CW, ∑ y ∈ CW, G x y * G x y) := by ring
      _ ≤ NL * ∑ x ∈ CW, ∑ y ∈ CW, (q * (D : ℚ) - q * (hammingDist x y : ℚ)) * (G x y * G x y) :=
          mul_le_mul_of_nonneg_left hLower1 hNL_nonneg
      _ ≤ NL * ((CW.card : ℚ) * q * (D : ℚ) * G0 ^ 2) :=
          mul_le_mul_of_nonneg_left hUpper hNL_nonneg
  have hfac_pos : 0 < (CW.card : ℚ) * G0 ^ 2 := mul_pos hCW_pos (sq_pos_of_pos hG0_pos)
  have hcomb' : ((CW.card : ℚ) * eps) * ((CW.card : ℚ) * G0 ^ 2) ≤
      (q * (D : ℚ) * NL) * ((CW.card : ℚ) * G0 ^ 2) := by linarith
  exact le_of_mul_le_mul_right hcomb' hfac_pos

/-- Full punctured MRRW1 theorem (exact statement of pnp 957e506b4b9d). -/
theorem punctured_mrrw1 :
    ∀ (F : Type) [Fintype F] [DecidableEq F], 2 ≤ Fintype.card F →
      ∀ (R W L D : Nat), W ≤ R → L ≤ W →
      ∀ (C : Finset (Fin R → F)),
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → D ≤ hammingDist x y) →
      ∀ (g : Nat → Rat) (eps : Rat),
      (∀ k : Nat, 0 ≤ g k) →
      (∀ k : Nat, L + 1 ≤ k → g k = 0) →
      (∃ k : Nat, k ≤ L ∧ 0 ≤ g k ∧ g k ≠ 0) →
      0 ≤ eps → eps ≠ 0 →
      (∀ k : Nat, k ≤ L →
        let q : Rat := (Fintype.card F : Rat)
        eps * g k ≤
          (q * (D : Rat) - (q - 1) * (W : Rat) + (k : Rat) * (q - 2)) * g k +
          (if k = 0 then 0 else (k : Rat) * g (k - 1)) +
          (q - 1) * ((W - k : Nat) : Rat) * g (k + 1)) →
      let Q := Fintype.card F
      (C.card : Rat) * eps ≤
        ((Q : Rat) ^ (R - W)) * (Q : Rat) * (D : Rat) *
          Finset.sum (Finset.range (L + 1))
            (fun k ↦ (Nat.choose W k : Rat) * (((Q - 1 : Nat) : Rat) ^ k)) := by
  intro F _ _ hQ R W L D hWR hLW C hdist g eps hg_nn hg_z hg_p heps_nn heps_ne hrec Q
  let tail : (Fin R → F) → (Fin (R - W) → F) := fun x j => x ⟨W + j.val, by omega⟩
  let head : (Fin R → F) → (Fin W → F) := fun x i => x ⟨i.val, by omega⟩
  -- Pigeonhole on tail fibers: ∃ t, C.card ≤ Q^(R-W) * (C.filter (tail · = t)).card
  have hpig : ∃ t : Fin (R - W) → F, C.card ≤ Q ^ (R - W) * (C.filter (fun x => tail x = t)).card := by
    by_contra hall
    push Not at hall
    have hsum_lt : ∑ t : Fin (R - W) → F, Q ^ (R - W) * (C.filter (fun x => tail x = t)).card <
        ∑ _t : Fin (R - W) → F, C.card := by
      have hne : (Finset.univ : Finset (Fin (R - W) → F)).Nonempty := by
        have hF : Nonempty F := Fintype.card_pos_iff.mp (by omega)
        exact ⟨fun _ => Classical.arbitrary F, Finset.mem_univ _⟩
      exact Finset.sum_lt_sum_of_nonempty hne (fun t _ => hall t)
    have hlhs : ∑ t : Fin (R - W) → F, (C.filter (fun x => tail x = t)).card = C.card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext x
        simp
      · intro t1 _ t2 _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro x hx1 hx2
        exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
    rw [← Finset.mul_sum, hlhs, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, smul_eq_mul] at hsum_lt
    exact lt_irrefl _ hsum_lt
  rcases hpig with ⟨t0, ht0⟩
  let C' := C.filter (fun x => tail x = t0)
  let CW := C'.image head
  have hinj : Set.InjOn head C' := by
    intro x hx y hy hxy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    funext i
    by_cases hi : i.val < W
    · have := congr_fun hxy ⟨i.val, hi⟩
      simpa [head] using this
    · have hge : W ≤ i.val := by omega
      have := congr_fun (hx'.trans hy'.symm) ⟨i.val - W, by omega⟩
      have heq : (⟨W + (i.val - W), by omega⟩ : Fin R) = i := by
        ext; dsimp; omega
      simpa [tail, heq] using this
  have hCW_card : CW.card = C'.card := Finset.card_image_of_injOn hinj
  have hCW_dist : ∀ x ∈ CW, ∀ y ∈ CW, x ≠ y → D ≤ hammingDist x y := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨x0, hx0, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨y0, hy0, rfl⟩
    have hx0y0 : x0 ≠ y0 := fun h => hxy (congrArg head h)
    have hD := hdist x0 (Finset.mem_filter.mp hx0).1 y0 (Finset.mem_filter.mp hy0).1 hx0y0
    have htail : tail x0 = tail y0 :=
      (Finset.mem_filter.mp hx0).2.trans (Finset.mem_filter.mp hy0).2.symm
    have hdist_eq : hammingDist x0 y0 = hammingDist (head x0) (head y0) := by
      unfold hammingDist
      refine Finset.card_bij (fun (i : Fin R) hi => (⟨i.val, ?_⟩ : Fin W)) ?_ ?_ ?_
      · by_contra hge
        have hW : W ≤ i.val := by omega
        have hne : x0 i ≠ y0 i := (Finset.mem_filter.mp hi).2
        have hsame := congr_fun htail ⟨i.val - W, by omega⟩
        have heq : (⟨W + (i.val - W), by omega⟩ : Fin R) = i := by ext; dsimp; omega
        dsimp [tail] at hsame; rw [heq] at hsame
        exact hne hsame
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · intro i1 _ i2 _ heq
        ext
        exact congrArg (fun (z : Fin W) => z.val) heq
      · intro j hj
        refine ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ext; rfl⟩
        exact (Finset.mem_filter.mp hj).2
    omega
  have hW := mrrw1_same_length hQ W L D hLW CW hCW_dist g eps hg_nn hg_z hg_p heps_nn heps_ne hrec
  have hC_le : (C.card : ℚ) ≤ ((Q : ℚ) ^ (R - W)) * (CW.card : ℚ) := by
    rw [hCW_card]
    exact_mod_cast ht0
  calc
    (C.card : ℚ) * eps
      ≤ ((Q : ℚ) ^ (R - W)) * (CW.card : ℚ) * eps :=
        mul_le_mul_of_nonneg_right hC_le heps_nn
    _ = ((Q : ℚ) ^ (R - W)) * ((CW.card : ℚ) * eps) := by ring
    _ ≤ ((Q : ℚ) ^ (R - W)) *
          ((Q : ℚ) * (D : ℚ) *
            ∑ k ∈ Finset.range (L + 1), (Nat.choose W k : ℚ) * (((Q - 1 : ℕ) : ℚ) ^ k)) :=
        mul_le_mul_of_nonneg_left hW (by positivity)
    _ = _ := by ring

end HammingScheme

end PuncturedMRRW1

/-!
# GF(64) Pure-Rat Punctured-MRRW1 3T & 4T Division-Algebra Tensor-Rank Bounds

Proves pnp row `54194199d93f` (`PURE-RAT-PUNCTURED-MRRW1-4T-RECORD-GF64`, L2 t0 r1 30p,
defs `none`): over any finite field `F` of cardinality 64,
- `127 / 63 < 77 / 38` and `hasRTensorLB F 3 77 38` (bilinear / 3T record `77/38`),
- `12097 / 3969 < 117 / 38`, `523 / 171 < 117 / 38`, and `hasRTensorLB F 4 117 38`
  (trilinear / 4T record `117/38`).

Proof architecture (100% pure `ℚ`/`ℕ`, zero `ℝ`):
1. Pure-`ℚ` Chernoff ball-volume bound: for `t = 1 / 2500`,
   `∑_{k=0}^L C(W, k) * 63^k ≤ (2563 / 2500)^W * 2500^L`.
2. Explicit rational parabolic-tent radial test function
   `tentG L k = (1/50)^k * (L + 1 - k) * (k + 1001 - L)` supported on `[L - 1000, L]`,
   giving `eps = 1` in `PuncturedMRRW1.punctured_mrrw1` for both:
   - 3T: `W = 13 * M / 12`, `L = M / 38`, `D = M` (`B = 228`),
   - 4T: `W = 125 * M / 57`, `L = M / 19`, `D = 77 * M / 38` (`B = 114`).
3. Zero-padding from `R` to `max R W` removes any `W ≤ R` case split.
4. Bilinear-to-code reduction (`r = 3`) yields a linear `[R, M, ≥ M]` code;
   trilinear-to-code reduction (`r = 4`) restricts the rank-`R` decomposition to the support
   of the third factor `Af 2 · u` and applies the 3T lower bound to get a linear
   `[R, M, ≥ 77 * M / 38]` code.
-/

namespace GF64MRRW1

lemma div_sub_le_mul (M k d c : ℕ) (hd : 0 < d) (h : M / d - c ≤ k) : M ≤ d * k + d * (c + 1) := by
  have h1 : M / d ≤ k + c := by omega
  have h2 : M < d * (M / d + 1) := by
    have := Nat.div_add_mod M d
    have := Nat.mod_lt M hd
    nlinarith
  nlinarith

lemma mul_div_lower (a M d : ℕ) (hd : 0 < d) : a * M ≤ d * (a * M / d) + d := by
  have h1 := Nat.div_add_mod (a * M) d
  have h2 := Nat.mod_lt (a * M) hd
  omega

lemma base_pow_250 : ((2563 : ℚ) / 2500) ^ 250 * (2500 : ℚ) ^ 6 ≤ (64 : ℚ) ^ 13 / 2 := by
  have h1 : ((2563 : ℚ) / 2500) ^ 5 ≤ (1133 : ℚ) / 1000 := by norm_num
  have h2 : ((1133 : ℚ) / 1000) ^ 5 ≤ (187 : ℚ) / 100 := by norm_num
  have h3 : ((187 : ℚ) / 100) ^ 10 * (2500 : ℚ) ^ 6 ≤ (64 : ℚ) ^ 13 / 2 := by norm_num
  have h25 : ((2563 : ℚ) / 2500) ^ 25 ≤ (187 : ℚ) / 100 := by
    calc ((2563 : ℚ) / 2500) ^ 25 = (((2563 : ℚ) / 2500) ^ 5) ^ 5 := by ring
      _ ≤ ((1133 : ℚ) / 1000) ^ 5 := pow_le_pow_left₀ (by positivity) h1 5
      _ ≤ (187 : ℚ) / 100 := h2
  have h250 : ((2563 : ℚ) / 2500) ^ 250 ≤ ((187 : ℚ) / 100) ^ 10 := by
    calc ((2563 : ℚ) / 2500) ^ 250 = (((2563 : ℚ) / 2500) ^ 25) ^ 10 := by ring
      _ ≤ ((187 : ℚ) / 100) ^ 10 := pow_le_pow_left₀ (by positivity) h25 10
  calc ((2563 : ℚ) / 2500) ^ 250 * (2500 : ℚ) ^ 6
      ≤ ((187 : ℚ) / 100) ^ 10 * (2500 : ℚ) ^ 6 :=
        mul_le_mul_of_nonneg_right h250 (by positivity)
    _ ≤ (64 : ℚ) ^ 13 / 2 := h3

lemma base_pow_247 : ((2563 : ℚ) / 2500) ^ 247 * (2500 : ℚ) ^ 6 ≤ (64 : ℚ) ^ 13 / 2 := by
  have hle : ((2563 : ℚ) / 2500) ^ 247 ≤ ((2563 : ℚ) / 2500) ^ 250 :=
    pow_le_pow_right₀ (by norm_num) (by norm_num)
  exact le_trans (mul_le_mul_of_nonneg_right hle (by positivity)) base_pow_250

/-- Pure-rational Chernoff bound on the Q=64 Hamming ball volume with `t = 1 / 2500`. -/
lemma vol64_chernoff (W L : ℕ) (hLW : L ≤ W) :
    (∑ k ∈ Finset.range (L + 1), (Nat.choose W k : ℚ) * (63 : ℚ) ^ k) ≤
      ((2563 : ℚ) / 2500) ^ W * (2500 : ℚ) ^ L := by
  have h1 : ∀ k ∈ Finset.range (L + 1),
      (Nat.choose W k : ℚ) * (63 : ℚ) ^ k ≤
        (Nat.choose W k : ℚ) * ((63 : ℚ) / 2500) ^ k * (2500 : ℚ) ^ L := by
    intro k hk
    have hkL : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow : (2500 : ℚ) ^ k ≤ (2500 : ℚ) ^ L :=
      pow_le_pow_right₀ (by norm_num) hkL
    have hdiv : ((63 : ℚ) / 2500) ^ k * (2500 : ℚ) ^ k = (63 : ℚ) ^ k := by
      rw [div_pow, div_mul_cancel₀ _ (by positivity)]
    calc (Nat.choose W k : ℚ) * (63 : ℚ) ^ k
        = (Nat.choose W k : ℚ) * ((63 : ℚ) / 2500) ^ k * (2500 : ℚ) ^ k := by
            rw [mul_assoc, hdiv]
      _ ≤ (Nat.choose W k : ℚ) * ((63 : ℚ) / 2500) ^ k * (2500 : ℚ) ^ L :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
  have hsub : Finset.range (L + 1) ⊆ Finset.range (W + 1) :=
    Finset.range_mono (Nat.succ_le_succ hLW)
  have hbinom : ∑ k ∈ Finset.range (W + 1),
      (Nat.choose W k : ℚ) * ((63 : ℚ) / 2500) ^ k = ((2563 : ℚ) / 2500) ^ W := by
    have h := add_pow ((63 : ℚ) / 2500) (1 : ℚ) W
    have hval : (63 : ℚ) / 2500 + 1 = (2563 : ℚ) / 2500 := by norm_num
    rw [hval] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro k _
    ring
  calc ∑ k ∈ Finset.range (L + 1), (Nat.choose W k : ℚ) * (63 : ℚ) ^ k
      ≤ ∑ k ∈ Finset.range (L + 1),
          (Nat.choose W k : ℚ) * ((63 : ℚ) / 2500) ^ k * (2500 : ℚ) ^ L :=
        Finset.sum_le_sum h1
    _ = (∑ k ∈ Finset.range (L + 1),
          (Nat.choose W k : ℚ) * ((63 : ℚ) / 2500) ^ k) * (2500 : ℚ) ^ L := by
        rw [Finset.sum_mul]
    _ ≤ (∑ k ∈ Finset.range (W + 1),
          (Nat.choose W k : ℚ) * ((63 : ℚ) / 2500) ^ k) * (2500 : ℚ) ^ L := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ((2563 : ℚ) / 2500) ^ W * (2500 : ℚ) ^ L := by rw [hbinom]

/-- Exponential beats any fixed-degree polynomial over `ℚ`. -/
lemma exists_two_pow_gt_const_mul_pow (C : ℚ) (B : ℕ) (hC : 0 ≤ C) :
    ∃ M0 : ℕ, ∀ M : ℕ, M0 ≤ M → C * (M : ℚ) ^ B < (2 : ℚ) ^ M := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, C < (2 : ℚ) ^ K := by
    obtain ⟨n, hn⟩ := exists_nat_gt C
    refine ⟨n, lt_of_lt_of_le hn ?_⟩
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  let T0 : ℕ := max (K + 1) (2 * B + 2)
  refine ⟨(2 * B + 2) * T0, fun M hM => ?_⟩
  let t : ℕ := M / (2 * B + 2)
  have ht_ge : T0 ≤ t := by
    dsimp [t]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hM)
  have ht_K : K + 1 ≤ t := le_trans (le_max_left _ _) ht_ge
  have ht_B : 2 * B + 2 ≤ t := le_trans (le_max_right _ _) ht_ge
  have h2t_gt : ∀ n : ℕ, 2 ≤ n → n + 1 < 2 ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      by_cases hk : 2 ≤ k
      · have h := ih hk
        have h1 : 1 < 2 ^ k := by
          have := Nat.lt_two_pow_self (n := k)
          omega
        rw [pow_succ]
        omega
      · have hk1 : k = 1 := by omega
        subst hk1; norm_num
  have h1 : t + 1 < 2 ^ t := h2t_gt t (by omega)
  have h2 : 2 * B + 2 ≤ 2 ^ t := le_trans ht_B (Nat.lt_two_pow_self.le)
  have hM_lt : M < (2 * B + 2) * (t + 1) := by
    have hdiv := Nat.div_add_mod M (2 * B + 2)
    have hmod := Nat.mod_lt M (by omega : 0 < 2 * B + 2)
    dsimp [t]
    nlinarith
  have hM_lt_pow : M < 2 ^ (2 * t) := by
    calc M < (2 * B + 2) * (t + 1) := hM_lt
      _ ≤ 2 ^ t * (t + 1) := Nat.mul_le_mul_right _ h2
      _ < 2 ^ t * 2 ^ t := Nat.mul_lt_mul_of_pos_left h1 (by positivity)
      _ = 2 ^ (2 * t) := by rw [← pow_add, two_mul]
  have hM_pow : (M : ℚ) ^ B ≤ ((2 : ℚ) ^ (2 * t)) ^ B := by
    apply pow_le_pow_left₀ (Nat.cast_nonneg M)
    exact_mod_cast hM_lt_pow.le
  have hC_lt : C < (2 : ℚ) ^ (2 * t) := by
    have hK_le : K ≤ 2 * t := by omega
    calc C < (2 : ℚ) ^ K := hK
      _ ≤ (2 : ℚ) ^ (2 * t) := pow_le_pow_right₀ (by norm_num) hK_le
  have hM_le_exp : (2 * B + 2) * t ≤ M := Nat.mul_div_le M (2 * B + 2)
  have hprod_le : (2 : ℚ) ^ (2 * t) * ((2 : ℚ) ^ (2 * t)) ^ B ≤ (2 : ℚ) ^ M := by
    rw [← pow_mul, ← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    have : 2 * t + 2 * t * B = (2 * B + 2) * t := by ring
    omega
  have hpow_pos : (0 : ℚ) < ((2 : ℚ) ^ (2 * t)) ^ B := by positivity
  calc C * (M : ℚ) ^ B
      ≤ C * ((2 : ℚ) ^ (2 * t)) ^ B := mul_le_mul_of_nonneg_left hM_pow hC
    _ < (2 : ℚ) ^ (2 * t) * ((2 : ℚ) ^ (2 * t)) ^ B := mul_lt_mul_of_pos_right hC_lt hpow_pos
    _ ≤ (2 : ℚ) ^ M := hprod_le

/-- Explicit rational parabolic-tent radial test function supported on `[L - 1000, L]`. -/
def tentG (L k : ℕ) : ℚ :=
  if L - 1000 ≤ k ∧ k ≤ L then
    ((1 : ℚ) / 50) ^ k * ((L + 1 - k : ℕ) : ℚ) * ((k + 1001 - L : ℕ) : ℚ)
  else 0

lemma tentG_nonneg (L k : ℕ) : 0 ≤ tentG L k := by
  unfold tentG
  split_ifs
  · positivity
  · norm_num

lemma tentG_zero_above (L k : ℕ) (hk : L + 1 ≤ k) : tentG L k = 0 := by
  unfold tentG
  rw [ite_eq_right_iff.mpr (fun h => by omega)]

lemma tentG_pos_at_L (L : ℕ) : 0 ≤ tentG L L ∧ tentG L L ≠ 0 := by
  refine ⟨tentG_nonneg L L, ?_⟩
  unfold tentG
  rw [ite_eq_left_iff.mpr (fun h => absurd (by omega) h)]
  have h1 : (L + 1 - L : ℕ) = 1 := by omega
  have h2 : (L + 1001 - L : ℕ) = 1001 := by omega
  rw [h1, h2]
  positivity

/-- Master parabolic-tent spectral recurrence for `Q = 64`, `alpha = 1 / 50`, `K = 1000`, `eps = 1`. -/
lemma tentG_rec (W L D : ℕ) (hL : 1001 ≤ L) (hLW : L ≤ W)
    (hA_bound : ∀ k : ℕ, L - 1000 ≤ k → k ≤ L →
      (1 : ℚ) + (126 : ℚ) / (50 * 1001) * ((W : ℚ) - (k : ℚ)) ≤
        (64 : ℚ) * (D : ℚ) - (63 : ℚ) * (W : ℚ) + (162 : ℚ) * (k : ℚ))
    (hB_bound : ∀ k : ℕ, L - 1000 ≤ k → k ≤ L →
      (1 : ℚ) + (126 : ℚ) / (50 * 1001) * ((W : ℚ) - (k : ℚ)) ≤
        (64 : ℚ) * (D : ℚ) - (63 : ℚ) * (W : ℚ) + (62 : ℚ) * (k : ℚ) +
        (126 : ℚ) / 50 * ((W : ℚ) - (k : ℚ))) :
    ∀ k : ℕ, k ≤ L →
      (1 : ℚ) * tentG L k ≤
        ((64 : ℚ) * (D : ℚ) - ((64 : ℚ) - 1) * (W : ℚ) + (k : ℚ) * ((64 : ℚ) - 2)) * tentG L k +
        (if k = 0 then 0 else (k : ℚ) * tentG L (k - 1)) +
        ((64 : ℚ) - 1) * ((W - k : ℕ) : ℚ) * tentG L (k + 1) := by
  intro k hkL
  by_cases hwin : L - 1000 ≤ k ∧ k ≤ L
  · rcases hwin with ⟨hk_lo, hk_hi⟩
    have hk0 : k ≠ 0 := by omega
    simp only [hk0, ↓reduceIte]
    set u := L - k with hu_def
    have hu_le : u ≤ 1000 := by omega
    have hPw : ((L + 1 - k : ℕ) : ℚ) * ((k + 1001 - L : ℕ) : ℚ) =
        ((u : ℚ) + 1) * ((1001 : ℚ) - (u : ℚ)) := by
      have h1 : (L + 1 - k : ℕ) = u + 1 := by omega
      have h2 : (k + 1001 - L : ℕ) = 1001 - u := by omega
      rw [h1, h2]
      push_cast [show u ≤ 1001 by omega]
      ring
    have hgk : tentG L k = ((1 : ℚ) / 50) ^ k * (((u : ℚ) + 1) * ((1001 : ℚ) - (u : ℚ))) := by
      unfold tentG
      rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hk_lo, hk_hi⟩ h), mul_assoc, hPw]
    have hgm1 : tentG L (k - 1) =
        ((1 : ℚ) / 50) ^ (k - 1) * (((u : ℚ) + 2) * ((1000 : ℚ) - (u : ℚ))) := by
      unfold tentG
      by_cases huL : u = 1000
      · rw [ite_eq_right_iff.mpr (fun h => by omega), huL]
        push_cast; ring
      · rw [ite_eq_left_iff.mpr (fun h => absurd (by omega) h)]
        have h1 : (L + 1 - (k - 1) : ℕ) = u + 2 := by omega
        have h2 : (k - 1 + 1001 - L : ℕ) = 1000 - u := by omega
        rw [mul_assoc, h1, h2]
        push_cast [hu_le]; ring
    have hgp1 : tentG L (k + 1) =
        ((1 : ℚ) / 50) ^ (k + 1) * ((u : ℚ) * ((1002 : ℚ) - (u : ℚ))) := by
      unfold tentG
      by_cases hu0 : u = 0
      · rw [ite_eq_right_iff.mpr (fun h => by omega), hu0]
        push_cast; ring
      · rw [ite_eq_left_iff.mpr (fun h => absurd (by omega) h)]
        have h1 : (L + 1 - (k + 1) : ℕ) = u := by omega
        have h2 : (k + 1 + 1001 - L : ℕ) = 1002 - u := by omega
        rw [mul_assoc, h1, h2]
        push_cast [show u ≤ 1002 by omega]; ring
    rw [hgk, hgm1, hgp1]
    have hpow_m1 : ((1 : ℚ) / 50) ^ (k - 1) = ((1 : ℚ) / 50) ^ k * 50 := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_rhs => rw [hk1, pow_succ]
      ring
    have hpow_p1 : ((1 : ℚ) / 50) ^ (k + 1) = ((1 : ℚ) / 50) ^ k * ((1 : ℚ) / 50) := by
      rw [pow_succ]
    rw [hpow_m1, hpow_p1]
    have hαpos : (0 : ℚ) < ((1 : ℚ) / 50) ^ k := by positivity
    have hkW : k ≤ W := le_trans hk_hi hLW
    rw [Nat.cast_sub hkW]
    set P : ℚ := ((u : ℚ) + 1) * ((1001 : ℚ) - (u : ℚ))
    set Δ : ℚ := (999 : ℚ) - 2 * (u : ℚ)
    have hu_q_nn : (0 : ℚ) ≤ (u : ℚ) := Nat.cast_nonneg u
    have hu_q_le : (u : ℚ) ≤ 1000 := by exact_mod_cast hu_le
    have hP_ge : (1001 : ℚ) ≤ P := by
      have h1 : (0 : ℚ) ≤ (u : ℚ) * (1000 - (u : ℚ)) := mul_nonneg hu_q_nn (by linarith)
      have h2 : P = 1001 + (u : ℚ) * (1000 - (u : ℚ)) := by dsimp [P]; ring
      linarith
    have hΔ_le_P : Δ ≤ P := by
      have h3 : (0 : ℚ) ≤ (u : ℚ) * (1002 - (u : ℚ)) := mul_nonneg hu_q_nn (by linarith)
      have h4 : P - Δ = 2 + (u : ℚ) * (1002 - (u : ℚ)) := by dsimp [P, Δ]; ring
      linarith
    have hnegΔ_le_P : -Δ ≤ P := by
      have h1 : (0 : ℚ) ≤ (1000 - (u : ℚ)) * ((u : ℚ) + 2) :=
        mul_nonneg (by linarith) (by linarith)
      have h2 : P + Δ = (1000 - (u : ℚ)) * ((u : ℚ) + 2) := by dsimp [P, Δ]; ring
      linarith
    have hPm1 : ((u : ℚ) + 2) * ((1000 : ℚ) - (u : ℚ)) = P + Δ := by dsimp [P, Δ]; ring
    have hPp1 : (u : ℚ) * ((1002 : ℚ) - (u : ℚ)) = P - Δ - 2 := by dsimp [P, Δ]; ring
    rw [hPm1, hPp1]
    set A : ℚ := 50 * (k : ℚ)
    set B : ℚ := (63 : ℚ) / 50 * ((W : ℚ) - (k : ℚ))
    set C : ℚ := (64 : ℚ) * (D : ℚ) - (63 : ℚ) * (W : ℚ) + (62 : ℚ) * (k : ℚ)
    have hA_lo : (1 : ℚ) + 2 * B / 1001 ≤ 2 * A + C := by
      have h := hA_bound k hk_lo hk_hi
      dsimp [A, B, C]; linarith
    have hB_lo : (1 : ℚ) + 2 * B / 1001 ≤ 2 * B + C := by
      have h := hB_bound k hk_lo hk_hi
      dsimp [A, B, C]; linarith
    have hB_nn : 0 ≤ B := by
      have : (k : ℚ) ≤ (W : ℚ) := by exact_mod_cast hkW
      dsimp [B]; linarith
    have h2B_le : 2 * B ≤ (2 * B / 1001) * P := by
      have := mul_le_mul_of_nonneg_left hP_ge (by linarith : (0 : ℚ) ≤ 2 * B / 1001)
      linarith
    have hP_pos : 0 ≤ P := by linarith
    have hstep : ((1 : ℚ) + 2 * B / 1001) * P ≤ (A + B + C) * P + (A - B) * Δ := by
      by_cases hAB : 0 ≤ A - B
      · have h1 : -(A - B) * P ≤ (A - B) * Δ := by
          have := mul_le_mul_of_nonneg_left hnegΔ_le_P hAB
          linarith
        have h2 : ((1 : ℚ) + 2 * B / 1001) * P ≤ (2 * B + C) * P :=
          mul_le_mul_of_nonneg_right hB_lo hP_pos
        linarith
      · have hBA : 0 ≤ B - A := by linarith
        have h1 : -(B - A) * P ≤ (A - B) * Δ := by
          have := mul_le_mul_of_nonneg_left hΔ_le_P hBA
          linarith
        have h2 : ((1 : ℚ) + 2 * B / 1001) * P ≤ (2 * A + C) * P :=
          mul_le_mul_of_nonneg_right hA_lo hP_pos
        linarith
    have hmain : (1 : ℚ) * P ≤ C * P + A * (P + Δ) + B * (P - Δ - 2) := by
      have hrew : C * P + A * (P + Δ) + B * (P - Δ - 2) =
          (A + B + C) * P + (A - B) * Δ - 2 * B := by ring
      rw [hrew]
      linarith
    have hscale := mul_le_mul_of_nonneg_left hmain hαpos.le
    calc (1 : ℚ) * (((1 : ℚ) / 50) ^ k * P)
        = ((1 : ℚ) / 50) ^ k * ((1 : ℚ) * P) := by ring
      _ ≤ ((1 : ℚ) / 50) ^ k * (C * P + A * (P + Δ) + B * (P - Δ - 2)) := hscale
      _ = ((64 : ℚ) * (D : ℚ) - ((64 : ℚ) - 1) * (W : ℚ) + (k : ℚ) * ((64 : ℚ) - 2)) *
            (((1 : ℚ) / 50) ^ k * P) +
          (k : ℚ) * (((1 : ℚ) / 50) ^ k * 50 * (P + Δ)) +
          ((64 : ℚ) - 1) * ((W : ℚ) - (k : ℚ)) *
            (((1 : ℚ) / 50) ^ k * ((1 : ℚ) / 50) * (P - Δ - 2)) := by
            dsimp [A, B, C]; ring
  · have hzero : tentG L k = 0 := by
      unfold tentG
      rw [ite_eq_right_iff.mpr (fun h => absurd h hwin)]
    rw [hzero, mul_zero, mul_zero, zero_add]
    have h1 : 0 ≤ (if k = 0 then (0 : ℚ) else (k : ℚ) * tentG L (k - 1)) := by
      split_ifs
      · norm_num
      · exact mul_nonneg (Nat.cast_nonneg k) (tentG_nonneg L (k - 1))
    have h2 : 0 ≤ ((64 : ℚ) - 1) * ((W - k : ℕ) : ℚ) * tentG L (k + 1) :=
      mul_nonneg (by positivity) (tentG_nonneg L (k + 1))
    linarith

/-- Zero-pad a code of length `R` to length `R' = max R W`, preserving cardinality and Hamming distance. -/
lemma pad_code {F : Type} [Zero F] [DecidableEq F] {R W D : ℕ}
    (C : Finset (Fin R → F))
    (hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → D ≤ hammingDist x y) :
    ∃ C' : Finset (Fin (max R W) → F),
      C'.card = C.card ∧
      ∀ x ∈ C', ∀ y ∈ C', x ≠ y → D ≤ hammingDist x y := by
  let pad : (Fin R → F) → (Fin (max R W) → F) :=
    fun x i => if h : i.val < R then x ⟨i.val, h⟩ else 0
  have hpad_inj : Function.Injective pad := by
    intro x y hxy
    funext i
    have h := congr_fun hxy ⟨i.val, lt_of_lt_of_le i.isLt (le_max_left R W)⟩
    simpa [pad, i.isLt] using h
  refine ⟨C.image pad, Finset.card_image_of_injective C hpad_inj, ?_⟩
  intro x' hx' y' hy' hne'
  rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
  rcases Finset.mem_image.mp hy' with ⟨y, hy, rfl⟩
  have hne : x ≠ y := fun h => hne' (congrArg pad h)
  have hD := hdist x hx y hy hne
  have hle : hammingDist x y ≤ hammingDist (pad x) (pad y) := by
    unfold hammingDist
    refine Finset.card_le_card_of_injOn
      (fun i : Fin R => (⟨i.val, lt_of_lt_of_le i.isLt (le_max_left R W)⟩ : Fin (max R W)))
      ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      simpa [pad, i.isLt] using hi
    · intro i _ j _ hij
      exact Fin.ext (by simpa using congrArg Fin.val hij)
  exact le_trans hD hle

/-- Master GF(64) code-size impossibility for 3T (`D = M`, `77 * M ≤ 38 * R`). -/
lemma gf64_code_3T {F : Type} [Fintype F] [DecidableEq F] [Zero F]
    (hF : Fintype.card F = 64) :
    ∃ M0 : ℕ, ∀ (M R : ℕ), M0 ≤ M →
      ∀ (C : Finset (Fin R → F)),
        C.card = 64 ^ M →
        (∀ x ∈ C, ∀ y ∈ C, x ≠ y → M ≤ hammingDist x y) →
        77 * M ≤ 38 * R := by
  obtain ⟨M1, hM1⟩ := exists_two_pow_gt_const_mul_pow ((64 : ℚ) ^ 209 * (64 : ℚ) ^ 228) 228 (by positivity)
  refine ⟨max M1 100000000, fun M R hM C hcard hdist => ?_⟩
  have hM_M1 : M1 ≤ M := le_trans (le_max_left _ _) hM
  have hM_big : 100000000 ≤ M := le_trans (le_max_right _ _) hM
  by_contra hlt
  push Not at hlt
  let W : ℕ := 13 * M / 12
  let L : ℕ := M / 38
  let R' : ℕ := max R W
  have hWR' : W ≤ R' := le_max_right R W
  have hLW : L ≤ W := by dsimp [W, L]; omega
  have hL_ge : 1001 ≤ L := by dsimp [L]; omega
  have hR'_lt : 38 * R' < 77 * M := by
    dsimp [R', W]
    rcases le_total R (13 * M / 12) with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; exact hlt
  obtain ⟨C', hC'_card, hC'_dist⟩ := pad_code (W := W) C hdist
  have hC'_size : C'.card = 64 ^ M := hC'_card.trans hcard
  have hQ2 : 2 ≤ Fintype.card F := by omega
  have hW_hi_q : 12 * (W : ℚ) ≤ 13 * (M : ℚ) := by
    have : 12 * W ≤ 13 * M := Nat.mul_div_le (13 * M) 12
    exact_mod_cast this
  have hM_q : (100000000 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM_big
  have hrec := tentG_rec W L M hL_ge hLW
    (fun k hk_lo _ => by
      have hk_lo_q : (M : ℚ) ≤ 38 * (k : ℚ) + 38 * 1001 := by
        exact_mod_cast div_sub_le_mul M k 38 1000 (by omega) hk_lo
      linarith)
    (fun k hk_lo _ => by
      have hk_lo_q : (M : ℚ) ≤ 38 * (k : ℚ) + 38 * 1001 := by
        exact_mod_cast div_sub_le_mul M k 38 1000 (by omega) hk_lo
      linarith)
  have hmrrw := PuncturedMRRW1.punctured_mrrw1 F hQ2 R' W L M hWR' hLW C' hC'_dist
    (tentG L) 1 (tentG_nonneg L) (tentG_zero_above L) ⟨L, le_rfl, tentG_pos_at_L L⟩
    (by norm_num) (by norm_num) (by
      intro k hk
      rw [hF]
      exact hrec k hk)
  dsimp only at hmrrw
  rw [hF, hC'_size, mul_one] at hmrrw
  have hvol := vol64_chernoff W L hLW
  have h64M : ((64 ^ M : ℕ) : ℚ) = (64 : ℚ) ^ M := by push_cast; rfl
  have hstep1 : (64 : ℚ) ^ M ≤
      (64 : ℚ) ^ (R' - W) * (64 : ℚ) * (M : ℚ) *
        (((2563 : ℚ) / 2500) ^ W * (2500 : ℚ) ^ L) := by
    calc (64 : ℚ) ^ M
        = ((64 ^ M : ℕ) : ℚ) := h64M.symm
      _ ≤ (64 : ℚ) ^ (R' - W) * (64 : ℚ) * (M : ℚ) *
            ∑ k ∈ Finset.range (L + 1), (Nat.choose W k : ℚ) * ((63 : ℕ) : ℚ) ^ k := by
          simpa using hmrrw
      _ ≤ (64 : ℚ) ^ (R' - W) * (64 : ℚ) * (M : ℚ) *
            (((2563 : ℚ) / 2500) ^ W * (2500 : ℚ) ^ L) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          simpa using hvol
  have hpow228 : ((64 : ℚ) ^ M) ^ 228 ≤
      ((64 : ℚ) ^ (R' - W) * (64 : ℚ) * (M : ℚ) *
        (((2563 : ℚ) / 2500) ^ W * (2500 : ℚ) ^ L)) ^ 228 :=
    pow_le_pow_left₀ (by positivity) hstep1 228
  have h228W : 228 * W ≤ 247 * M := by dsimp [W]; omega
  have h228L : 228 * L ≤ 6 * M := by dsimp [L]; omega
  have hvol228 : (((2563 : ℚ) / 2500) ^ W * (2500 : ℚ) ^ L) ^ 228 ≤
      (((2563 : ℚ) / 2500) ^ 247 * (2500 : ℚ) ^ 6) ^ M := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_pow, ← pow_mul, ← pow_mul]
    rw [mul_comm W 228, mul_comm L 228]
    exact mul_le_mul
      (pow_le_pow_right₀ (by norm_num) h228W)
      (pow_le_pow_right₀ (by norm_num) h228L)
      (by positivity) (by positivity)
  have hvol_bound : (((2563 : ℚ) / 2500) ^ W * (2500 : ℚ) ^ L) ^ 228 ≤
      (64 : ℚ) ^ (13 * M) / (2 : ℚ) ^ M := by
    calc (((2563 : ℚ) / 2500) ^ W * (2500 : ℚ) ^ L) ^ 228
        ≤ (((2563 : ℚ) / 2500) ^ 247 * (2500 : ℚ) ^ 6) ^ M := hvol228
      _ ≤ ((64 : ℚ) ^ 13 / 2) ^ M := pow_le_pow_left₀ (by positivity) base_pow_247 M
      _ = (64 : ℚ) ^ (13 * M) / (2 : ℚ) ^ M := by rw [div_pow, ← pow_mul]
  have hexp_nat : 228 * (R' - W) + 13 * M ≤ 228 * M + 209 := by
    have hW_lo : 13 * M - 11 ≤ 12 * W := by dsimp [W]; omega
    omega
  have h64_bound : (64 : ℚ) ^ (228 * (R' - W)) * (64 : ℚ) ^ (13 * M) ≤
      (64 : ℚ) ^ (228 * M) * (64 : ℚ) ^ 209 := by
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hexp_nat
  have hcomb : (64 : ℚ) ^ (228 * M) * (2 : ℚ) ^ M ≤
      (64 : ℚ) ^ (228 * M) * ((64 : ℚ) ^ 209 * (64 : ℚ) ^ 228 * (M : ℚ) ^ 228) := by
    have h1 : (64 : ℚ) ^ (228 * M) ≤
        (64 : ℚ) ^ (228 * (R' - W)) * ((64 : ℚ) ^ 228 * (M : ℚ) ^ 228) *
          ((64 : ℚ) ^ (13 * M) / (2 : ℚ) ^ M) := by
      calc (64 : ℚ) ^ (228 * M)
          = ((64 : ℚ) ^ M) ^ 228 := by rw [← pow_mul, mul_comm]
        _ ≤ ((64 : ℚ) ^ (R' - W) * (64 : ℚ) * (M : ℚ) *
              (((2563 : ℚ) / 2500) ^ W * (2500 : ℚ) ^ L)) ^ 228 := hpow228
        _ = (64 : ℚ) ^ (228 * (R' - W)) * ((64 : ℚ) ^ 228 * (M : ℚ) ^ 228) *
              (((2563 : ℚ) / 2500) ^ W * (2500 : ℚ) ^ L) ^ 228 := by
            rw [mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm (R' - W) 228]; ring
        _ ≤ (64 : ℚ) ^ (228 * (R' - W)) * ((64 : ℚ) ^ 228 * (M : ℚ) ^ 228) *
              ((64 : ℚ) ^ (13 * M) / (2 : ℚ) ^ M) :=
            mul_le_mul_of_nonneg_left hvol_bound (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ M)
    have h2ne : (2 : ℚ) ^ M ≠ 0 := by positivity
    have hrew : (64 : ℚ) ^ (228 * (R' - W)) * ((64 : ℚ) ^ 228 * (M : ℚ) ^ 228) *
        ((64 : ℚ) ^ (13 * M) / (2 : ℚ) ^ M) * (2 : ℚ) ^ M =
        ((64 : ℚ) ^ (228 * (R' - W)) * (64 : ℚ) ^ (13 * M)) *
          ((64 : ℚ) ^ 228 * (M : ℚ) ^ 228) := by
      field_simp [h2ne]
    rw [hrew] at h2
    calc (64 : ℚ) ^ (228 * M) * (2 : ℚ) ^ M
        ≤ ((64 : ℚ) ^ (228 * (R' - W)) * (64 : ℚ) ^ (13 * M)) *
            ((64 : ℚ) ^ 228 * (M : ℚ) ^ 228) := h2
      _ ≤ ((64 : ℚ) ^ (228 * M) * (64 : ℚ) ^ 209) *
            ((64 : ℚ) ^ 228 * (M : ℚ) ^ 228) :=
          mul_le_mul_of_nonneg_right h64_bound (by positivity)
      _ = (64 : ℚ) ^ (228 * M) * ((64 : ℚ) ^ 209 * (64 : ℚ) ^ 228 * (M : ℚ) ^ 228) := by ring
  have h2le : (2 : ℚ) ^ M ≤ (64 : ℚ) ^ 209 * (64 : ℚ) ^ 228 * (M : ℚ) ^ 228 :=
    le_of_mul_le_mul_left hcomb (by positivity)
  have hcontr := hM1 M hM_M1
  linarith

/-- Master GF(64) code-size impossibility for 4T (`D = 77 * M / 38`, `117 * M ≤ 38 * R`). -/
lemma gf64_code_4T {F : Type} [Fintype F] [DecidableEq F] [Zero F]
    (hF : Fintype.card F = 64) :
    ∃ M0 : ℕ, ∀ (M R : ℕ), M0 ≤ M →
      ∀ (C : Finset (Fin R → F)),
        C.card = 64 ^ M →
        (∀ x ∈ C, ∀ y ∈ C, x ≠ y → 77 * M / 38 ≤ hammingDist x y) →
        117 * M ≤ 38 * R := by
  obtain ⟨M1, hM1⟩ := exists_two_pow_gt_const_mul_pow ((64 : ℚ) ^ 112 * (192 : ℚ) ^ 114) 114 (by positivity)
  refine ⟨max M1 100000000, fun M R hM C hcard hdist => ?_⟩
  have hM_M1 : M1 ≤ M := le_trans (le_max_left _ _) hM
  have hM_big : 100000000 ≤ M := le_trans (le_max_right _ _) hM
  by_contra hlt
  push Not at hlt
  let D : ℕ := 77 * M / 38
  let W : ℕ := 125 * M / 57
  let L : ℕ := M / 19
  let R' : ℕ := max R W
  have hWR' : W ≤ R' := le_max_right R W
  have hLW : L ≤ W := by dsimp [W, L]; omega
  have hL_ge : 1001 ≤ L := by dsimp [L]; omega
  have hR'_lt : 38 * R' < 117 * M := by
    dsimp [R', W]
    rcases le_total R (125 * M / 57) with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; exact hlt
  obtain ⟨C', hC'_card, hC'_dist⟩ := pad_code (W := W) C hdist
  have hC'_size : C'.card = 64 ^ M := hC'_card.trans hcard
  have hQ2 : 2 ≤ Fintype.card F := by omega
  have hW_hi_q : 57 * (W : ℚ) ≤ 125 * (M : ℚ) := by
    have : 57 * W ≤ 125 * M := Nat.mul_div_le (125 * M) 57
    exact_mod_cast this
  have hD_lo_q : 77 * (M : ℚ) ≤ 38 * (D : ℚ) + 38 := by
    have : 77 * M ≤ 38 * D + 38 := mul_div_lower 77 M 38 (by omega)
    exact_mod_cast this
  have hM_q : (100000000 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM_big
  have hrec := tentG_rec W L D hL_ge hLW
    (fun k hk_lo _ => by
      have hk_lo_q : (M : ℚ) ≤ 19 * (k : ℚ) + 19 * 1001 := by
        exact_mod_cast div_sub_le_mul M k 19 1000 (by omega) hk_lo
      linarith)
    (fun k hk_lo _ => by
      have hk_lo_q : (M : ℚ) ≤ 19 * (k : ℚ) + 19 * 1001 := by
        exact_mod_cast div_sub_le_mul M k 19 1000 (by omega) hk_lo
      linarith)
  have hmrrw := PuncturedMRRW1.punctured_mrrw1 F hQ2 R' W L D hWR' hLW C' hC'_dist
    (tentG L) 1 (tentG_nonneg L) (tentG_zero_above L) ⟨L, le_rfl, tentG_pos_at_L L⟩
    (by norm_num) (by norm_num) (by
      intro k hk
      rw [hF]
      exact hrec k hk)
  dsimp only at hmrrw
  rw [hF, hC'_size, mul_one] at hmrrw
  have hvol := vol64_chernoff W L hLW
  have hD_le : (D : ℚ) ≤ 3 * (M : ℚ) := by
    have : D ≤ 3 * M := by dsimp [D]; omega
    exact_mod_cast this
  have h64M : ((64 ^ M : ℕ) : ℚ) = (64 : ℚ) ^ M := by push_cast; rfl
  have hstep1 : (64 : ℚ) ^ M ≤
      (64 : ℚ) ^ (R' - W) * (192 : ℚ) * (M : ℚ) *
        (((2563 : ℚ) / 2500) ^ W * (2500 : ℚ) ^ L) := by
    calc (64 : ℚ) ^ M
        = ((64 ^ M : ℕ) : ℚ) := h64M.symm
      _ ≤ (64 : ℚ) ^ (R' - W) * (64 : ℚ) * (D : ℚ) *
            ∑ k ∈ Finset.range (L + 1), (Nat.choose W k : ℚ) * ((63 : ℕ) : ℚ) ^ k := by
          simpa using hmrrw
      _ ≤ (64 : ℚ) ^ (R' - W) * (64 : ℚ) * (3 * (M : ℚ)) *
            (((2563 : ℚ) / 2500) ^ W * (2500 : ℚ) ^ L) := by
          have h1 : (64 : ℚ) ^ (R' - W) * (64 : ℚ) * (D : ℚ) ≤
              (64 : ℚ) ^ (R' - W) * (64 : ℚ) * (3 * (M : ℚ)) :=
            mul_le_mul_of_nonneg_left hD_le (by positivity)
          exact mul_le_mul h1 (by simpa using hvol) (by positivity) (by positivity)
      _ = (64 : ℚ) ^ (R' - W) * (192 : ℚ) * (M : ℚ) *
            (((2563 : ℚ) / 2500) ^ W * (2500 : ℚ) ^ L) := by ring
  have hpow114 : ((64 : ℚ) ^ M) ^ 114 ≤
      ((64 : ℚ) ^ (R' - W) * (192 : ℚ) * (M : ℚ) *
        (((2563 : ℚ) / 2500) ^ W * (2500 : ℚ) ^ L)) ^ 114 :=
    pow_le_pow_left₀ (by positivity) hstep1 114
  have h114W : 114 * W ≤ 250 * M := by dsimp [W]; omega
  have h114L : 114 * L ≤ 6 * M := by dsimp [L]; omega
  have hvol114 : (((2563 : ℚ) / 2500) ^ W * (2500 : ℚ) ^ L) ^ 114 ≤
      (((2563 : ℚ) / 2500) ^ 250 * (2500 : ℚ) ^ 6) ^ M := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_pow, ← pow_mul, ← pow_mul]
    rw [mul_comm W 114, mul_comm L 114]
    exact mul_le_mul
      (pow_le_pow_right₀ (by norm_num) h114W)
      (pow_le_pow_right₀ (by norm_num) h114L)
      (by positivity) (by positivity)
  have hvol_bound : (((2563 : ℚ) / 2500) ^ W * (2500 : ℚ) ^ L) ^ 114 ≤
      (64 : ℚ) ^ (13 * M) / (2 : ℚ) ^ M := by
    calc (((2563 : ℚ) / 2500) ^ W * (2500 : ℚ) ^ L) ^ 114
        ≤ (((2563 : ℚ) / 2500) ^ 250 * (2500 : ℚ) ^ 6) ^ M := hvol114
      _ ≤ ((64 : ℚ) ^ 13 / 2) ^ M := pow_le_pow_left₀ (by positivity) base_pow_250 M
      _ = (64 : ℚ) ^ (13 * M) / (2 : ℚ) ^ M := by rw [div_pow, ← pow_mul]
  have hexp_nat : 114 * (R' - W) + 13 * M ≤ 114 * M + 112 := by
    have hW_lo : 125 * M - 56 ≤ 57 * W := by dsimp [W]; omega
    omega
  have h64_bound : (64 : ℚ) ^ (114 * (R' - W)) * (64 : ℚ) ^ (13 * M) ≤
      (64 : ℚ) ^ (114 * M) * (64 : ℚ) ^ 112 := by
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hexp_nat
  have hcomb : (64 : ℚ) ^ (114 * M) * (2 : ℚ) ^ M ≤
      (64 : ℚ) ^ (114 * M) * ((64 : ℚ) ^ 112 * (192 : ℚ) ^ 114 * (M : ℚ) ^ 114) := by
    have h1 : (64 : ℚ) ^ (114 * M) ≤
        (64 : ℚ) ^ (114 * (R' - W)) * ((192 : ℚ) ^ 114 * (M : ℚ) ^ 114) *
          ((64 : ℚ) ^ (13 * M) / (2 : ℚ) ^ M) := by
      calc (64 : ℚ) ^ (114 * M)
          = ((64 : ℚ) ^ M) ^ 114 := by rw [← pow_mul, mul_comm]
        _ ≤ ((64 : ℚ) ^ (R' - W) * (192 : ℚ) * (M : ℚ) *
              (((2563 : ℚ) / 2500) ^ W * (2500 : ℚ) ^ L)) ^ 114 := hpow114
        _ = (64 : ℚ) ^ (114 * (R' - W)) * ((192 : ℚ) ^ 114 * (M : ℚ) ^ 114) *
              (((2563 : ℚ) / 2500) ^ W * (2500 : ℚ) ^ L) ^ 114 := by
            rw [mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm (R' - W) 114]; ring
        _ ≤ (64 : ℚ) ^ (114 * (R' - W)) * ((192 : ℚ) ^ 114 * (M : ℚ) ^ 114) *
              ((64 : ℚ) ^ (13 * M) / (2 : ℚ) ^ M) :=
            mul_le_mul_of_nonneg_left hvol_bound (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ M)
    have h2ne : (2 : ℚ) ^ M ≠ 0 := by positivity
    have hrew : (64 : ℚ) ^ (114 * (R' - W)) * ((192 : ℚ) ^ 114 * (M : ℚ) ^ 114) *
        ((64 : ℚ) ^ (13 * M) / (2 : ℚ) ^ M) * (2 : ℚ) ^ M =
        ((64 : ℚ) ^ (114 * (R' - W)) * (64 : ℚ) ^ (13 * M)) *
          ((192 : ℚ) ^ 114 * (M : ℚ) ^ 114) := by
      field_simp [h2ne]
    rw [hrew] at h2
    calc (64 : ℚ) ^ (114 * M) * (2 : ℚ) ^ M
        ≤ ((64 : ℚ) ^ (114 * (R' - W)) * (64 : ℚ) ^ (13 * M)) *
            ((192 : ℚ) ^ 114 * (M : ℚ) ^ 114) := h2
      _ ≤ ((64 : ℚ) ^ (114 * M) * (64 : ℚ) ^ 112) *
            ((192 : ℚ) ^ 114 * (M : ℚ) ^ 114) :=
          mul_le_mul_of_nonneg_right h64_bound (by positivity)
      _ = (64 : ℚ) ^ (114 * M) * ((64 : ℚ) ^ 112 * (192 : ℚ) ^ 114 * (M : ℚ) ^ 114) := by ring
  have h2le : (2 : ℚ) ^ M ≤ (64 : ℚ) ^ 112 * (192 : ℚ) ^ 114 * (M : ℚ) ^ 114 :=
    le_of_mul_le_mul_left hcomb (by positivity)
  have hcontr := hM1 M hM_M1
  linarith

/-- Bilinear zero-divisor-free multiplication gives a linear `[R, M, ≥ M]` code via `Af 0`. -/
lemma bilinear_to_min_weight
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {M R : ℕ}
    (mul : (Fin 2 → Fin M → F) → (Fin M → F))
    (hmul : ∀ x : Fin 2 → Fin M → F,
      (∀ a : Fin 2, ∃ i : Fin M, x a i ≠ 0) → ∃ o : Fin M, mul x o ≠ 0)
    (Af : Fin 2 → Fin R → Fin M → F) (Cf : Fin R → Fin M → F)
    (hdecomp : ∀ x o, Finset.sum (Finset.univ : Finset (Fin R)) (fun l =>
      (Finset.prod (Finset.univ : Finset (Fin 2)) (fun a =>
        Finset.sum (Finset.univ : Finset (Fin M)) (fun i => Af a l i * x a i))) * Cf l o) = mul x o)
    (u : Fin M → F) (hu : ∃ i : Fin M, u i ≠ 0) :
    M ≤ (Finset.univ.filter (fun l : Fin R => (∑ i : Fin M, Af 0 l i * u i) ≠ 0)).card := by
  let S : Finset (Fin R) :=
    Finset.univ.filter (fun l : Fin R => (∑ i : Fin M, Af 0 l i * u i) ≠ 0)
  let Φ : (Fin M → F) → (S → F) := fun v l => ∑ i : Fin M, Af 1 l.1 i * v i
  have hΦ_inj : Function.Injective Φ := by
    intro v1 v2 h12
    by_contra hne
    let w : Fin M → F := fun i => v1 i - v2 i
    have hw : ∃ i : Fin M, w i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      funext i
      exact sub_eq_zero.mp (hall i)
    let x : Fin 2 → Fin M → F := fun a => if a = 0 then u else w
    have hx : ∀ a : Fin 2, ∃ i : Fin M, x a i ≠ 0 := by
      intro a
      fin_cases a
      · simpa [x] using hu
      · simpa [x] using hw
    obtain ⟨o, ho⟩ := hmul x hx
    apply ho
    rw [← hdecomp x o]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hl : l ∈ S
    · have h1 : Φ v1 ⟨l, hl⟩ = Φ v2 ⟨l, hl⟩ := congr_fun h12 ⟨l, hl⟩
      have hw0 : ∑ i : Fin M, Af 1 l i * w i = 0 := by
        dsimp [w]
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        exact sub_eq_zero.mpr h1
      have hprod0 : (∏ a : Fin 2, ∑ i : Fin M, Af a l i * x a i) = 0 := by
        rw [Fin.prod_univ_two]
        simp [x, hw0]
      simp [hprod0]
    · have hu0 : ∑ i : Fin M, Af 0 l i * u i = 0 := by
        by_contra hne0
        exact hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hne0⟩)
      have hprod0 : (∏ a : Fin 2, ∑ i : Fin M, Af a l i * x a i) = 0 := by
        rw [Fin.prod_univ_two]
        simp [x, hu0]
      simp [hprod0]
  have hcard := Fintype.card_le_of_injective Φ hΦ_inj
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at hcard
  have hQ2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  by_contra hlt
  push Not at hlt
  have hstrict : Fintype.card F ^ S.card < Fintype.card F ^ M :=
    Nat.pow_lt_pow_right (by omega) hlt
  omega

/-- Trilinear zero-divisor-free multiplication restricted to `Af 2 · u ≠ 0` gives a bilinear
    multiplication of rank `|supp(Af 2 · u)|`. -/
lemma trilinear_restrict_bilinear
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {M R num den : ℕ}
    (h3T : ∀ (R' : ℕ) (mul' : (Fin 2 → Fin M → F) → (Fin M → F)),
      (∀ x : Fin 2 → Fin M → F, (∀ a : Fin 2, ∃ i : Fin M, x a i ≠ 0) → ∃ o : Fin M, mul' x o ≠ 0) →
      ∀ (Af' : Fin 2 → Fin R' → Fin M → F) (Cf' : Fin R' → Fin M → F),
        (∀ x o, Finset.sum (Finset.univ : Finset (Fin R')) (fun l =>
          (Finset.prod (Finset.univ : Finset (Fin 2)) (fun a =>
            Finset.sum (Finset.univ : Finset (Fin M)) (fun i => Af' a l i * x a i))) * Cf' l o) = mul' x o) →
        num * M ≤ den * R')
    (mul : (Fin 3 → Fin M → F) → (Fin M → F))
    (hmul : ∀ x : Fin 3 → Fin M → F,
      (∀ a : Fin 3, ∃ i : Fin M, x a i ≠ 0) → ∃ o : Fin M, mul x o ≠ 0)
    (Af : Fin 3 → Fin R → Fin M → F) (Cf : Fin R → Fin M → F)
    (hdecomp : ∀ x o, Finset.sum (Finset.univ : Finset (Fin R)) (fun l =>
      (Finset.prod (Finset.univ : Finset (Fin 3)) (fun a =>
        Finset.sum (Finset.univ : Finset (Fin M)) (fun i => Af a l i * x a i))) * Cf l o) = mul x o)
    (u : Fin M → F) (hu : ∃ i : Fin M, u i ≠ 0) :
    num * M ≤ den * (Finset.univ.filter (fun l : Fin R => (∑ i : Fin M, Af 2 l i * u i) ≠ 0)).card := by
  let S : Finset (Fin R) :=
    Finset.univ.filter (fun l : Fin R => (∑ i : Fin M, Af 2 l i * u i) ≠ 0)
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let lift : (Fin 2 → Fin M → F) → (Fin 3 → Fin M → F) :=
    fun x a => if a = 0 then x 0 else if a = 1 then x 1 else u
  let mul' : (Fin 2 → Fin M → F) → (Fin M → F) := fun x => mul (lift x)
  have hmul' : ∀ x : Fin 2 → Fin M → F,
      (∀ a : Fin 2, ∃ i : Fin M, x a i ≠ 0) → ∃ o : Fin M, mul' x o ≠ 0 := by
    intro x hx
    apply hmul (lift x)
    intro a
    fin_cases a
    · simpa [lift] using hx 0
    · simpa [lift] using hx 1
    · simpa [lift] using hu
  let Af' : Fin 2 → Fin S.card → Fin M → F :=
    fun a k i => Af (if a = 0 then 0 else 1) (e k).1 i
  let Cf' : Fin S.card → Fin M → F :=
    fun k o => (∑ i : Fin M, Af 2 (e k).1 i * u i) * Cf (e k).1 o
  have hdecomp' : ∀ x o, Finset.sum (Finset.univ : Finset (Fin S.card)) (fun k =>
      (Finset.prod (Finset.univ : Finset (Fin 2)) (fun a =>
        Finset.sum (Finset.univ : Finset (Fin M)) (fun i => Af' a k i * x a i))) * Cf' k o) = mul' x o := by
    intro x o
    rw [show mul' x o = mul (lift x) o from rfl, ← hdecomp (lift x) o]
    have hsplit : ∀ l : Fin R,
        (∏ a : Fin 3, ∑ i : Fin M, Af a l i * lift x a i) * Cf l o =
        (∏ a : Fin 2, ∑ i : Fin M, Af (if a = 0 then 0 else 1) l i * x a i) *
          ((∑ i : Fin M, Af 2 l i * u i) * Cf l o) := by
      intro l
      rw [Fin.prod_univ_three, Fin.prod_univ_two]
      have h0 : lift x 0 = x 0 := rfl
      have h1 : lift x 1 = x 1 := rfl
      have h2 : lift x 2 = u := rfl
      have ha0 : (if (0 : Fin 2) = 0 then (0 : Fin 3) else 1) = 0 := rfl
      have ha1 : (if (1 : Fin 2) = 0 then (0 : Fin 3) else 1) = 1 := rfl
      rw [h0, h1, h2, ha0, ha1]
      ring
    simp_rw [hsplit]
    have hsum_S :
        ∑ l : Fin R, (∏ a : Fin 2, ∑ i : Fin M, Af (if a = 0 then 0 else 1) l i * x a i) *
            ((∑ i : Fin M, Af 2 l i * u i) * Cf l o) =
        ∑ l ∈ S, (∏ a : Fin 2, ∑ i : Fin M, Af (if a = 0 then 0 else 1) l i * x a i) *
            ((∑ i : Fin M, Af 2 l i * u i) * Cf l o) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro l _ hl
      have hu0 : ∑ i : Fin M, Af 2 l i * u i = 0 := by
        by_contra hne0
        exact hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hne0⟩)
      simp [hu0]
    rw [hsum_S, ← Finset.sum_coe_sort S]
    symm
    exact Fintype.sum_equiv e.symm _ _ (fun s => by
      dsimp [Af', Cf']
      simp)
  exact h3T S.card mul' hmul' Af' Cf' hdecomp'

end GF64MRRW1

theorem t_54194199d93f :
    (let hasRTensorLB : ∀ (F : Type) [Field F], Nat → Nat → Nat → Prop := fun F _ r num den =>
        ∃ M0 : Nat, ∀ (M R : Nat), M0 ≤ M →
          ∀ (mul : (Fin (r - 1) → Fin M → F) → (Fin M → F)),
            (∀ x : Fin (r - 1) → Fin M → F, (∀ a : Fin (r - 1), ∃ i : Fin M, x a i ≠ 0) → ∃ o : Fin M, mul x o ≠ 0) →
          ∀ (Af : Fin (r - 1) → Fin R → Fin M → F) (Cf : Fin R → Fin M → F),
            (∀ x o, Finset.sum (Finset.univ : Finset (Fin R)) (fun l =>
              (Finset.prod (Finset.univ : Finset (Fin (r - 1))) (fun a =>
                Finset.sum (Finset.univ : Finset (Fin M)) (fun i => Af a l i * x a i))) * Cf l o) = mul x o) →
            num * M ≤ den * R;
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = (64 : Nat) →
        (((127 : Rat) / 63 < (77 : Rat) / 38) ∧
         hasRTensorLB F 3 77 38) ∧
        (((12097 : Rat) / 3969 < (117 : Rat) / 38) ∧
         ((523 : Rat) / 171 < (117 : Rat) / 38) ∧
         hasRTensorLB F 4 117 38)) := by
  intro hasRTensorLB F _ _ _ hF
  have h3T : hasRTensorLB F 3 77 38 := by
    obtain ⟨M0, hM0⟩ := GF64MRRW1.gf64_code_3T (F := F) hF
    refine ⟨max M0 1, fun M R hM mul hmul Af Cf hdecomp => ?_⟩
    have hM_ge : M0 ≤ M := le_trans (le_max_left _ _) hM
    have hM_pos : 1 ≤ M := le_trans (le_max_right _ _) hM
    let enc : (Fin M → F) → (Fin R → F) := fun u l => ∑ i : Fin M, Af 0 l i * u i
    have henc_sub : ∀ u v l, enc (fun i => u i - v i) l = enc u l - enc v l := by
      intro u v l
      dsimp [enc]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _; ring
    have henc_inj : Function.Injective enc := by
      intro u v huv
      by_contra hne
      have hdiff : ∃ i : Fin M, u i - v i ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hne
        funext i
        exact sub_eq_zero.mp (hall i)
      have hwt := GF64MRRW1.bilinear_to_min_weight mul hmul Af Cf hdecomp (fun i => u i - v i) hdiff
      have hzero : (Finset.univ.filter (fun l : Fin R => (∑ i : Fin M, Af 0 l i * (u i - v i)) ≠ 0)) = ∅ := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_not]
        have h := henc_sub u v l
        rw [congr_fun huv l, sub_self] at h
        exact h
      rw [hzero, Finset.card_empty] at hwt
      omega
    let C : Finset (Fin R → F) := Finset.univ.image enc
    have hC_card : C.card = 64 ^ M := by
      rw [Finset.card_image_of_injective _ henc_inj, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, hF]
    have hC_dist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → M ≤ hammingDist x y := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩
      have huv : u ≠ v := fun h => hxy (congrArg enc h)
      have hdiff : ∃ i : Fin M, u i - v i ≠ 0 := by
        by_contra hall
        push Not at hall
        apply huv
        funext i
        exact sub_eq_zero.mp (hall i)
      have hwt := GF64MRRW1.bilinear_to_min_weight mul hmul Af Cf hdecomp (fun i => u i - v i) hdiff
      have hhd : hammingDist (enc u) (enc v) =
          (Finset.univ.filter (fun l : Fin R => (∑ i : Fin M, Af 0 l i * (u i - v i)) ≠ 0)).card := by
        unfold hammingDist
        congr 1
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hsub := henc_sub u v l
        dsimp [enc] at hsub
        rw [hsub]
        exact sub_ne_zero.symm
      rw [hhd]
      exact hwt
    exact hM0 M R hM_ge C hC_card hC_dist
  have h4T : hasRTensorLB F 4 117 38 := by
    obtain ⟨M0_3T, hM0_3T⟩ := h3T
    obtain ⟨M0_4T, hM0_4T⟩ := GF64MRRW1.gf64_code_4T (F := F) hF
    refine ⟨max (max M0_3T M0_4T) 1, fun M R hM mul hmul Af Cf hdecomp => ?_⟩
    have hM_3T : M0_3T ≤ M := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hM)
    have hM_4T : M0_4T ≤ M := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hM)
    have hM_pos : 1 ≤ M := le_trans (le_max_right _ _) hM
    let enc : (Fin M → F) → (Fin R → F) := fun u l => ∑ i : Fin M, Af 2 l i * u i
    have henc_sub : ∀ u v l, enc (fun i => u i - v i) l = enc u l - enc v l := by
      intro u v l
      dsimp [enc]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _; ring
    have hwt_lb : ∀ u : Fin M → F, (∃ i : Fin M, u i ≠ 0) →
        77 * M ≤ 38 * (Finset.univ.filter (fun l : Fin R => (∑ i : Fin M, Af 2 l i * u i) ≠ 0)).card :=
      fun u hu => GF64MRRW1.trilinear_restrict_bilinear
        (fun R' mul' hmul' Af' Cf' hdecomp' => hM0_3T M R' hM_3T mul' hmul' Af' Cf' hdecomp')
        mul hmul Af Cf hdecomp u hu
    have henc_inj : Function.Injective enc := by
      intro u v huv
      by_contra hne
      have hdiff : ∃ i : Fin M, u i - v i ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hne
        funext i
        exact sub_eq_zero.mp (hall i)
      have hwt := hwt_lb (fun i => u i - v i) hdiff
      have hzero : (Finset.univ.filter (fun l : Fin R => (∑ i : Fin M, Af 2 l i * (u i - v i)) ≠ 0)) = ∅ := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_not]
        have h := henc_sub u v l
        rw [congr_fun huv l, sub_self] at h
        exact h
      rw [hzero, Finset.card_empty] at hwt
      omega
    let C : Finset (Fin R → F) := Finset.univ.image enc
    have hC_card : C.card = 64 ^ M := by
      rw [Finset.card_image_of_injective _ henc_inj, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, hF]
    have hC_dist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 77 * M / 38 ≤ hammingDist x y := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩
      have huv : u ≠ v := fun h => hxy (congrArg enc h)
      have hdiff : ∃ i : Fin M, u i - v i ≠ 0 := by
        by_contra hall
        push Not at hall
        apply huv
        funext i
        exact sub_eq_zero.mp (hall i)
      have hwt := hwt_lb (fun i => u i - v i) hdiff
      have hhd : hammingDist (enc u) (enc v) =
          (Finset.univ.filter (fun l : Fin R => (∑ i : Fin M, Af 2 l i * (u i - v i)) ≠ 0)).card := by
        unfold hammingDist
        congr 1
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hsub := henc_sub u v l
        dsimp [enc] at hsub
        rw [hsub]
        exact sub_ne_zero.symm
      rw [hhd]
      omega
    exact hM0_4T M R hM_4T C hC_card hC_dist
  exact ⟨⟨by norm_num, h3T⟩, ⟨by norm_num, by norm_num, h4T⟩⟩

#print axioms t_54194199d93f
