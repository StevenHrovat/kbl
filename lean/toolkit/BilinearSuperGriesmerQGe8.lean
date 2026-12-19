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

namespace SuperGriesmerPMRRW1

open PuncturedMRRW1

section Chernoff

lemma chernoff_vol_bound (Q W L : ℕ) (_hQ : 2 ≤ Q) (hLW : L ≤ W)
    (p : ℚ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    p ^ L * ∑ k ∈ Finset.range (L + 1), (Nat.choose W k : ℚ) * (((Q - 1 : ℕ) : ℚ) ^ k) ≤
      (1 + ((Q - 1 : ℕ) : ℚ) * p) ^ W := by
  rw [Finset.mul_sum]
  have h1 :
      ∑ k ∈ Finset.range (L + 1),
          p ^ L * ((Nat.choose W k : ℚ) * (((Q - 1 : ℕ) : ℚ) ^ k)) ≤
      ∑ k ∈ Finset.range (L + 1),
          (Nat.choose W k : ℚ) * ((((Q - 1 : ℕ) : ℚ) * p) ^ k) := by
    apply Finset.sum_le_sum
    intro k hk
    have hkL : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpk : p ^ L ≤ p ^ k := pow_le_pow_of_le_one (le_of_lt hp0) hp1 hkL
    have hnn : (0 : ℚ) ≤ (Nat.choose W k : ℚ) * (((Q - 1 : ℕ) : ℚ) ^ k) := by positivity
    calc
      p ^ L * ((Nat.choose W k : ℚ) * (((Q - 1 : ℕ) : ℚ) ^ k))
          ≤ p ^ k * ((Nat.choose W k : ℚ) * (((Q - 1 : ℕ) : ℚ) ^ k)) :=
            mul_le_mul_of_nonneg_right hpk hnn
      _ = (Nat.choose W k : ℚ) * ((((Q - 1 : ℕ) : ℚ) * p) ^ k) := by
            rw [mul_pow]; ring
  have h2 :
      ∑ k ∈ Finset.range (L + 1),
          (Nat.choose W k : ℚ) * ((((Q - 1 : ℕ) : ℚ) * p) ^ k) ≤
      ∑ k ∈ Finset.range (W + 1),
          (Nat.choose W k : ℚ) * ((((Q - 1 : ℕ) : ℚ) * p) ^ k) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    intro k _ _
    positivity
  have h3 :
      ∑ k ∈ Finset.range (W + 1),
          (Nat.choose W k : ℚ) * ((((Q - 1 : ℕ) : ℚ) * p) ^ k) =
      (1 + ((Q - 1 : ℕ) : ℚ) * p) ^ W := by
    rw [add_comm (1 : ℚ), add_pow]
    apply Finset.sum_congr rfl
    intro k _
    ring
  linarith

end Chernoff

lemma singleton_bound {F : Type} [Fintype F] [DecidableEq F]
    (R n D : ℕ) (hQ : 2 ≤ Fintype.card F) (hn : 1 ≤ n) (hD : 1 ≤ D)
    (C : Finset (Fin R → F)) (hcard : C.card = Fintype.card F ^ n)
    (hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → D ≤ hammingDist x y) :
    n + D - 1 ≤ R := by
  by_contra hlt
  push Not at hlt
  have hC2 : 2 ≤ C.card := by
    rw [hcard]
    calc 2 ≤ Fintype.card F := hQ
      _ = Fintype.card F ^ 1 := (pow_one _).symm
      _ ≤ Fintype.card F ^ n := Nat.pow_le_pow_right (by omega) hn
  by_cases hRD : R < D
  · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
    have hd := hdist x hx y hy hxy
    have hle : hammingDist x y ≤ R := by
      unfold hammingDist
      calc (Finset.univ.filter fun i : Fin R => x i ≠ y i).card
          ≤ (Finset.univ : Finset (Fin R)).card := Finset.card_filter_le _ _
        _ = R := by simp
    omega
  · set k : ℕ := R - (D - 1)
    have hk_lt : k < n := by omega
    have hk_le : k ≤ R := by omega
    let proj : (Fin R → F) → (Fin k → F) := fun x j => x ⟨j.val, by omega⟩
    have hinj : Set.InjOn proj (C : Set (Fin R → F)) := by
      intro x hx y hy hxy
      by_contra hne
      have hd := hdist x hx y hy hne
      have hsub : (Finset.univ.filter fun i : Fin R => x i ≠ y i) ⊆
          (Finset.univ.filter fun i : Fin R => k ≤ i.val) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        by_contra hik
        have hval : i.val < k := by omega
        have hsame := congr_fun hxy ⟨i.val, hval⟩
        dsimp [proj] at hsame
        exact hi hsame
      have hcard_tail : (Finset.univ.filter fun i : Fin R => k ≤ i.val).card ≤ D - 1 := by
        let f : Fin (D - 1) → Fin R := fun j => ⟨k + j.val, by omega⟩
        have hsub2 : (Finset.univ.filter fun i : Fin R => k ≤ i.val) ⊆
            Finset.univ.image f := by
          intro i hi
          have hik : k ≤ i.val := (Finset.mem_filter.mp hi).2
          refine Finset.mem_image.mpr ⟨⟨i.val - k, by omega⟩, Finset.mem_univ _, ?_⟩
          ext; dsimp [f]; omega
        calc (Finset.univ.filter fun i : Fin R => k ≤ i.val).card
            ≤ (Finset.univ.image f).card := Finset.card_le_card hsub2
          _ ≤ (Finset.univ : Finset (Fin (D - 1))).card := Finset.card_image_le
          _ = D - 1 := by simp
      have hd_le : hammingDist x y ≤ D - 1 := le_trans (Finset.card_le_card hsub) hcard_tail
      omega
    have hle_card : C.card ≤ Fintype.card F ^ k := by
      calc C.card = (C.image proj).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin k → F)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = Fintype.card F ^ k := by simp
    rw [hcard] at hle_card
    have hstrict : Fintype.card F ^ k < Fintype.card F ^ n :=
      Nat.pow_lt_pow_right (by omega) hk_lt
    omega


end SuperGriesmerPMRRW1


/-!
# Bilinear-to-code minimum-weight reduction (`BilinearToCode`)

General finite-field reduction proved for pnp certified-cut tier-2 row `6862a596ea20`
(piece 1 of 2 of Front 50 C / `og-8e16cf4d9f60`, L2 t2 r1 30p, defs `none`; handed in
`hunt/2026-12-19-1305`, receipt `9774d24b`, door seq 1).

Over any finite field `F`, any zero-divisor-free bilinear multiplication
`mul : (Fin 2 → Fin M → F) → (Fin M → F)` of tensor rank `R` (given by factor matrices
`A : Fin 2 → Fin R → Fin M → F` and `C : Fin R → Fin M → F`) induces a linear
`[R, M, ≥ M]` code `u ↦ (∑ i, A 0 l i * u i)_{l : Fin R}` of minimum Hamming weight `≥ M`.
Proof uses only `Fintype.card_le_of_injective` on the restricted second-factor map
`(Fin M → F) → (S → F)` where `S = supp(A 0 · u)`.

Created with AI assistance.
-/

namespace BilinearToCode

/-- Any zero-divisor-free bilinear multiplication on `F^M` of tensor rank `R` yields a linear
    `[R, M, ≥ M]` code via its first-factor linear forms `A 0`. -/
theorem bilinear_to_min_weight
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {M R : Nat}
    (mul : (Fin 2 → Fin M → F) → (Fin M → F))
    (hmul : ∀ x : Fin 2 → Fin M → F,
      (∀ j : Fin 2, ∃ i : Fin M, x j i ≠ 0) → ∃ o : Fin M, mul x o ≠ 0)
    (A : Fin 2 → Fin R → Fin M → F) (C : Fin R → Fin M → F)
    (hdecomp : ∀ x : Fin 2 → Fin M → F, ∀ o : Fin M,
      Finset.sum (Finset.univ : Finset (Fin R))
        (fun l ↦ (Finset.prod (Finset.univ : Finset (Fin 2))
          (fun j ↦ Finset.sum (Finset.univ : Finset (Fin M)) (fun i ↦ A j l i * x j i))) * C l o) =
        mul x o)
    (u : Fin M → F) (hu : ∃ i : Fin M, u i ≠ 0) :
    M ≤ (Finset.univ.filter (fun l : Fin R => (∑ i : Fin M, A 0 l i * u i) ≠ 0)).card := by
  let S : Finset (Fin R) := Finset.univ.filter (fun l : Fin R => (∑ i : Fin M, A 0 l i * u i) ≠ 0)
  let g : (Fin M → F) → (S → F) := fun y s => ∑ i : Fin M, A 1 s.1 i * y i
  have hg : Function.Injective g := by
    intro y1 y2 hgy
    by_contra hne
    have hdiff : ∃ i : Fin M, y1 i - y2 i ≠ 0 := by
      by_contra hall
      apply hne
      funext i
      exact sub_eq_zero.mp (not_not.mp fun h => hall ⟨i, h⟩)
    let v : Fin M → F := fun i => y1 i - y2 i
    let x : Fin 2 → Fin M → F := fun j => if j = 0 then u else v
    have hx : ∀ j : Fin 2, ∃ i : Fin M, x j i ≠ 0 := by
      intro j
      fin_cases j
      · simpa [x] using hu
      · simpa [x, v] using hdiff
    obtain ⟨o, ho⟩ := hmul x hx
    have hzero : mul x o = 0 := by
      rw [← hdecomp x o]
      apply Finset.sum_eq_zero
      intro l _
      rw [Fin.prod_univ_two]
      have hx0 : x 0 = u := by simp [x]
      have hx1 : x 1 = v := by simp [x]
      rw [hx0, hx1]
      by_cases hl : l ∈ S
      · have hyl : g y1 ⟨l, hl⟩ = g y2 ⟨l, hl⟩ := congrFun hgy ⟨l, hl⟩
        have hv0 : ∑ i : Fin M, A 1 l i * v i = 0 := by
          have hsub : ∑ i : Fin M, A 1 l i * v i =
              (∑ i : Fin M, A 1 l i * y1 i) - (∑ i : Fin M, A 1 l i * y2 i) := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro i _
            dsimp [v]
            ring
          rw [hsub]
          exact sub_eq_zero.mpr hyl
        simp [hv0]
      · have hu0 : ∑ i : Fin M, A 0 l i * u i = 0 := by
          simpa [S] using hl
        simp [hu0]
    exact ho hzero
  have hcard : Fintype.card (Fin M → F) ≤ Fintype.card (S → F) :=
    Fintype.card_le_of_injective g hg
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at hcard
  have h1lt : 1 < Fintype.card F := Fintype.one_lt_card
  exact (Nat.pow_le_pow_iff_right h1lt).mp hcard

end BilinearToCode



open PuncturedMRRW1

private lemma exists_two_pow_gt_poly (B K : ℕ) :
    ∃ M2 : ℕ, ∀ M : ℕ, M2 ≤ M → ((B : ℚ) * (M : ℚ)) ^ K < (2 : ℚ) ^ M := by
  have ht : Filter.Tendsto (fun M : ℕ => ((B : ℝ) ^ K) * ((M : ℝ) ^ K / (2 : ℝ) ^ M))
      Filter.atTop (nhds (((B : ℝ) ^ K) * 0)) :=
    (tendsto_pow_const_div_const_pow_of_one_lt K (by norm_num : (1 : ℝ) < 2)).const_mul _
  rw [mul_zero] at ht
  have hev : ∀ᶠ M : ℕ in Filter.atTop, ((B : ℝ) ^ K) * ((M : ℝ) ^ K / (2 : ℝ) ^ M) < 1 :=
    ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M2, hM2⟩ := hev
  refine ⟨M2, fun M hM => ?_⟩
  have hlt := hM2 M hM
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hlt' : ((B : ℝ) * (M : ℝ)) ^ K < (2 : ℝ) ^ M := by
    rw [mul_pow]
    have h1 : (B : ℝ) ^ K * ((M : ℝ) ^ K / (2 : ℝ) ^ M) =
        ((B : ℝ) ^ K * (M : ℝ) ^ K) / (2 : ℝ) ^ M := by ring
    rw [h1, div_lt_one h2pos] at hlt
    exact hlt
  exact_mod_cast hlt'

private lemma base_chernoff_bound (Q : ℕ) (hQ : 8 ≤ Q) :
    2 * ((1 + 1 / (2 * ((Q - 1 : ℕ) : ℚ))) ^ (20 * (Q - 1) + 57) *
      (2 * ((Q - 1 : ℕ) : ℚ) ^ 2) ^ 10) ≤ (Q : ℚ) ^ 31 := by
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  have hQm1_pos : (0 : ℝ) < ((Q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < Q - 1)
  have hQm1_ge7 : (7 : ℝ) ≤ ((Q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 7 ≤ Q - 1)
  have hQm1_leQ : ((Q - 1 : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : Q - 1 ≤ Q)
  have hQ_ge8 : (8 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have h1 : (1 + 1 / (2 * ((Q - 1 : ℕ) : ℝ))) ^ (20 * (Q - 1)) ≤ (272 / 100 : ℝ) ^ 10 := by
    have hexp : 1 + 1 / (2 * ((Q - 1 : ℕ) : ℝ)) ≤ Real.exp (1 / (2 * ((Q - 1 : ℕ) : ℝ))) := by
      linarith [Real.add_one_le_exp (1 / (2 * ((Q - 1 : ℕ) : ℝ)))]
    have hpow : (1 + 1 / (2 * ((Q - 1 : ℕ) : ℝ))) ^ (20 * (Q - 1)) ≤
        (Real.exp (1 / (2 * ((Q - 1 : ℕ) : ℝ)))) ^ (20 * (Q - 1)) :=
      pow_le_pow_left₀ (by positivity) hexp _
    rw [← Real.exp_nat_mul] at hpow
    have harg : (↑(20 * (Q - 1)) : ℝ) * (1 / (2 * ((Q - 1 : ℕ) : ℝ))) = 10 := by
      push_cast
      field_simp
      ring
    rw [harg] at hpow
    have he1 : Real.exp 1 ≤ (272 / 100 : ℝ) := by
      linarith [Real.exp_one_lt_d9]
    have he10 : Real.exp 10 ≤ (272 / 100 : ℝ) ^ 10 := by
      have h10 : Real.exp 10 = (Real.exp 1) ^ 10 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h10]
      exact pow_le_pow_left₀ (Real.exp_nonneg 1) he1 10
    exact le_trans hpow he10
  have h2 : (1 + 1 / (2 * ((Q - 1 : ℕ) : ℝ))) ^ 57 ≤ (15 / 14 : ℝ) ^ 57 := by
    apply pow_le_pow_left₀ (by positivity)
    have hdiv : 1 / (2 * ((Q - 1 : ℕ) : ℝ)) ≤ 1 / 14 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]
      linarith
    linarith
  have h3 : (2 * ((Q - 1 : ℕ) : ℝ) ^ 2) ^ 10 ≤ (2 : ℝ) ^ 10 * (Q : ℝ) ^ 20 := by
    have hsq : ((Q - 1 : ℕ) : ℝ) ^ 2 ≤ (Q : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hQm1_leQ 2
    have hmul : 2 * ((Q - 1 : ℕ) : ℝ) ^ 2 ≤ 2 * (Q : ℝ) ^ 2 := by linarith
    calc (2 * ((Q - 1 : ℕ) : ℝ) ^ 2) ^ 10
        ≤ (2 * (Q : ℝ) ^ 2) ^ 10 := pow_le_pow_left₀ (by positivity) hmul 10
      _ = (2 : ℝ) ^ 10 * (Q : ℝ) ^ 20 := by ring
  have hnum : (2 : ℝ) * ((272 / 100 : ℝ) ^ 10 * (15 / 14 : ℝ) ^ 57 * (2 : ℝ) ^ 10) ≤ (8 : ℝ) ^ 11 := by
    norm_num
  have hQ11 : (8 : ℝ) ^ 11 ≤ (Q : ℝ) ^ 11 := pow_le_pow_left₀ (by norm_num) hQ_ge8 11
  have hprod : (1 + 1 / (2 * ((Q - 1 : ℕ) : ℝ))) ^ (20 * (Q - 1) + 57) ≤
      (272 / 100 : ℝ) ^ 10 * (15 / 14 : ℝ) ^ 57 := by
    rw [pow_add]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  calc (2 : ℝ) * ((1 + 1 / (2 * ((Q - 1 : ℕ) : ℝ))) ^ (20 * (Q - 1) + 57) *
          (2 * ((Q - 1 : ℕ) : ℝ) ^ 2) ^ 10)
      ≤ (2 : ℝ) * (((272 / 100 : ℝ) ^ 10 * (15 / 14 : ℝ) ^ 57) * ((2 : ℝ) ^ 10 * (Q : ℝ) ^ 20)) := by
        gcongr
    _ = ((2 : ℝ) * ((272 / 100 : ℝ) ^ 10 * (15 / 14 : ℝ) ^ 57 * (2 : ℝ) ^ 10)) * (Q : ℝ) ^ 20 := by ring
    _ ≤ (8 : ℝ) ^ 11 * (Q : ℝ) ^ 20 := by gcongr
    _ ≤ (Q : ℝ) ^ 11 * (Q : ℝ) ^ 20 := by gcongr
    _ = (Q : ℝ) ^ 31 := by ring

theorem t_8e670ecc7da6 :
    (∀ (Q : Nat), 7 ≤ Q → let q : Rat := (Q : Rat); let r : Rat := (88 : Rat) / (125 * (q - 1) + 150); let w : Rat := 1 + (57 : Rat) / (20 * (q - 1)); let l : Rat := (1 : Rat) / (2 * (q - 1)); let c2 : Rat := 2 * (q - 1) * w * r ^ 2 / (1 + (q - 1) * r ^ 2); let gap : Rat := q - (q - 1) * w * (1 - r) + (c2 - l) * ((1 - r) * (1 + (q - 1) * r) / r); 0 ≤ r ∧ r ≠ 0 ∧ r ≤ 1 ∧ l ≤ c2 ∧ l ≠ c2 ∧ c2 ≤ 2 * l ∧ c2 ≠ 2 * l ∧ 0 ≤ gap ∧ gap ≠ 0) → (∀ (Q : Nat), 7 ≤ Q → ∀ (r : Rat), let q : Rat := (Q : Rat); let w : Rat := 1 + (57 : Rat) / (20 * (q - 1)); let l : Rat := (1 : Rat) / (2 * (q - 1)); let c2 : Rat := 2 * (q - 1) * w * r ^ 2 / (1 + (q - 1) * r ^ 2); let gap : Rat := q - (q - 1) * w * (1 - r) + (c2 - l) * ((1 - r) * (1 + (q - 1) * r) / r); 0 ≤ r → r ≠ 0 → r ≤ 1 → l ≤ c2 → l ≠ c2 → c2 ≤ 2 * l → c2 ≠ 2 * l → 0 ≤ gap → gap ≠ 0 → ∃ M0 : Nat, ∀ (M : Nat), M0 ≤ M → let L : Nat := M / (2 * (Q - 1)); let W : Nat := M + 57 * M / (20 * (Q - 1)); L ≤ W ∧ Q * L ≤ (Q - 1) * W ∧ ∃ (g : Nat → Rat), (∀ j : Nat, 0 ≤ g j) ∧ (∀ j : Nat, L + 1 ≤ j → g j = 0) ∧ (∃ j : Nat, j ≤ L ∧ 0 ≤ g j ∧ g j ≠ 0) ∧ (∀ j : Nat, j ≤ L → (1 : Rat) * g j ≤ (q * (M : Rat) - (q - 1) * (W : Rat) + (j : Rat) * (q - 2)) * g j + (if j = 0 then 0 else (j : Rat) * g (j - 1)) + (q - 1) * ((W - j : Nat) : Rat) * g (j + 1))) → ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], 8 ≤ Fintype.card F → let Q := Fintype.card F; ∃ M0 : Nat, ∀ (M R : Nat), M0 ≤ M → ∀ (mul : (Fin 2 → Fin M → F) → (Fin M → F)), (∀ x : Fin 2 → Fin M → F, (∀ j : Fin 2, ∃ i : Fin M, x j i ≠ 0) → ∃ o : Fin M, mul x o ≠ 0) → ∀ (A : Fin 2 → Fin R → Fin M → F) (C : Fin R → Fin M → F), (∀ x : Fin 2 → Fin M → F, ∀ o : Fin M, Finset.sum (Finset.univ : Finset (Fin R)) (fun l ↦ (Finset.prod (Finset.univ : Finset (Fin 2)) (fun j ↦ Finset.sum (Finset.univ : Finset (Fin M)) (fun i ↦ A j l i * x j i))) * C l o) = mul x o) → (20 * Q - 7) * M ≤ 10 * (Q - 1) * R := by
  intro h_cont h_disc F _ _ _ hQ8 Q
  have hQ7 : 7 ≤ Q := by omega
  have hQ2 : 2 ≤ Q := by omega
  have hcontQ := h_cont Q hQ7
  dsimp only at hcontQ
  rcases hcontQ with ⟨hr0, hrne, hr1, hlc2, hlc2ne, hc22l, hc22lne, hgap0, hgapne⟩
  have hdiscQ := h_disc Q hQ7 ((88 : ℚ) / (125 * ((Q : ℚ) - 1) + 150))
    hr0 hrne hr1 hlc2 hlc2ne hc22l hc22lne hgap0 hgapne
  obtain ⟨M1, hM1⟩ := hdiscQ
  let K : ℕ := 20 * (Q - 1)
  obtain ⟨M2, hM2⟩ := exists_two_pow_gt_poly (Q ^ 2) K
  refine ⟨max M1 (max K M2), fun M R hM mul hmul A C hdecomp => ?_⟩
  have hM_M1 : M1 ≤ M := le_trans (le_max_left _ _) hM
  have hM_K : K ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM
  have hM_M2 : M2 ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM
  have hM_pos : 1 ≤ M := by omega
  by_contra hR_lt
  push Not at hR_lt
  -- Build the linear [R, M, >= M] code from A 0 via BilinearToCode
  let enc : (Fin M → F) → (Fin R → F) := fun u l => ∑ i : Fin M, A 0 l i * u i
  have henc_sub : ∀ u v : Fin M → F, ∀ l : Fin R, enc (fun i => u i - v i) l = enc u l - enc v l := by
    intro u v l
    dsimp [enc]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have henc_dist : ∀ u v : Fin M → F, u ≠ v → M ≤ hammingDist (enc u) (enc v) := by
    intro u v huv
    have hdiff : ∃ i : Fin M, u i - v i ≠ 0 := by
      by_contra hall
      apply huv
      funext i
      exact sub_eq_zero.mp (not_not.mp fun h => hall ⟨i, h⟩)
    have hwt := BilinearToCode.bilinear_to_min_weight mul hmul A C hdecomp (fun i => u i - v i) hdiff
    have heq : hammingDist (enc u) (enc v) =
        (Finset.univ.filter (fun l : Fin R => (∑ i : Fin M, A 0 l i * (u i - v i)) ≠ 0)).card := by
      unfold hammingDist
      congr 1
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hsub := henc_sub u v l
      dsimp [enc] at hsub
      rw [hsub, sub_ne_zero]
    rw [heq]
    exact hwt
  have henc_inj : Function.Injective enc := by
    intro u v huv
    by_contra hne
    have hd := henc_dist u v hne
    have hd0 : hammingDist (enc u) (enc v) = 0 := by
      rw [huv]
      unfold hammingDist
      simp
    omega
  let Code : Finset (Fin R → F) := Finset.univ.image enc
  have hCode_card : Code.card = Q ^ M := by
    rw [Finset.card_image_of_injective _ henc_inj, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have hCode_dist : ∀ x ∈ Code, ∀ y ∈ Code, x ≠ y → M ≤ hammingDist x y := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩
    exact henc_dist u v (fun h => hxy (congrArg enc h))
  -- Singleton bound gives 2 * M - 1 <= R
  have hsing : M + M - 1 ≤ R :=
    SuperGriesmerPMRRW1.singleton_bound R M M hQ2 hM_pos hM_pos Code hCode_card hCode_dist
  -- Unpack hM1
  have hspec := hM1 M hM_M1
  dsimp only at hspec
  let L : ℕ := M / (2 * (Q - 1))
  let W : ℕ := M + 57 * M / (20 * (Q - 1))
  rcases hspec with ⟨hLW, _hQLW, g, hg_nn, hg_z, hg_p, hg_rec⟩
  have hWR : W ≤ R := by
    have hdiv : 57 * M / (20 * (Q - 1)) ≤ M - 1 := by
      have h140 : 140 ≤ 20 * (Q - 1) := by omega
      have hle : 57 * M / (20 * (Q - 1)) ≤ 57 * M / 140 := Nat.div_le_div_left h140 (by omega)
      omega
    omega
  -- Apply punctured_mrrw1 with D = M, eps = 1
  have hmrrw := PuncturedMRRW1.punctured_mrrw1 F hQ2 R W L M hWR hLW Code hCode_dist g 1
    hg_nn hg_z hg_p (by norm_num) (by norm_num) hg_rec
  dsimp only at hmrrw
  rw [hCode_card, mul_one] at hmrrw
  -- Apply chernoff_vol_bound with p = 1 / (2 * (Q - 1)^2)
  set a : ℚ := 1 + 1 / (2 * ((Q - 1 : ℕ) : ℚ)) with ha_def
  set b : ℚ := 2 * ((Q - 1 : ℕ) : ℚ) ^ 2 with hb_def
  set p : ℚ := 1 / b with hp_def
  have hQm1_pos : (0 : ℚ) < ((Q - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < Q - 1)
  have hb_ge1 : (1 : ℚ) ≤ b := by
    rw [hb_def]
    have h7 : (7 : ℚ) ≤ ((Q - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 7 ≤ Q - 1)
    nlinarith
  have ha_ge1 : (1 : ℚ) ≤ a := by
    rw [ha_def]
    linarith [show (0 : ℚ) ≤ 1 / (2 * ((Q - 1 : ℕ) : ℚ)) by positivity]
  have hp0 : 0 < p := by rw [hp_def]; positivity
  have hp1 : p ≤ 1 := by
    rw [hp_def, div_le_one (by positivity)]
    exact hb_ge1
  have hchern := SuperGriesmerPMRRW1.chernoff_vol_bound Q W L hQ2 hLW p hp0 hp1
  have hQp : 1 + ((Q - 1 : ℕ) : ℚ) * p = a := by
    rw [ha_def, hp_def, hb_def]
    field_simp
  rw [hQp] at hchern
  -- Combine hmrrw and hchern
  have hcomb : p ^ L * (Q : ℚ) ^ M ≤ (Q : ℚ) ^ (R - W) * (Q : ℚ) * (M : ℚ) * a ^ W := by
    have h1 := mul_le_mul_of_nonneg_left hmrrw (le_of_lt (pow_pos hp0 L))
    have h2 : p ^ L * ((Q : ℚ) ^ (R - W) * (Q : ℚ) * (M : ℚ) *
        ∑ k ∈ Finset.range (L + 1), (Nat.choose W k : ℚ) * ((Q - 1 : ℕ) : ℚ) ^ k) =
        ((Q : ℚ) ^ (R - W) * (Q : ℚ) * (M : ℚ)) *
          (p ^ L * ∑ k ∈ Finset.range (L + 1), (Nat.choose W k : ℚ) * ((Q - 1 : ℕ) : ℚ) ^ k) := by
      ring
    rw [h2] at h1
    have h3 : ((Q : ℚ) ^ (R - W) * (Q : ℚ) * (M : ℚ)) *
        (p ^ L * ∑ k ∈ Finset.range (L + 1), (Nat.choose W k : ℚ) * ((Q - 1 : ℕ) : ℚ) ^ k) ≤
        ((Q : ℚ) ^ (R - W) * (Q : ℚ) * (M : ℚ)) * a ^ W :=
      mul_le_mul_of_nonneg_left hchern (by positivity)
    have h4 : (Q : ℚ) ^ M = ((Q ^ M : ℕ) : ℚ) := by push_cast; rfl
    rw [h4]
    exact le_trans h1 h3
  -- Integer bounds for exponents with K = 20 * (Q - 1)
  have hKW_ge : K * W + K ≥ (K + 57) * M := by
    dsimp [W, K]
    have hmod : 57 * M = (20 * (Q - 1)) * (57 * M / (20 * (Q - 1))) + (57 * M) % (20 * (Q - 1)) :=
      (Nat.div_add_mod (57 * M) (20 * (Q - 1))).symm
    have hrem : (57 * M) % (20 * (Q - 1)) < 20 * (Q - 1) := Nat.mod_lt _ (by omega)
    have hm1 : 20 * (Q - 1) * (M + 57 * M / (20 * (Q - 1))) =
        20 * (Q - 1) * M + 20 * (Q - 1) * (57 * M / (20 * (Q - 1))) := by ring
    have hm2 : (20 * (Q - 1) + 57) * M = 20 * (Q - 1) * M + 57 * M := by ring
    omega
  have hKW_le : K * W ≤ (K + 57) * M := by
    dsimp [W, K]
    have hdiv : 20 * (Q - 1) * (57 * M / (20 * (Q - 1))) ≤ 57 * M :=
      Nat.mul_div_le (57 * M) (20 * (Q - 1))
    have hm1 : 20 * (Q - 1) * (M + 57 * M / (20 * (Q - 1))) =
        20 * (Q - 1) * M + 20 * (Q - 1) * (57 * M / (20 * (Q - 1))) := by ring
    have hm2 : (20 * (Q - 1) + 57) * M = 20 * (Q - 1) * M + 57 * M := by ring
    omega
  have hKL_le : K * L ≤ 10 * M := by
    dsimp [L, K]
    have hdiv : 2 * (Q - 1) * (M / (2 * (Q - 1))) ≤ M :=
      Nat.mul_div_le M (2 * (Q - 1))
    have hm1 : 20 * (Q - 1) * (M / (2 * (Q - 1))) = 10 * (2 * (Q - 1) * (M / (2 * (Q - 1)))) := by ring
    omega
  have hKR_lt : K * R < (2 * K + 26) * M := by
    have h1 : 2 * (20 * Q - 7) = 2 * K + 26 := by dsimp [K]; omega
    have h2 : K * R = 2 * (10 * (Q - 1) * R) := by dsimp [K]; ring
    have h3 : 2 * ((20 * Q - 7) * M) = (2 * K + 26) * M := by rw [← mul_assoc, h1]
    omega
  have hKRW : K * (R - W) + K * W = K * R := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hWR]
  have hexp1 : (K + 57) * M = K * M + 57 * M := by ring
  have hexp2 : (2 * K + 26) * M = 2 * (K * M) + 26 * M := by ring
  have hRW_le_M : R - W ≤ M := by
    have h1 : K * (R - W) < K * M := by omega
    exact le_of_lt (Nat.lt_of_mul_lt_mul_left h1)
  set E : ℕ := M - (R - W) with hE_def
  have hKE_ge : 31 * M ≤ K * E + K := by
    have hE1 : K * E + K * (R - W) = K * M := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hRW_le_M]
    omega
  -- Cancel Q^(R - W) and move p^L to RHS
  have hQ_pos : (0 : ℚ) < (Q : ℚ) := by exact_mod_cast (by omega : 0 < Q)
  have hstep1 : (Q : ℚ) ^ E ≤ (Q : ℚ) * (M : ℚ) * a ^ W * b ^ L := by
    have hsplit : (Q : ℚ) ^ M = (Q : ℚ) ^ (R - W) * (Q : ℚ) ^ E := by
      rw [← pow_add, add_comm, Nat.sub_add_cancel hRW_le_M]
    rw [hsplit] at hcomb
    have hcancel : p ^ L * (Q : ℚ) ^ E ≤ (Q : ℚ) * (M : ℚ) * a ^ W := by
      have hpos : (0 : ℚ) < (Q : ℚ) ^ (R - W) := pow_pos hQ_pos _
      apply le_of_mul_le_mul_left _ hpos
      linarith
    have hpinv : b ^ L * p ^ L = 1 := by
      rw [← mul_pow, hp_def]
      have hb0 : b ≠ 0 := by linarith
      rw [mul_one_div_cancel hb0, one_pow]
    have hmul := mul_le_mul_of_nonneg_left hcancel (by positivity : (0 : ℚ) ≤ b ^ L)
    calc (Q : ℚ) ^ E
        = (b ^ L * p ^ L) * (Q : ℚ) ^ E := by rw [hpinv, one_mul]
      _ = b ^ L * (p ^ L * (Q : ℚ) ^ E) := by ring
      _ ≤ b ^ L * ((Q : ℚ) * (M : ℚ) * a ^ W) := hmul
      _ = _ := by ring
  -- Raise both sides to power K and multiply by Q^K
  have hstepK := pow_le_pow_left₀ (by positivity) hstep1 K
  rw [← pow_mul, mul_comm E K] at hstepK
  have hLHS : ((Q : ℚ) ^ 31) ^ M ≤ (Q : ℚ) ^ K * (Q : ℚ) ^ (K * E) := by
    rw [← pow_mul, ← pow_add, add_comm]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ Q)) hKE_ge
  have hRHS1 : a ^ (K * W) ≤ (a ^ (K + 57)) ^ M := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ ha_ge1 hKW_le
  have hRHS2 : b ^ (K * L) ≤ (b ^ 10) ^ M := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hb_ge1 hKL_le
  have hRHS_expand : ((Q : ℚ) * (M : ℚ) * a ^ W * b ^ L) ^ K =
      ((Q : ℚ) * (M : ℚ)) ^ K * a ^ (K * W) * b ^ (K * L) := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm W K, mul_comm L K]
  rw [hRHS_expand] at hstepK
  have hcomb2 : ((Q : ℚ) ^ 31) ^ M ≤
      (((Q ^ 2 : ℕ) : ℚ) * (M : ℚ)) ^ K * (a ^ (K + 57) * b ^ 10) ^ M := by
    have hQK := mul_le_mul_of_nonneg_left hstepK (by positivity : (0 : ℚ) ≤ (Q : ℚ) ^ K)
    have hbase_mul : a ^ (K * W) * b ^ (K * L) ≤ (a ^ (K + 57) * b ^ 10) ^ M := by
      rw [mul_pow (a ^ (K + 57)) (b ^ 10) M]
      exact mul_le_mul hRHS1 hRHS2 (by positivity) (by positivity)
    have hQM : (Q : ℚ) ^ K * ((Q : ℚ) * (M : ℚ)) ^ K = (((Q ^ 2 : ℕ) : ℚ) * (M : ℚ)) ^ K := by
      push_cast
      rw [← mul_pow]
      congr 1
      ring
    calc ((Q : ℚ) ^ 31) ^ M
        ≤ (Q : ℚ) ^ K * (Q : ℚ) ^ (K * E) := hLHS
      _ ≤ (Q : ℚ) ^ K * (((Q : ℚ) * (M : ℚ)) ^ K * a ^ (K * W) * b ^ (K * L)) := hQK
      _ = ((Q : ℚ) ^ K * ((Q : ℚ) * (M : ℚ)) ^ K) * (a ^ (K * W) * b ^ (K * L)) := by ring
      _ = (((Q ^ 2 : ℕ) : ℚ) * (M : ℚ)) ^ K * (a ^ (K * W) * b ^ (K * L)) := by rw [hQM]
      _ ≤ (((Q ^ 2 : ℕ) : ℚ) * (M : ℚ)) ^ K * (a ^ (K + 57) * b ^ 10) ^ M :=
            mul_le_mul_of_nonneg_left hbase_mul (by positivity)
  have hbase : 2 * (a ^ (K + 57) * b ^ 10) ≤ (Q : ℚ) ^ 31 := base_chernoff_bound Q hQ8
  have hbase_half : a ^ (K + 57) * b ^ 10 ≤ (Q : ℚ) ^ 31 / 2 := by linarith
  have hbase_pow : (a ^ (K + 57) * b ^ 10) ^ M ≤ ((Q : ℚ) ^ 31 / 2) ^ M :=
    pow_le_pow_left₀ (by positivity) hbase_half M
  have hfinal : ((Q : ℚ) ^ 31) ^ M ≤
      (((Q ^ 2 : ℕ) : ℚ) * (M : ℚ)) ^ K * (((Q : ℚ) ^ 31) ^ M / (2 : ℚ) ^ M) := by
    rw [div_pow] at hbase_pow
    exact le_trans hcomb2 (mul_le_mul_of_nonneg_left hbase_pow (by positivity))
  have hQ31M_pos : (0 : ℚ) < ((Q : ℚ) ^ 31) ^ M := by positivity
  have h2M_pos : (0 : ℚ) < (2 : ℚ) ^ M := by positivity
  have hcontr : (2 : ℚ) ^ M ≤ (((Q ^ 2 : ℕ) : ℚ) * (M : ℚ)) ^ K := by
    have h1 : ((Q : ℚ) ^ 31) ^ M * (2 : ℚ) ^ M ≤
        (((Q ^ 2 : ℕ) : ℚ) * (M : ℚ)) ^ K * ((Q : ℚ) ^ 31) ^ M := by
      have hmul := mul_le_mul_of_nonneg_right hfinal (le_of_lt h2M_pos)
      have hr : (((Q ^ 2 : ℕ) : ℚ) * (M : ℚ)) ^ K * (((Q : ℚ) ^ 31) ^ M / (2 : ℚ) ^ M) * (2 : ℚ) ^ M =
          (((Q ^ 2 : ℕ) : ℚ) * (M : ℚ)) ^ K * ((Q : ℚ) ^ 31) ^ M := by
        field_simp
      rw [hr] at hmul
      exact hmul
    have h2 : (2 : ℚ) ^ M * ((Q : ℚ) ^ 31) ^ M ≤
        (((Q ^ 2 : ℕ) : ℚ) * (M : ℚ)) ^ K * ((Q : ℚ) ^ 31) ^ M := by linarith
    exact le_of_mul_le_mul_right h2 hQ31M_pos
  have hlt := hM2 M hM_M2
  linarith


#print axioms t_8e670ecc7da6
