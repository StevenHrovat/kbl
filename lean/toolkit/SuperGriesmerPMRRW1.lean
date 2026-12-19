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

section SpectralGap

def tentG (L S : ℕ) (r : ℚ) (k : ℕ) : ℚ :=
  if L - S < k ∧ k ≤ L then
    (((k - (L - S)) * (S + 1 - (k - (L - S))) : ℕ) : ℚ) * r ^ (k - (L - S))
  else 0

lemma tentG_nonneg (L S : ℕ) (r : ℚ) (hr : 0 < r) (k : ℕ) : 0 ≤ tentG L S r k := by
  unfold tentG
  split_ifs
  · positivity
  · exact le_refl 0

lemma tentG_zero_of_gt (L S : ℕ) (r : ℚ) (k : ℕ) (hk : L + 1 ≤ k) : tentG L S r k = 0 := by
  unfold tentG
  have hnot : ¬ (L - S < k ∧ k ≤ L) := by omega
  simp [hnot]

lemma tentG_exists_pos (L S : ℕ) (r : ℚ) (hS : 1 ≤ S) (hSL : S ≤ L) (hr : 0 < r) :
    ∃ k : ℕ, k ≤ L ∧ 0 ≤ tentG L S r k ∧ tentG L S r k ≠ 0 := by
  refine ⟨L, le_refl L, tentG_nonneg L S r hr L, ?_⟩
  unfold tentG
  have hcond : L - S < L ∧ L ≤ L := by omega
  simp only [hcond, and_self, ↓reduceIte]
  have hsub : L - (L - S) = S := by omega
  rw [hsub]
  have h1 : S + 1 - S = 1 := by omega
  rw [h1, mul_one]
  have hS0 : (S : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_ne_zero hS0 (pow_ne_zero S (ne_of_gt hr))

lemma tentG_spectral_gap (Q W L D S : ℕ) (r : ℚ)
    (hQ : 2 ≤ Q) (hLW : L ≤ W) (hS : 1 ≤ S) (hSL : S ≤ L) (hr : 0 < r)
    (hgap : (1 : ℚ) ≤ (Q : ℚ) * (D : ℚ) - ((Q : ℚ) - 1) * (W : ℚ) +
        ((L - S : ℕ) : ℚ) * ((Q : ℚ) - 2) +
        (((2 * S - 2 : ℕ) : ℚ) / (S : ℚ)) *
          min (((L - S : ℕ) : ℚ) / r) (((Q : ℚ) - 1) * ((W - L : ℕ) : ℚ) * r)) :
    ∀ k : ℕ, k ≤ L →
      (1 : ℚ) * tentG L S r k ≤
        ((Q : ℚ) * (D : ℚ) - ((Q : ℚ) - 1) * (W : ℚ) + (k : ℚ) * ((Q : ℚ) - 2)) * tentG L S r k +
        (if k = 0 then 0 else (k : ℚ) * tentG L S r (k - 1)) +
        ((Q : ℚ) - 1) * ((W - k : ℕ) : ℚ) * tentG L S r (k + 1) := by
  intro k hkL
  by_cases hlt : L - S < k
  · have hcond : L - S < k ∧ k ≤ L := ⟨hlt, hkL⟩
    set t : ℕ := k - (L - S) with ht_def
    have ht1 : 1 ≤ t := by omega
    have htS : t ≤ S := by omega
    have hk_ne : k ≠ 0 := by omega
    have hgk : tentG L S r k = ((t * (S + 1 - t) : ℕ) : ℚ) * r ^ t := by
      unfold tentG; split_ifs; rfl
    have hgk_prev : tentG L S r (k - 1) = (((t - 1) * (S + 2 - t) : ℕ) : ℚ) * r ^ (t - 1) := by
      unfold tentG
      by_cases ht2 : t = 1
      · have hnot : ¬ (L - S < k - 1 ∧ k - 1 ≤ L) := by omega
        simp only [hnot, ↓reduceIte, ht2]; simp
      · have hcond' : L - S < k - 1 ∧ k - 1 ≤ L := by omega
        simp only [hcond', and_self, ↓reduceIte]
        have heq1 : k - 1 - (L - S) = t - 1 := by omega
        have heq2 : S + 1 - (t - 1) = S + 2 - t := by omega
        rw [heq1, heq2]
    have hgk_next : tentG L S r (k + 1) = (((t + 1) * (S - t) : ℕ) : ℚ) * r ^ (t + 1) := by
      unfold tentG
      by_cases htmax : t = S
      · have hnot : ¬ (L - S < k + 1 ∧ k + 1 ≤ L) := by omega
        simp only [hnot, ↓reduceIte, htmax]; simp
      · have hcond' : L - S < k + 1 ∧ k + 1 ≤ L := by omega
        simp only [hcond', and_self, ↓reduceIte]
        have heq1 : k + 1 - (L - S) = t + 1 := by omega
        have heq2 : S + 1 - (t + 1) = S - t := by omega
        rw [heq1, heq2]
    simp only [hk_ne, ↓reduceIte, hgk, hgk_prev, hgk_next]
    have hrt_pos : (0 : ℚ) < r ^ t := pow_pos hr t
    have hrt_prev : r ^ (t - 1) = r ^ t / r := by
      have ht_add : t - 1 + 1 = t := by omega
      have hmul : r ^ (t - 1) * r = r ^ t := by rw [← pow_succ, ht_add]
      exact (eq_div_iff (ne_of_gt hr)).mpr hmul
    have hrt_next : r ^ (t + 1) = r ^ t * r := pow_succ r t
    rw [hrt_prev, hrt_next]
    set m : ℚ := min (((L - S : ℕ) : ℚ) / r) (((Q : ℚ) - 1) * ((W - L : ℕ) : ℚ) * r)
    have hm_le_A : m ≤ ((L - S : ℕ) : ℚ) / r := min_le_left _ _
    have hm_le_B : m ≤ ((Q : ℚ) - 1) * ((W - L : ℕ) : ℚ) * r := min_le_right _ _
    have hm_nn : 0 ≤ m := by
      apply le_min
      · positivity
      · have hQ1 : (0 : ℚ) ≤ (Q : ℚ) - 1 := by
          have : (1 : ℚ) ≤ (Q : ℚ) := by exact_mod_cast (by omega : 1 ≤ Q)
          linarith
        positivity
    have hA_le : ((L - S : ℕ) : ℚ) / r ≤ (k : ℚ) / r := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hr)
      exact_mod_cast (by omega : L - S ≤ k)
    have hB_le : ((Q : ℚ) - 1) * ((W - L : ℕ) : ℚ) * r ≤
        ((Q : ℚ) - 1) * ((W - k : ℕ) : ℚ) * r := by
      have hQ1 : (0 : ℚ) ≤ (Q : ℚ) - 1 := by
        have : (1 : ℚ) ≤ (Q : ℚ) := by exact_mod_cast (by omega : 1 ≤ Q)
        linarith
      have hWle : ((W - L : ℕ) : ℚ) ≤ ((W - k : ℕ) : ℚ) := by
        exact_mod_cast (by omega : W - L ≤ W - k)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWle hQ1) (le_of_lt hr)
    have hterm1 : m * (((t - 1) * (S + 2 - t) : ℕ) : ℚ) ≤
        (k : ℚ) / r * (((t - 1) * (S + 2 - t) : ℕ) : ℚ) :=
      mul_le_mul_of_nonneg_right (le_trans hm_le_A hA_le) (Nat.cast_nonneg _)
    have hterm2 : m * (((t + 1) * (S - t) : ℕ) : ℚ) ≤
        ((Q : ℚ) - 1) * ((W - k : ℕ) : ℚ) * r * (((t + 1) * (S - t) : ℕ) : ℚ) :=
      mul_le_mul_of_nonneg_right (le_trans hm_le_B hB_le) (Nat.cast_nonneg _)
    have hnat_id : (t - 1) * (S + 2 - t) + (t + 1) * (S - t) + 2 = 2 * (t * (S + 1 - t)) := by
      zify [ht1, htS, show t ≤ S + 1 by omega, show t ≤ S + 2 by omega]
      ring
    have hq_id : (((t - 1) * (S + 2 - t) : ℕ) : ℚ) + (((t + 1) * (S - t) : ℕ) : ℚ) =
        2 * ((t * (S + 1 - t) : ℕ) : ℚ) - 2 := by
      have hcast : ((((t - 1) * (S + 2 - t) + (t + 1) * (S - t) + 2 : ℕ)) : ℚ) =
          (((2 * (t * (S + 1 - t)) : ℕ)) : ℚ) := by exact_mod_cast hnat_id
      push_cast at hcast ⊢
      linarith
    have hS_le_prod : (S : ℚ) ≤ ((t * (S + 1 - t) : ℕ) : ℚ) := by
      have hnat : S ≤ t * (S + 1 - t) := by
        zify [ht1, htS, show t ≤ S + 1 by omega]
        have hmul : (0 : ℤ) ≤ ((t : ℤ) - 1) * ((S : ℤ) - (t : ℤ)) :=
          mul_nonneg (by omega) (by omega)
        linarith [show ((t : ℤ) - 1) * ((S : ℤ) - (t : ℤ)) =
          (t : ℤ) * ((S : ℤ) + 1 - (t : ℤ)) - (S : ℤ) by ring]
      exact_mod_cast hnat
    have hS_pos : (0 : ℚ) < (S : ℚ) := Nat.cast_pos.mpr (by omega)
    have h2S : ((2 * S - 2 : ℕ) : ℚ) = 2 * (S : ℚ) - 2 := by
      have h2le : 2 ≤ 2 * S := by omega
      rw [Nat.cast_sub h2le]; push_cast; ring
    have hfac_le : (((2 * S - 2 : ℕ) : ℚ) / (S : ℚ)) * ((t * (S + 1 - t) : ℕ) : ℚ) ≤
        2 * ((t * (S + 1 - t) : ℕ) : ℚ) - 2 := by
      rw [h2S, div_mul_eq_mul_div, div_le_iff₀ hS_pos]
      nlinarith
    have hdiag_le : ((L - S : ℕ) : ℚ) * ((Q : ℚ) - 2) ≤ (k : ℚ) * ((Q : ℚ) - 2) := by
      have hQ2 : (0 : ℚ) ≤ (Q : ℚ) - 2 := by
        have : (2 : ℚ) ≤ (Q : ℚ) := by exact_mod_cast hQ
        linarith
      have hkle : ((L - S : ℕ) : ℚ) ≤ (k : ℚ) := by exact_mod_cast (by omega : L - S ≤ k)
      exact mul_le_mul_of_nonneg_right hkle hQ2
    have hprod_nn : (0 : ℚ) ≤ ((t * (S + 1 - t) : ℕ) : ℚ) := Nat.cast_nonneg _
    have hscaled :
        ((t * (S + 1 - t) : ℕ) : ℚ) ≤
          ((Q : ℚ) * (D : ℚ) - ((Q : ℚ) - 1) * (W : ℚ) + (k : ℚ) * ((Q : ℚ) - 2)) *
            ((t * (S + 1 - t) : ℕ) : ℚ) +
          (k : ℚ) / r * (((t - 1) * (S + 2 - t) : ℕ) : ℚ) +
          ((Q : ℚ) - 1) * ((W - k : ℕ) : ℚ) * r * (((t + 1) * (S - t) : ℕ) : ℚ) := by
      have hgap' : ((t * (S + 1 - t) : ℕ) : ℚ) ≤
          ((Q : ℚ) * (D : ℚ) - ((Q : ℚ) - 1) * (W : ℚ) + ((L - S : ℕ) : ℚ) * ((Q : ℚ) - 2) +
            (((2 * S - 2 : ℕ) : ℚ) / (S : ℚ)) * m) * ((t * (S + 1 - t) : ℕ) : ℚ) := by
        nlinarith
      have hm_comb :
          (((2 * S - 2 : ℕ) : ℚ) / (S : ℚ)) * m * ((t * (S + 1 - t) : ℕ) : ℚ) ≤
            m * ((((t - 1) * (S + 2 - t) : ℕ) : ℚ) + (((t + 1) * (S - t) : ℕ) : ℚ)) := by
        rw [hq_id]
        have := mul_le_mul_of_nonneg_left hfac_le hm_nn
        linarith
      have hdiag' := mul_le_mul_of_nonneg_right hdiag_le hprod_nn
      linarith
    have hmul := mul_le_mul_of_nonneg_right hscaled (le_of_lt hrt_pos)
    calc
      1 * (((t * (S + 1 - t) : ℕ) : ℚ) * r ^ t)
          = ((t * (S + 1 - t) : ℕ) : ℚ) * r ^ t := by ring
      _ ≤ _ := hmul
      _ = ((Q : ℚ) * (D : ℚ) - ((Q : ℚ) - 1) * (W : ℚ) + (k : ℚ) * ((Q : ℚ) - 2)) *
            (((t * (S + 1 - t) : ℕ) : ℚ) * r ^ t) +
          (k : ℚ) * ((((t - 1) * (S + 2 - t) : ℕ) : ℚ) * (r ^ t / r)) +
          ((Q : ℚ) - 1) * ((W - k : ℕ) : ℚ) *
            ((((t + 1) * (S - t) : ℕ) : ℚ) * (r ^ t * r)) := by ring
  · have hgk0 : tentG L S r k = 0 := by
      unfold tentG
      split_ifs with hc
      · exact absurd hc.1 hlt
      · rfl
    rw [hgk0, mul_zero, mul_zero, zero_add]
    have h1 : (0 : ℚ) ≤ if k = 0 then 0 else (k : ℚ) * tentG L S r (k - 1) := by
      split_ifs
      · exact le_refl 0
      · exact mul_nonneg (Nat.cast_nonneg k) (tentG_nonneg L S r hr (k - 1))
    have h2 : (0 : ℚ) ≤ ((Q : ℚ) - 1) * ((W - k : ℕ) : ℚ) * tentG L S r (k + 1) := by
      have hQ1 : (0 : ℚ) ≤ (Q : ℚ) - 1 := by
        have : (1 : ℚ) ≤ (Q : ℚ) := by exact_mod_cast (by omega : 1 ≤ Q)
        linarith
      exact mul_nonneg (mul_nonneg hQ1 (Nat.cast_nonneg _)) (tentG_nonneg L S r hr (k + 1))
    linarith

end SpectralGap

section CodeBound

lemma two_pow_ge_cubic (u : ℕ) (hu : 3 ≤ u) : u * (u - 1) * (u - 2) ≤ 6 * 2 ^ u := by
  induction u, hu using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    by_cases hm3 : m = 3
    · subst hm3; norm_num
    · by_cases hm4 : m = 4
      · subst hm4; norm_num
      · have hm5 : 5 ≤ m := by omega
        have hstep : (m + 1) * m * (m - 1) ≤ 2 * (m * (m - 1) * (m - 2)) := by
          zify [show 1 ≤ m by omega, show 2 ≤ m by omega]
          have h1 : (0 : ℤ) ≤ (m : ℤ) * ((m : ℤ) - 1) := mul_nonneg (by omega) (by omega)
          have h2 : (m : ℤ) + 1 ≤ 2 * ((m : ℤ) - 2) := by omega
          have hmul := mul_le_mul_of_nonneg_right h2 h1
          linarith
        calc
          (m + 1) * (m + 1 - 1) * (m + 1 - 2) = (m + 1) * m * (m - 1) := by
            have h1 : m + 1 - 1 = m := by omega
            have h2 : m + 1 - 2 = m - 1 := by omega
            rw [h1, h2]
          _ ≤ 2 * (m * (m - 1) * (m - 2)) := hstep
          _ ≤ 2 * (6 * 2 ^ m) := Nat.mul_le_mul_left 2 ih
          _ = 6 * 2 ^ (m + 1) := by rw [pow_succ]; ring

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

lemma one_step_code_bound {F : Type} [Fintype F] [DecidableEq F]
    (Q gd gn ln en S u0 : ℕ) (r p : ℚ)
    (hQeq : Fintype.card F = Q) (hQ : 2 ≤ Q)
    (hgd : 1 ≤ gd) (hln_le_gn : ln ≤ gn) (hen_le_gn : en ≤ gn)
    (hS : 1 ≤ S) (hSu0 : S ≤ ln * u0) (hu0_3 : 3 ≤ u0)
    (hr : 0 < r) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hbase : (1 + ((Q - 1 : ℕ) : ℚ) * p) ^ gn ≤
        (1 / 2 : ℚ) * p ^ ln * (Q : ℚ) ^ (gn - en))
    (hspec : ∀ u : ℕ, u0 ≤ u →
      (1 : ℚ) ≤ (Q : ℚ) * ((gd * u : ℕ) : ℚ) - ((Q : ℚ) - 1) * ((gn * u : ℕ) : ℚ) +
        ((ln * u - S : ℕ) : ℚ) * ((Q : ℚ) - 2) +
        (((2 * S - 2 : ℕ) : ℚ) / (S : ℚ)) *
          min (((ln * u - S : ℕ) : ℚ) / r) (((Q : ℚ) - 1) * (((gn - ln) * u : ℕ) : ℚ) * r))
    (h2u0 : 6 * Q * gd * (u0 + 1) < u0 * (u0 - 1) * (u0 - 2))
    (R n D : ℕ) (hn : 1 ≤ n) (hD_u0 : gd * u0 ≤ D)
    (hW_sing : gn * (D / gd) ≤ n + D - 1)
    (C : Finset (Fin R → F)) (hcard : C.card = Q ^ n)
    (hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → D ≤ hammingDist x y) :
    n + en * (D / gd) + 1 ≤ R := by
  set u : ℕ := D / gd
  have hu : u0 ≤ u := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hD_u0)
  have hD_ge : gd * u ≤ D := by
    have := Nat.mul_div_le D gd
    simpa [u, mul_comm] using this
  have hD_lt : D < gd * (u + 1) := by
    have := Nat.lt_div_mul_add (a := D) (b := gd) (by omega)
    dsimp [u]
    nlinarith
  have hD1 : 1 ≤ D := by nlinarith
  have hsing : n + D - 1 ≤ R :=
    singleton_bound R n D (by omega) hn hD1 C (by rw [hQeq]; exact hcard) hdist
  set W : ℕ := gn * u
  set L : ℕ := ln * u
  set E : ℕ := en * u
  have hWR : W ≤ R := le_trans hW_sing hsing
  have hLW : L ≤ W := Nat.mul_le_mul_right u hln_le_gn
  have hEW : E ≤ W := Nat.mul_le_mul_right u hen_le_gn
  have hSL : S ≤ L := le_trans hSu0 (Nat.mul_le_mul_left ln hu)
  have hWL_eq : W - L = (gn - ln) * u := by
    dsimp [W, L]; rw [Nat.sub_mul]
  have hWE_eq : W - E = (gn - en) * u := by
    dsimp [W, E]; rw [Nat.sub_mul]
  have hgap : (1 : ℚ) ≤ (Q : ℚ) * (D : ℚ) - ((Q : ℚ) - 1) * (W : ℚ) +
      ((L - S : ℕ) : ℚ) * ((Q : ℚ) - 2) +
      (((2 * S - 2 : ℕ) : ℚ) / (S : ℚ)) *
        min (((L - S : ℕ) : ℚ) / r) (((Q : ℚ) - 1) * ((W - L : ℕ) : ℚ) * r) := by
    have hsp := hspec u hu
    rw [hWL_eq]
    have hD_q : ((gd * u : ℕ) : ℚ) ≤ (D : ℚ) := by exact_mod_cast hD_ge
    have hQ_nn : (0 : ℚ) ≤ (Q : ℚ) := Nat.cast_nonneg Q
    nlinarith
  have hmrrw := PuncturedMRRW1.punctured_mrrw1 (F := F) (by omega) R W L D hWR hLW C hdist
    (tentG L S r) 1
    (tentG_nonneg L S r hr)
    (tentG_zero_of_gt L S r)
    (tentG_exists_pos L S r hS hSL hr)
    (by norm_num) (by norm_num)
    (by
      intro k hk
      simpa [hQeq] using tentG_spectral_gap Q W L D S r hQ hLW hS hSL hr hgap k hk)
  simp only [hQeq, mul_one] at hmrrw
  have hchern := chernoff_vol_bound Q W L hQ hLW p hp0 hp1
  have hpL_pos : (0 : ℚ) < p ^ L := pow_pos hp0 L
  have hcomb : (C.card : ℚ) * p ^ L ≤
      (Q : ℚ) ^ (R - W) * (Q : ℚ) * (D : ℚ) * (1 + ((Q - 1 : ℕ) : ℚ) * p) ^ W := by
    have hmul := mul_le_mul_of_nonneg_right hmrrw (le_of_lt hpL_pos)
    have hfac : (0 : ℚ) ≤ (Q : ℚ) ^ (R - W) * (Q : ℚ) * (D : ℚ) := by positivity
    calc
      (C.card : ℚ) * p ^ L
          ≤ (Q : ℚ) ^ (R - W) * (Q : ℚ) * (D : ℚ) *
              (∑ k ∈ Finset.range (L + 1), (Nat.choose W k : ℚ) * (((Q - 1 : ℕ) : ℚ) ^ k)) *
              p ^ L := hmul
      _ = (Q : ℚ) ^ (R - W) * (Q : ℚ) * (D : ℚ) *
              (p ^ L * ∑ k ∈ Finset.range (L + 1), (Nat.choose W k : ℚ) * (((Q - 1 : ℕ) : ℚ) ^ k)) := by ring
      _ ≤ (Q : ℚ) ^ (R - W) * (Q : ℚ) * (D : ℚ) * (1 + ((Q - 1 : ℕ) : ℚ) * p) ^ W :=
            mul_le_mul_of_nonneg_left hchern hfac
  have hbase_u : (1 + ((Q - 1 : ℕ) : ℚ) * p) ^ W ≤
      (1 / 2 : ℚ) ^ u * p ^ L * (Q : ℚ) ^ (W - E) := by
    have h1 : ((1 + ((Q - 1 : ℕ) : ℚ) * p) ^ gn) ^ u ≤
        ((1 / 2 : ℚ) * p ^ ln * (Q : ℚ) ^ (gn - en)) ^ u :=
      pow_le_pow_left₀ (by positivity) hbase u
    rw [← pow_mul, mul_pow, mul_pow, ← pow_mul, ← pow_mul] at h1
    simpa [W, L, hWE_eq] using h1
  have hcomb2 : (C.card : ℚ) * p ^ L ≤
      (Q : ℚ) ^ (R - E) * ((Q : ℚ) * (D : ℚ) * (1 / 2 : ℚ) ^ u) * p ^ L := by
    have hfac : (0 : ℚ) ≤ (Q : ℚ) ^ (R - W) * (Q : ℚ) * (D : ℚ) := by positivity
    have hpow_split : (Q : ℚ) ^ (R - W) * (Q : ℚ) ^ (W - E) = (Q : ℚ) ^ (R - E) := by
      rw [← pow_add]
      congr 1
      omega
    calc
      (C.card : ℚ) * p ^ L
          ≤ (Q : ℚ) ^ (R - W) * (Q : ℚ) * (D : ℚ) *
              ((1 / 2 : ℚ) ^ u * p ^ L * (Q : ℚ) ^ (W - E)) :=
            le_trans hcomb (mul_le_mul_of_nonneg_left hbase_u hfac)
      _ = ((Q : ℚ) ^ (R - W) * (Q : ℚ) ^ (W - E)) *
            ((Q : ℚ) * (D : ℚ) * (1 / 2 : ℚ) ^ u) * p ^ L := by ring
      _ = (Q : ℚ) ^ (R - E) * ((Q : ℚ) * (D : ℚ) * (1 / 2 : ℚ) ^ u) * p ^ L := by
            rw [hpow_split]
  have hC_le : (C.card : ℚ) ≤ (Q : ℚ) ^ (R - E) * ((Q : ℚ) * (D : ℚ) * (1 / 2 : ℚ) ^ u) :=
    le_of_mul_le_mul_right hcomb2 hpL_pos
  have hQD_lt_2u : Q * D < 2 ^ u := by
    have hcubic : u * (u - 1) * (u - 2) ≤ 6 * 2 ^ u := two_pow_ge_cubic u (by omega)
    have hmono : 6 * Q * gd * (u + 1) < u * (u - 1) * (u - 2) := by
      have hsub : 6 * Q * gd * (u0 + 1) < u0 * (u0 - 1) * (u0 - 2) := h2u0
      have hrat : (u + 1) * (u0 * (u0 - 1) * (u0 - 2)) ≤ (u0 + 1) * (u * (u - 1) * (u - 2)) := by
        zify [show 1 ≤ u0 by omega, show 2 ≤ u0 by omega, show 1 ≤ u by omega, show 2 ≤ u by omega]
        have hu_z : (u0 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu
        have h3_z : (3 : ℤ) ≤ (u0 : ℤ) := by exact_mod_cast hu0_3
        have h1 : ((u : ℤ) + 1) * (u0 : ℤ) ≤ ((u0 : ℤ) + 1) * (u : ℤ) := by
          linarith [show ((u : ℤ) + 1) * (u0 : ℤ) = (u : ℤ) * (u0 : ℤ) + (u0 : ℤ) by ring,
                    show ((u0 : ℤ) + 1) * (u : ℤ) = (u : ℤ) * (u0 : ℤ) + (u : ℤ) by ring]
        have h2 : ((u0 : ℤ) - 1) * ((u0 : ℤ) - 2) ≤ ((u : ℤ) - 1) * ((u : ℤ) - 2) :=
          mul_le_mul (by omega) (by omega) (by omega) (by omega)
        have hnn2 : (0 : ℤ) ≤ ((u0 : ℤ) - 1) * ((u0 : ℤ) - 2) := mul_nonneg (by omega) (by omega)
        have hnn1 : (0 : ℤ) ≤ ((u0 : ℤ) + 1) * (u : ℤ) := mul_nonneg (by omega) (by omega)
        have hmul := mul_le_mul h1 h2 hnn2 hnn1
        linarith [
          show (((u : ℤ) + 1) * (u0 : ℤ)) * (((u0 : ℤ) - 1) * ((u0 : ℤ) - 2)) =
            ((u : ℤ) + 1) * ((u0 : ℤ) * ((u0 : ℤ) - 1) * ((u0 : ℤ) - 2)) by ring,
          show (((u0 : ℤ) + 1) * (u : ℤ)) * (((u : ℤ) - 1) * ((u : ℤ) - 2)) =
            ((u0 : ℤ) + 1) * ((u : ℤ) * ((u : ℤ) - 1) * ((u : ℤ) - 2)) by ring]
      have h1 : (u + 1) * (6 * Q * gd * (u0 + 1)) < (u + 1) * (u0 * (u0 - 1) * (u0 - 2)) :=
        Nat.mul_lt_mul_of_pos_left hsub (by omega)
      have h2 : (u0 + 1) * (6 * Q * gd * (u + 1)) < (u0 + 1) * (u * (u - 1) * (u - 2)) := by
        have heq : (u0 + 1) * (6 * Q * gd * (u + 1)) = (u + 1) * (6 * Q * gd * (u0 + 1)) := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_left h2
    have hQD_le : Q * D < Q * (gd * (u + 1)) := Nat.mul_lt_mul_of_pos_left hD_lt (by omega)
    have h6 : 6 * (Q * D) < 6 * 2 ^ u := by
      calc 6 * (Q * D) < 6 * (Q * (gd * (u + 1))) := Nat.mul_lt_mul_of_pos_left hQD_le (by omega)
        _ = 6 * Q * gd * (u + 1) := by ring
        _ < u * (u - 1) * (u - 2) := hmono
        _ ≤ 6 * 2 ^ u := hcubic
    exact Nat.lt_of_mul_lt_mul_left h6
  have hsmall : (Q : ℚ) * (D : ℚ) * (1 / 2 : ℚ) ^ u < 1 := by
    have h2pos : (0 : ℚ) < (2 : ℚ) ^ u := by positivity
    have hQD_q : (Q : ℚ) * (D : ℚ) < (2 : ℚ) ^ u := by exact_mod_cast hQD_lt_2u
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_one h2pos]
    exact hQD_q
  have hQ_pos : (0 : ℚ) < (Q : ℚ) ^ (R - E) := by positivity
  have hC_lt : (Q : ℚ) ^ n < (Q : ℚ) ^ (R - E) := by
    have hCeq : (C.card : ℚ) = (Q : ℚ) ^ n := by exact_mod_cast hcard
    rw [← hCeq]
    calc
      (C.card : ℚ) ≤ (Q : ℚ) ^ (R - E) * ((Q : ℚ) * (D : ℚ) * (1 / 2 : ℚ) ^ u) := hC_le
      _ < (Q : ℚ) ^ (R - E) * 1 := mul_lt_mul_of_pos_left hsmall hQ_pos
      _ = (Q : ℚ) ^ (R - E) := mul_one _
  have hnat_lt : Q ^ n < Q ^ (R - E) := by exact_mod_cast hC_lt
  have hn_lt : n < R - E := (Nat.pow_lt_pow_iff_right (by omega : 1 < Q)).mp hnat_lt
  omega

end CodeBound

section PeelOff

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

omit [Fintype F] [DecidableEq F] in
lemma mul_right_inj {n : ℕ}
    (mul : (Fin n → F) → (Fin n → F) → (Fin n → F))
    (hadd : ∀ x y z m, mul x (fun j => y j + z j) m = mul x y m + mul x z m)
    (hsmul : ∀ c x y m, mul x (fun j => c * y j) m = c * mul x y m)
    (hzdf : ∀ x y, (∃ i, x i ≠ 0) → (∃ j, y j ≠ 0) → (∃ m, mul x y m ≠ 0))
    (x : Fin n → F) (hx : ∃ i, x i ≠ 0) :
    Function.Injective (mul x) := by
  intro y z hyz
  by_contra hne
  have hex : ∃ j, (fun j => y j + (-1 : F) * z j) j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    funext j
    have hj := hall j
    linear_combination hj
  obtain ⟨m, hm⟩ := hzdf x (fun j => y j + (-1 : F) * z j) hx hex
  have h0 : mul x (fun j => y j + (-1 : F) * z j) m = 0 := by
    rw [hadd, hsmul, hyz]
    ring
  exact hm h0

omit [DecidableEq F] in
lemma rank_ge_of_inj_map {n R : ℕ}
    (T : (Fin n → F) → (Fin n → F)) (hT : Function.Injective T)
    (f : Fin R → (Fin n → F) → F) (C : Fin R → Fin n → F)
    (hrep : ∀ y m, ∑ l : Fin R, f l y * C l m = T y m) :
    n ≤ R := by
  let g : (Fin n → F) → (Fin R → F) := fun y l => f l y
  have hginj : Function.Injective g := by
    intro y z hyz
    apply hT
    funext m
    rw [← hrep y m, ← hrep z m]
    apply Finset.sum_congr rfl
    intro l _
    have hfl : f l y = f l z := congr_fun hyz l
    rw [hfl]
  have hcard : Fintype.card (Fin n → F) ≤ Fintype.card (Fin R → F) :=
    Fintype.card_le_of_injective g hginj
  simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hcard
  have hQ : 1 < Fintype.card F := Fintype.one_lt_card
  exact (Nat.pow_le_pow_iff_right hQ).mp hcard

lemma linear_code_of_peel {n R D : ℕ} (hD : 1 ≤ D)
    (A : Fin R → Fin n → F)
    (hwt : ∀ u : Fin n → F, (∃ i, u i ≠ 0) →
      D ≤ (Finset.univ.filter fun l : Fin R => ∑ i : Fin n, A l i * u i ≠ 0).card) :
    ∃ C : Finset (Fin R → F),
      C.card = Fintype.card F ^ n ∧
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → D ≤ hammingDist x y) := by
  let phi : (Fin n → F) → (Fin R → F) := fun u l => ∑ i : Fin n, A l i * u i
  have hphi_sub : ∀ u v l, phi u l - phi v l = phi (fun i => u i - v i) l := by
    intro u v l
    dsimp [phi]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _; ring
  have hinj : Function.Injective phi := by
    intro u v huv
    by_contra hne
    have hex : ∃ i, (fun i => u i - v i) i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (funext fun i => sub_eq_zero.mp (hall i))
    have hcard := hwt (fun i => u i - v i) hex
    have hemp : (Finset.univ.filter fun l : Fin R => ∑ i : Fin n, A l i * (u i - v i) ≠ 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro l _
      push Not
      have h1 : phi (fun i => u i - v i) l = phi u l - phi v l := (hphi_sub u v l).symm
      rw [congr_fun huv l, sub_self] at h1
      exact h1
    rw [hemp, Finset.card_empty] at hcard
    omega
  refine ⟨Finset.univ.image phi, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    simp
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩
    have huv : u ≠ v := fun h => hxy (congrArg phi h)
    have hex : ∃ i, (fun i => u i - v i) i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact huv (funext fun i => sub_eq_zero.mp (hall i))
    have hd := hwt (fun i => u i - v i) hex
    have hfilt : (Finset.univ.filter fun l : Fin R => phi u l ≠ phi v l) =
        (Finset.univ.filter fun l : Fin R => ∑ i : Fin n, A l i * (u i - v i) ≠ 0) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : phi u l - phi v l = ∑ i : Fin n, A l i * (u i - v i) := hphi_sub u v l
      constructor
      · intro hne heq; exact hne (sub_eq_zero.mp (h1.trans heq))
      · intro hne heq; apply hne; rw [← h1, heq, sub_self]
    unfold hammingDist
    rw [hfilt]
    exact hd

omit [Fintype F] in
/-- Restrict a Fin R sum to the support S = {l | w l ≠ 0} via equivalence Fin S.card ≃ S. -/
lemma restrict_sum_to_support {R : ℕ} (w : Fin R → F) (g : Fin R → F) :
    let S : Finset (Fin R) := Finset.univ.filter (fun l => w l ≠ 0)
    ∃ e : Fin S.card ≃ {l : Fin R // l ∈ S},
      ∑ l : Fin R, w l * g l = ∑ j : Fin S.card, w (e j).1 * g (e j).1 := by
  intro S
  have hcard : Fintype.card {l : Fin R // l ∈ S} = S.card := Fintype.card_coe S
  let e : Fin S.card ≃ {l : Fin R // l ∈ S} := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨e, ?_⟩
  have h1 : ∑ l : Fin R, w l * g l = ∑ l ∈ S, w l * g l := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin R => w l ≠ 0)]
    have hzero : ∑ l ∈ Finset.univ.filter (fun l : Fin R => ¬ w l ≠ 0), w l * g l = 0 := by
      apply Finset.sum_eq_zero
      intro l hl
      have hw : w l = 0 := not_not.mp (Finset.mem_filter.mp hl).2
      rw [hw, zero_mul]
    rw [hzero, add_zero]
  rw [h1, ← Finset.sum_coe_sort S (fun l => w l * g l)]
  exact (Equiv.sum_comp e (fun x : {l : Fin R // l ∈ S} => w x.1 * g x.1)).symm

/-- Unified 5T and 6T lower bound given a one-step code bound. -/
lemma bounds_5T_6T {n : ℕ}
    (mul : (Fin n → F) → (Fin n → F) → (Fin n → F))
    (hadd : ∀ x y z m, mul x (fun j => y j + z j) m = mul x y m + mul x z m)
    (hsmul : ∀ c x y m, mul x (fun j => c * y j) m = c * mul x y m)
    (hzdf : ∀ x y, (∃ i, x i ≠ 0) → (∃ j, y j ≠ 0) → (∃ m, mul x y m ≠ 0))
    (D3 D4 D5 D6 : ℕ) (hn1 : 1 ≤ n) (hD3_1 : 1 ≤ D3) (hD4_1 : 1 ≤ D4) (hD5_1 : 1 ≤ D5)
    (hstep3 : ∀ R (C : Finset (Fin R → F)), C.card = Fintype.card F ^ n →
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → n ≤ hammingDist x y) → D3 ≤ R)
    (hstep4 : ∀ R (C : Finset (Fin R → F)), C.card = Fintype.card F ^ n →
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → D3 ≤ hammingDist x y) → D4 ≤ R)
    (hstep5 : ∀ R (C : Finset (Fin R → F)), C.card = Fintype.card F ^ n →
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → D4 ≤ hammingDist x y) → D5 ≤ R)
    (hstep6 : ∀ R (C : Finset (Fin R → F)), C.card = Fintype.card F ^ n →
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → D5 ≤ hammingDist x y) → D6 ≤ R) :
    (∀ R (A1 A2 A3 A4 C : Fin R → Fin n → F),
      (∀ x1 x2 x3 x4 m,
        ∑ l : Fin R, (∑ i, A1 l i * x1 i) * (∑ i, A2 l i * x2 i) *
          (∑ i, A3 l i * x3 i) * (∑ i, A4 l i * x4 i) * C l m =
          mul x1 (mul x2 (mul x3 x4)) m) → D5 ≤ R) ∧
    (∀ R (A1 A2 A3 A4 A5 C : Fin R → Fin n → F),
      (∀ x1 x2 x3 x4 x5 m,
        ∑ l : Fin R, (∑ i, A1 l i * x1 i) * (∑ i, A2 l i * x2 i) *
          (∑ i, A3 l i * x3 i) * (∑ i, A4 l i * x4 i) * (∑ i, A5 l i * x5 i) * C l m =
          mul x1 (mul x2 (mul x3 (mul x4 x5))) m) → D6 ≤ R) := by
  have h3T : ∀ (T : (Fin n → F) → (Fin n → F)), Function.Injective T →
      ∀ R (A1 A2 C : Fin R → Fin n → F),
      (∀ x1 x2 m, ∑ l : Fin R, (∑ i, A1 l i * x1 i) * (∑ i, A2 l i * x2 i) * C l m =
        T (mul x1 x2) m) → D3 ≤ R := by
    intro T hT R A1 A2 C hrep
    obtain ⟨Code, hcard, hdist⟩ := linear_code_of_peel hn1 A1 (fun u hu => by
      let w : Fin R → F := fun l => ∑ i, A1 l i * u i
      obtain ⟨e, _⟩ := restrict_sum_to_support w (fun _ => 0)
      set S : Finset (Fin R) := Finset.univ.filter (fun l => w l ≠ 0)
      have hrep' : ∀ x2 m,
          ∑ j : Fin S.card, (∑ i, A2 (e j).1 i * x2 i) * (w (e j).1 * C (e j).1 m) =
            T (mul u x2) m := by
        intro x2 m
        have hsum : ∑ l : Fin R, w l * ((∑ i, A2 l i * x2 i) * C l m) =
            ∑ j : Fin S.card, w (e j).1 * ((∑ i, A2 (e j).1 i * x2 i) * C (e j).1 m) := by
          have h1 : ∑ l : Fin R, w l * ((∑ i, A2 l i * x2 i) * C l m) =
              ∑ l ∈ S, w l * ((∑ i, A2 l i * x2 i) * C l m) := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin R => w l ≠ 0)]
            have h0 : ∑ l ∈ Finset.univ.filter (fun l : Fin R => ¬ w l ≠ 0),
                w l * ((∑ i, A2 l i * x2 i) * C l m) = 0 := by
              apply Finset.sum_eq_zero; intro l hl
              rw [not_not.mp (Finset.mem_filter.mp hl).2, zero_mul]
            rw [h0, add_zero]
          rw [h1, ← Finset.sum_coe_sort S]
          exact (Equiv.sum_comp e (fun x : {l : Fin R // l ∈ S} =>
            w x.1 * ((∑ i, A2 x.1 i * x2 i) * C x.1 m))).symm
        calc
          ∑ j : Fin S.card, (∑ i, A2 (e j).1 i * x2 i) * (w (e j).1 * C (e j).1 m)
              = ∑ j : Fin S.card, w (e j).1 * ((∑ i, A2 (e j).1 i * x2 i) * C (e j).1 m) := by
                apply Finset.sum_congr rfl; intro j _; ring
          _ = ∑ l : Fin R, w l * ((∑ i, A2 l i * x2 i) * C l m) := hsum.symm
          _ = ∑ l : Fin R, (∑ i, A1 l i * u i) * (∑ i, A2 l i * x2 i) * C l m := by
                apply Finset.sum_congr rfl; intro l _; dsimp [w]; ring
          _ = T (mul u x2) m := hrep u x2 m
      exact rank_ge_of_inj_map (fun x2 => T (mul u x2))
        (hT.comp (mul_right_inj mul hadd hsmul hzdf u hu))
        (fun j x2 => ∑ i, A2 (e j).1 i * x2 i)
        (fun j m => w (e j).1 * C (e j).1 m)
        hrep')
    exact hstep3 R Code hcard hdist
  have h4T : ∀ (T : (Fin n → F) → (Fin n → F)), Function.Injective T →
      ∀ R (A1 A2 A3 C : Fin R → Fin n → F),
      (∀ x1 x2 x3 m, ∑ l : Fin R, (∑ i, A1 l i * x1 i) * (∑ i, A2 l i * x2 i) *
        (∑ i, A3 l i * x3 i) * C l m = T (mul x1 (mul x2 x3)) m) → D4 ≤ R := by
    intro T hT R A1 A2 A3 C hrep
    obtain ⟨Code, hcard, hdist⟩ := linear_code_of_peel hD3_1 A1 (fun u hu => by
      let w : Fin R → F := fun l => ∑ i, A1 l i * u i
      obtain ⟨e, _⟩ := restrict_sum_to_support w (fun _ => 0)
      set S : Finset (Fin R) := Finset.univ.filter (fun l => w l ≠ 0)
      have hrep' : ∀ x2 x3 m,
          ∑ j : Fin S.card, (∑ i, A2 (e j).1 i * x2 i) * (∑ i, A3 (e j).1 i * x3 i) *
            (w (e j).1 * C (e j).1 m) = T (mul u (mul x2 x3)) m := by
        intro x2 x3 m
        have hsum : ∑ l : Fin R, w l * ((∑ i, A2 l i * x2 i) * (∑ i, A3 l i * x3 i) * C l m) =
            ∑ j : Fin S.card, w (e j).1 *
              ((∑ i, A2 (e j).1 i * x2 i) * (∑ i, A3 (e j).1 i * x3 i) * C (e j).1 m) := by
          have h1 : ∑ l : Fin R, w l * ((∑ i, A2 l i * x2 i) * (∑ i, A3 l i * x3 i) * C l m) =
              ∑ l ∈ S, w l * ((∑ i, A2 l i * x2 i) * (∑ i, A3 l i * x3 i) * C l m) := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin R => w l ≠ 0)]
            have h0 : ∑ l ∈ Finset.univ.filter (fun l : Fin R => ¬ w l ≠ 0),
                w l * ((∑ i, A2 l i * x2 i) * (∑ i, A3 l i * x3 i) * C l m) = 0 := by
              apply Finset.sum_eq_zero; intro l hl
              rw [not_not.mp (Finset.mem_filter.mp hl).2, zero_mul]
            rw [h0, add_zero]
          rw [h1, ← Finset.sum_coe_sort S]
          exact (Equiv.sum_comp e (fun x : {l : Fin R // l ∈ S} =>
            w x.1 * ((∑ i, A2 x.1 i * x2 i) * (∑ i, A3 x.1 i * x3 i) * C x.1 m))).symm
        calc
          ∑ j : Fin S.card, (∑ i, A2 (e j).1 i * x2 i) * (∑ i, A3 (e j).1 i * x3 i) *
              (w (e j).1 * C (e j).1 m)
              = ∑ j : Fin S.card, w (e j).1 *
                  ((∑ i, A2 (e j).1 i * x2 i) * (∑ i, A3 (e j).1 i * x3 i) * C (e j).1 m) := by
                apply Finset.sum_congr rfl; intro j _; ring
          _ = ∑ l : Fin R, w l * ((∑ i, A2 l i * x2 i) * (∑ i, A3 l i * x3 i) * C l m) := hsum.symm
          _ = ∑ l : Fin R, (∑ i, A1 l i * u i) * (∑ i, A2 l i * x2 i) *
                (∑ i, A3 l i * x3 i) * C l m := by
                apply Finset.sum_congr rfl; intro l _; dsimp [w]; ring
          _ = T (mul u (mul x2 x3)) m := hrep u x2 x3 m
      exact h3T (fun y => T (mul u y)) (hT.comp (mul_right_inj mul hadd hsmul hzdf u hu))
        S.card (fun j => A2 (e j).1) (fun j => A3 (e j).1) (fun j m => w (e j).1 * C (e j).1 m)
        hrep')
    exact hstep4 R Code hcard hdist
  have h5T : ∀ (T : (Fin n → F) → (Fin n → F)), Function.Injective T →
      ∀ R (A1 A2 A3 A4 C : Fin R → Fin n → F),
      (∀ x1 x2 x3 x4 m, ∑ l : Fin R, (∑ i, A1 l i * x1 i) * (∑ i, A2 l i * x2 i) *
        (∑ i, A3 l i * x3 i) * (∑ i, A4 l i * x4 i) * C l m =
        T (mul x1 (mul x2 (mul x3 x4))) m) → D5 ≤ R := by
    intro T hT R A1 A2 A3 A4 C hrep
    obtain ⟨Code, hcard, hdist⟩ := linear_code_of_peel hD4_1 A1 (fun u hu => by
      let w : Fin R → F := fun l => ∑ i, A1 l i * u i
      obtain ⟨e, _⟩ := restrict_sum_to_support w (fun _ => 0)
      set S : Finset (Fin R) := Finset.univ.filter (fun l => w l ≠ 0)
      have hrep' : ∀ x2 x3 x4 m,
          ∑ j : Fin S.card, (∑ i, A2 (e j).1 i * x2 i) * (∑ i, A3 (e j).1 i * x3 i) *
            (∑ i, A4 (e j).1 i * x4 i) * (w (e j).1 * C (e j).1 m) =
            T (mul u (mul x2 (mul x3 x4))) m := by
        intro x2 x3 x4 m
        have hsum : ∑ l : Fin R, w l * ((∑ i, A2 l i * x2 i) * (∑ i, A3 l i * x3 i) *
              (∑ i, A4 l i * x4 i) * C l m) =
            ∑ j : Fin S.card, w (e j).1 * ((∑ i, A2 (e j).1 i * x2 i) *
              (∑ i, A3 (e j).1 i * x3 i) * (∑ i, A4 (e j).1 i * x4 i) * C (e j).1 m) := by
          have h1 : ∑ l : Fin R, w l * ((∑ i, A2 l i * x2 i) * (∑ i, A3 l i * x3 i) *
                (∑ i, A4 l i * x4 i) * C l m) =
              ∑ l ∈ S, w l * ((∑ i, A2 l i * x2 i) * (∑ i, A3 l i * x3 i) *
                (∑ i, A4 l i * x4 i) * C l m) := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin R => w l ≠ 0)]
            have h0 : ∑ l ∈ Finset.univ.filter (fun l : Fin R => ¬ w l ≠ 0),
                w l * ((∑ i, A2 l i * x2 i) * (∑ i, A3 l i * x3 i) *
                  (∑ i, A4 l i * x4 i) * C l m) = 0 := by
              apply Finset.sum_eq_zero; intro l hl
              rw [not_not.mp (Finset.mem_filter.mp hl).2, zero_mul]
            rw [h0, add_zero]
          rw [h1, ← Finset.sum_coe_sort S]
          exact (Equiv.sum_comp e (fun x : {l : Fin R // l ∈ S} =>
            w x.1 * ((∑ i, A2 x.1 i * x2 i) * (∑ i, A3 x.1 i * x3 i) *
              (∑ i, A4 x.1 i * x4 i) * C x.1 m))).symm
        calc
          ∑ j : Fin S.card, (∑ i, A2 (e j).1 i * x2 i) * (∑ i, A3 (e j).1 i * x3 i) *
              (∑ i, A4 (e j).1 i * x4 i) * (w (e j).1 * C (e j).1 m)
              = ∑ j : Fin S.card, w (e j).1 * ((∑ i, A2 (e j).1 i * x2 i) *
                  (∑ i, A3 (e j).1 i * x3 i) * (∑ i, A4 (e j).1 i * x4 i) * C (e j).1 m) := by
                apply Finset.sum_congr rfl; intro j _; ring
          _ = ∑ l : Fin R, w l * ((∑ i, A2 l i * x2 i) * (∑ i, A3 l i * x3 i) *
                (∑ i, A4 l i * x4 i) * C l m) := hsum.symm
          _ = ∑ l : Fin R, (∑ i, A1 l i * u i) * (∑ i, A2 l i * x2 i) *
                (∑ i, A3 l i * x3 i) * (∑ i, A4 l i * x4 i) * C l m := by
                apply Finset.sum_congr rfl; intro l _; dsimp [w]; ring
          _ = T (mul u (mul x2 (mul x3 x4))) m := hrep u x2 x3 x4 m
      exact h4T (fun y => T (mul u y)) (hT.comp (mul_right_inj mul hadd hsmul hzdf u hu))
        S.card (fun j => A2 (e j).1) (fun j => A3 (e j).1) (fun j => A4 (e j).1)
        (fun j m => w (e j).1 * C (e j).1 m) hrep')
    exact hstep5 R Code hcard hdist
  refine ⟨h5T id Function.injective_id, ?_⟩
  intro R A1 A2 A3 A4 A5 C hrep
  obtain ⟨Code, hcard, hdist⟩ := linear_code_of_peel hD5_1 A1 (fun u hu => by
    let w : Fin R → F := fun l => ∑ i, A1 l i * u i
    obtain ⟨e, _⟩ := restrict_sum_to_support w (fun _ => 0)
    set S : Finset (Fin R) := Finset.univ.filter (fun l => w l ≠ 0)
    have hrep' : ∀ x2 x3 x4 x5 m,
        ∑ j : Fin S.card, (∑ i, A2 (e j).1 i * x2 i) * (∑ i, A3 (e j).1 i * x3 i) *
          (∑ i, A4 (e j).1 i * x4 i) * (∑ i, A5 (e j).1 i * x5 i) * (w (e j).1 * C (e j).1 m) =
          mul u (mul x2 (mul x3 (mul x4 x5))) m := by
      intro x2 x3 x4 x5 m
      have hsum : ∑ l : Fin R, w l * ((∑ i, A2 l i * x2 i) * (∑ i, A3 l i * x3 i) *
            (∑ i, A4 l i * x4 i) * (∑ i, A5 l i * x5 i) * C l m) =
          ∑ j : Fin S.card, w (e j).1 * ((∑ i, A2 (e j).1 i * x2 i) *
            (∑ i, A3 (e j).1 i * x3 i) * (∑ i, A4 (e j).1 i * x4 i) *
            (∑ i, A5 (e j).1 i * x5 i) * C (e j).1 m) := by
        have h1 : ∑ l : Fin R, w l * ((∑ i, A2 l i * x2 i) * (∑ i, A3 l i * x3 i) *
              (∑ i, A4 l i * x4 i) * (∑ i, A5 l i * x5 i) * C l m) =
            ∑ l ∈ S, w l * ((∑ i, A2 l i * x2 i) * (∑ i, A3 l i * x3 i) *
              (∑ i, A4 l i * x4 i) * (∑ i, A5 l i * x5 i) * C l m) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin R => w l ≠ 0)]
          have h0 : ∑ l ∈ Finset.univ.filter (fun l : Fin R => ¬ w l ≠ 0),
              w l * ((∑ i, A2 l i * x2 i) * (∑ i, A3 l i * x3 i) *
                (∑ i, A4 l i * x4 i) * (∑ i, A5 l i * x5 i) * C l m) = 0 := by
            apply Finset.sum_eq_zero; intro l hl
            rw [not_not.mp (Finset.mem_filter.mp hl).2, zero_mul]
          rw [h0, add_zero]
        rw [h1, ← Finset.sum_coe_sort S]
        exact (Equiv.sum_comp e (fun x : {l : Fin R // l ∈ S} =>
          w x.1 * ((∑ i, A2 x.1 i * x2 i) * (∑ i, A3 x.1 i * x3 i) *
            (∑ i, A4 x.1 i * x4 i) * (∑ i, A5 x.1 i * x5 i) * C x.1 m))).symm
      calc
        ∑ j : Fin S.card, (∑ i, A2 (e j).1 i * x2 i) * (∑ i, A3 (e j).1 i * x3 i) *
            (∑ i, A4 (e j).1 i * x4 i) * (∑ i, A5 (e j).1 i * x5 i) *
            (w (e j).1 * C (e j).1 m)
            = ∑ j : Fin S.card, w (e j).1 * ((∑ i, A2 (e j).1 i * x2 i) *
                (∑ i, A3 (e j).1 i * x3 i) * (∑ i, A4 (e j).1 i * x4 i) *
                (∑ i, A5 (e j).1 i * x5 i) * C (e j).1 m) := by
              apply Finset.sum_congr rfl; intro j _; ring
        _ = ∑ l : Fin R, w l * ((∑ i, A2 l i * x2 i) * (∑ i, A3 l i * x3 i) *
              (∑ i, A4 l i * x4 i) * (∑ i, A5 l i * x5 i) * C l m) := hsum.symm
        _ = ∑ l : Fin R, (∑ i, A1 l i * u i) * (∑ i, A2 l i * x2 i) *
              (∑ i, A3 l i * x3 i) * (∑ i, A4 l i * x4 i) *
              (∑ i, A5 l i * x5 i) * C l m := by
              apply Finset.sum_congr rfl; intro l _; dsimp [w]; ring
        _ = mul u (mul x2 (mul x3 (mul x4 x5))) m := hrep u x2 x3 x4 x5 m
    exact h5T (mul u) (mul_right_inj mul hadd hsmul hzdf u hu)
      S.card (fun j => A2 (e j).1) (fun j => A3 (e j).1) (fun j => A4 (e j).1)
      (fun j => A5 (e j).1) (fun j m => w (e j).1 * C (e j).1 m) hrep')
  exact hstep6 R Code hcard hdist

end PeelOff

end SuperGriesmerPMRRW1





theorem t_f37ba6d40611 :
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = 27 → ∀ (M R : Nat) (mul : (Fin (2 * M) → F) → (Fin (2 * M) → F) → (Fin (2 * M) → F)), (∀ (x y z : Fin (2 * M) → F) (m : Fin (2 * M)), mul x (fun j ↦ y j + z j) m = mul x y m + mul x z m) → (∀ (c : F) (x y : Fin (2 * M) → F) (m : Fin (2 * M)), mul x (fun j ↦ c * y j) m = c * mul x y m) → (∀ x y : Fin (2 * M) → F, (∃ i : Fin (2 * M), x i ≠ 0) → (∃ j : Fin (2 * M), y j ≠ 0) → (∃ m : Fin (2 * M), mul x y m ≠ 0)) → (25000 ≤ M → ∀ (A1 A2 A3 A4 C : Fin R → Fin (2 * M) → F), (∀ x1 x2 x3 x4 : Fin (2 * M) → F, ∀ m : Fin (2 * M), Finset.sum (Finset.univ : Finset (Fin R)) (fun l ↦ (Finset.sum (Finset.univ : Finset (Fin (2 * M))) (fun i ↦ A1 l i * x1 i)) * (Finset.sum (Finset.univ : Finset (Fin (2 * M))) (fun i ↦ A2 l i * x2 i)) * (Finset.sum (Finset.univ : Finset (Fin (2 * M))) (fun i ↦ A3 l i * x3 i)) * (Finset.sum (Finset.univ : Finset (Fin (2 * M))) (fun i ↦ A4 l i * x4 i)) * C l m) = mul x1 (mul x2 (mul x3 x4)) m) → 17 * M ≤ 2 * R) ∧ (500000 ≤ M → ∀ (A1 A2 A3 A4 A5 C : Fin R → Fin (2 * M) → F), (∀ x1 x2 x3 x4 x5 : Fin (2 * M) → F, ∀ m : Fin (2 * M), Finset.sum (Finset.univ : Finset (Fin R)) (fun l ↦ (Finset.sum (Finset.univ : Finset (Fin (2 * M))) (fun i ↦ A1 l i * x1 i)) * (Finset.sum (Finset.univ : Finset (Fin (2 * M))) (fun i ↦ A2 l i * x2 i)) * (Finset.sum (Finset.univ : Finset (Fin (2 * M))) (fun i ↦ A3 l i * x3 i)) * (Finset.sum (Finset.univ : Finset (Fin (2 * M))) (fun i ↦ A4 l i * x4 i)) * (Finset.sum (Finset.univ : Finset (Fin (2 * M))) (fun i ↦ A5 l i * x5 i)) * C l m) = mul x1 (mul x2 (mul x3 (mul x4 x5))) m) → 11 * M ≤ R) := by
  intro F _ _ _ hF M R mul hadd hsmul hzdf
  have hstep : ∀ (n D R' : ℕ) (Code : Finset (Fin R' → F)),
      50000 ≤ D → 1 ≤ n → 113 * (D / 100) ≤ n + D - 1 →
      Code.card = Fintype.card F ^ n →
      (∀ x ∈ Code, ∀ y ∈ Code, x ≠ y → D ≤ hammingDist x y) →
      n + 105 * (D / 100) + 1 ≤ R' := by
    intro n D R' Code hD_u0 hn1 hW_sing hcard hdist
    exact SuperGriesmerPMRRW1.one_step_code_bound
      27 100 113 3 105 10 500 (32 / 1000) (10 / 10000)
      hF (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
      (fun u hu => by
        have h1 : ((3 * u - 10 : ℕ) : ℚ) = 3 * (u : ℚ) - 10 := by
          have : 10 ≤ 3 * u := by omega
          rw [Nat.cast_sub this]; push_cast; ring
        have hu_q : (500 : ℚ) ≤ (u : ℚ) := by exact_mod_cast hu
        rw [h1]
        push_cast
        have hmin : (91.52 : ℚ) * (u : ℚ) - 312.5 ≤
            min ((3 * (u : ℚ) - 10) / (32 / 1000))
                (((27 : ℚ) - 1) * (110 * (u : ℚ)) * (32 / 1000)) := by
          apply le_min <;> linarith
        linarith)
      (by norm_num)
      R' n D hn1 hD_u0 hW_sing Code (by rw [← hF]; exact hcard) hdist
  constructor
  · intro hM A1 A2 A3 A4 C hrep
    let n := 2 * M
    let D3 := n + 105 * (n / 100) + 1
    let D4 := n + 105 * (D3 / 100) + 1
    let D5 := n + 105 * (D4 / 100) + 1
    let D6 := n + 105 * (D5 / 100) + 1
    have hb := SuperGriesmerPMRRW1.bounds_5T_6T (n := 2 * M) mul hadd hsmul hzdf D3 D4 D5 D6
      (by omega) (by omega) (by omega) (by omega)
      (fun R' Code hc hd => hstep n n R' Code (by omega) (by omega) (by omega) hc hd)
      (fun R' Code hc hd => hstep n D3 R' Code (by omega) (by omega) (by omega) hc hd)
      (fun R' Code hc hd => hstep n D4 R' Code (by omega) (by omega) (by omega) hc hd)
      (fun R' Code hc hd => hstep n D5 R' Code (by omega) (by omega) (by omega) hc hd)
    have hR := hb.1 R A1 A2 A3 A4 C hrep
    omega
  · intro hM A1 A2 A3 A4 A5 C hrep
    let n := 2 * M
    let D3 := n + 105 * (n / 100) + 1
    let D4 := n + 105 * (D3 / 100) + 1
    let D5 := n + 105 * (D4 / 100) + 1
    let D6 := n + 105 * (D5 / 100) + 1
    have hb := SuperGriesmerPMRRW1.bounds_5T_6T (n := 2 * M) mul hadd hsmul hzdf D3 D4 D5 D6
      (by omega) (by omega) (by omega) (by omega)
      (fun R' Code hc hd => hstep n n R' Code (by omega) (by omega) (by omega) hc hd)
      (fun R' Code hc hd => hstep n D3 R' Code (by omega) (by omega) (by omega) hc hd)
      (fun R' Code hc hd => hstep n D4 R' Code (by omega) (by omega) (by omega) hc hd)
      (fun R' Code hc hd => hstep n D5 R' Code (by omega) (by omega) (by omega) hc hd)
    have hR := hb.2 R A1 A2 A3 A4 A5 C hrep
    omega


theorem t_4e716afa1aeb :
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = 29 → ∀ (M R : Nat) (mul : (Fin (2 * M) → F) → (Fin (2 * M) → F) → (Fin (2 * M) → F)), (∀ (x y z : Fin (2 * M) → F) (m : Fin (2 * M)), mul x (fun j ↦ y j + z j) m = mul x y m + mul x z m) → (∀ (c : F) (x y : Fin (2 * M) → F) (m : Fin (2 * M)), mul x (fun j ↦ c * y j) m = c * mul x y m) → (∀ x y : Fin (2 * M) → F, (∃ i : Fin (2 * M), x i ≠ 0) → (∃ j : Fin (2 * M), y j ≠ 0) → (∃ m : Fin (2 * M), mul x y m ≠ 0)) → (50000 ≤ M → ∀ (A1 A2 A3 A4 C : Fin R → Fin (2 * M) → F), (∀ x1 x2 x3 x4 : Fin (2 * M) → F, ∀ m : Fin (2 * M), Finset.sum (Finset.univ : Finset (Fin R)) (fun l ↦ (Finset.sum (Finset.univ : Finset (Fin (2 * M))) (fun i ↦ A1 l i * x1 i)) * (Finset.sum (Finset.univ : Finset (Fin (2 * M))) (fun i ↦ A2 l i * x2 i)) * (Finset.sum (Finset.univ : Finset (Fin (2 * M))) (fun i ↦ A3 l i * x3 i)) * (Finset.sum (Finset.univ : Finset (Fin (2 * M))) (fun i ↦ A4 l i * x4 i)) * C l m) = mul x1 (mul x2 (mul x3 x4)) m) → 169 * M ≤ 20 * R) ∧ (200000 ≤ M → ∀ (A1 A2 A3 A4 A5 C : Fin R → Fin (2 * M) → F), (∀ x1 x2 x3 x4 x5 : Fin (2 * M) → F, ∀ m : Fin (2 * M), Finset.sum (Finset.univ : Finset (Fin R)) (fun l ↦ (Finset.sum (Finset.univ : Finset (Fin (2 * M))) (fun i ↦ A1 l i * x1 i)) * (Finset.sum (Finset.univ : Finset (Fin (2 * M))) (fun i ↦ A2 l i * x2 i)) * (Finset.sum (Finset.univ : Finset (Fin (2 * M))) (fun i ↦ A3 l i * x3 i)) * (Finset.sum (Finset.univ : Finset (Fin (2 * M))) (fun i ↦ A4 l i * x4 i)) * (Finset.sum (Finset.univ : Finset (Fin (2 * M))) (fun i ↦ A5 l i * x5 i)) * C l m) = mul x1 (mul x2 (mul x3 (mul x4 x5))) m) → 109 * M ≤ 10 * R) := by
  intro F _ _ _ hF M R mul hadd hsmul hzdf
  have hstep : ∀ (n D R' : ℕ) (Code : Finset (Fin R' → F)),
      100000 ≤ D → 1 ≤ n → 115 * (D / 100) ≤ n + D - 1 →
      Code.card = Fintype.card F ^ n →
      (∀ x ∈ Code, ∀ y ∈ Code, x ≠ y → D ≤ hammingDist x y) →
      n + 105 * (D / 100) + 1 ≤ R' := by
    intro n D R' Code hD_u0 hn1 hW_sing hcard hdist
    exact SuperGriesmerPMRRW1.one_step_code_bound
      29 100 115 4 105 30 1000 (36 / 1000) (13 / 10000)
      hF (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
      (fun u hu => by
        have h1 : ((4 * u - 30 : ℕ) : ℚ) = 4 * (u : ℚ) - 30 := by
          have : 30 ≤ 4 * u := by omega
          rw [Nat.cast_sub this]; push_cast; ring
        have hu_q : (1000 : ℚ) ≤ (u : ℚ) := by exact_mod_cast hu
        rw [h1]
        push_cast
        have hmin : (111 : ℚ) * (u : ℚ) - 834 ≤
            min ((4 * (u : ℚ) - 30) / (36 / 1000))
                (((29 : ℚ) - 1) * (111 * (u : ℚ)) * (36 / 1000)) := by
          apply le_min <;> linarith
        linarith)
      (by norm_num)
      R' n D hn1 hD_u0 hW_sing Code (by rw [← hF]; exact hcard) hdist
  constructor
  · intro hM A1 A2 A3 A4 C hrep
    let n := 2 * M
    let D3 := n + 105 * (n / 100) + 1
    let D4 := n + 105 * (D3 / 100) + 1
    let D5 := n + 105 * (D4 / 100) + 1
    let D6 := n + 105 * (D5 / 100) + 1
    have hb := SuperGriesmerPMRRW1.bounds_5T_6T (n := 2 * M) mul hadd hsmul hzdf D3 D4 D5 D6
      (by omega) (by omega) (by omega) (by omega)
      (fun R' Code hc hd => hstep n n R' Code (by omega) (by omega) (by omega) hc hd)
      (fun R' Code hc hd => hstep n D3 R' Code (by omega) (by omega) (by omega) hc hd)
      (fun R' Code hc hd => hstep n D4 R' Code (by omega) (by omega) (by omega) hc hd)
      (fun R' Code hc hd => hstep n D5 R' Code (by omega) (by omega) (by omega) hc hd)
    have hR := hb.1 R A1 A2 A3 A4 C hrep
    omega
  · intro hM A1 A2 A3 A4 A5 C hrep
    let n := 2 * M
    let D3 := n + 105 * (n / 100) + 1
    let D4 := n + 105 * (D3 / 100) + 1
    let D5 := n + 105 * (D4 / 100) + 1
    let D6 := n + 105 * (D5 / 100) + 1
    have hb := SuperGriesmerPMRRW1.bounds_5T_6T (n := 2 * M) mul hadd hsmul hzdf D3 D4 D5 D6
      (by omega) (by omega) (by omega) (by omega)
      (fun R' Code hc hd => hstep n n R' Code (by omega) (by omega) (by omega) hc hd)
      (fun R' Code hc hd => hstep n D3 R' Code (by omega) (by omega) (by omega) hc hd)
      (fun R' Code hc hd => hstep n D4 R' Code (by omega) (by omega) (by omega) hc hd)
      (fun R' Code hc hd => hstep n D5 R' Code (by omega) (by omega) (by omega) hc hd)
    have hR := hb.2 R A1 A2 A3 A4 A5 C hrep
    omega


theorem t_63d79e9b2e1b :
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = 31 → ∀ (M R : Nat) (mul : (Fin (2 * M) → F) → (Fin (2 * M) → F) → (Fin (2 * M) → F)), (∀ (x y z : Fin (2 * M) → F) (m : Fin (2 * M)), mul x (fun j ↦ y j + z j) m = mul x y m + mul x z m) → (∀ (c : F) (x y : Fin (2 * M) → F) (m : Fin (2 * M)), mul x (fun j ↦ c * y j) m = c * mul x y m) → (∀ x y : Fin (2 * M) → F, (∃ i : Fin (2 * M), x i ≠ 0) → (∃ j : Fin (2 * M), y j ≠ 0) → (∃ m : Fin (2 * M), mul x y m ≠ 0)) → (500000 ≤ M → ∀ (A1 A2 A3 A4 C : Fin R → Fin (2 * M) → F), (∀ x1 x2 x3 x4 : Fin (2 * M) → F, ∀ m : Fin (2 * M), Finset.sum (Finset.univ : Finset (Fin R)) (fun l ↦ (Finset.sum (Finset.univ : Finset (Fin (2 * M))) (fun i ↦ A1 l i * x1 i)) * (Finset.sum (Finset.univ : Finset (Fin (2 * M))) (fun i ↦ A2 l i * x2 i)) * (Finset.sum (Finset.univ : Finset (Fin (2 * M))) (fun i ↦ A3 l i * x3 i)) * (Finset.sum (Finset.univ : Finset (Fin (2 * M))) (fun i ↦ A4 l i * x4 i)) * C l m) = mul x1 (mul x2 (mul x3 x4)) m) → 169 * M ≤ 20 * R) ∧ (500000 ≤ M → ∀ (A1 A2 A3 A4 A5 C : Fin R → Fin (2 * M) → F), (∀ x1 x2 x3 x4 x5 : Fin (2 * M) → F, ∀ m : Fin (2 * M), Finset.sum (Finset.univ : Finset (Fin R)) (fun l ↦ (Finset.sum (Finset.univ : Finset (Fin (2 * M))) (fun i ↦ A1 l i * x1 i)) * (Finset.sum (Finset.univ : Finset (Fin (2 * M))) (fun i ↦ A2 l i * x2 i)) * (Finset.sum (Finset.univ : Finset (Fin (2 * M))) (fun i ↦ A3 l i * x3 i)) * (Finset.sum (Finset.univ : Finset (Fin (2 * M))) (fun i ↦ A4 l i * x4 i)) * (Finset.sum (Finset.univ : Finset (Fin (2 * M))) (fun i ↦ A5 l i * x5 i)) * C l m) = mul x1 (mul x2 (mul x3 (mul x4 x5))) m) → 108 * M ≤ 10 * R) := by
  intro F _ _ _ hF M R mul hadd hsmul hzdf
  have hstep : ∀ (n D R' : ℕ) (Code : Finset (Fin R' → F)),
      1000000 ≤ D → 1 ≤ n → 57 * (D / 50) ≤ n + D - 1 →
      Code.card = Fintype.card F ^ n →
      (∀ x ∈ Code, ∀ y ∈ Code, x ≠ y → D ≤ hammingDist x y) →
      n + 52 * (D / 50) + 1 ≤ R' := by
    intro n D R' Code hD_u0 hn1 hW_sing hcard hdist
    exact SuperGriesmerPMRRW1.one_step_code_bound
      31 50 57 2 52 10 20000 (35 / 1000) (12 / 10000)
      hF (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
      (fun u hu => by
        have h1 : ((2 * u - 10 : ℕ) : ℚ) = 2 * (u : ℚ) - 10 := by
          have : 10 ≤ 2 * u := by omega
          rw [Nat.cast_sub this]; push_cast; ring
        have hu_q : (20000 : ℚ) ≤ (u : ℚ) := by exact_mod_cast hu
        rw [h1]
        push_cast
        have hmin : (57.14 : ℚ) * (u : ℚ) - 286 ≤
            min ((2 * (u : ℚ) - 10) / (35 / 1000))
                (((31 : ℚ) - 1) * (55 * (u : ℚ)) * (35 / 1000)) := by
          apply le_min <;> linarith
        linarith)
      (by norm_num)
      R' n D hn1 hD_u0 hW_sing Code (by rw [← hF]; exact hcard) hdist
  constructor
  · intro hM A1 A2 A3 A4 C hrep
    let n := 2 * M
    let D3 := n + 52 * (n / 50) + 1
    let D4 := n + 52 * (D3 / 50) + 1
    let D5 := n + 52 * (D4 / 50) + 1
    let D6 := n + 52 * (D5 / 50) + 1
    have hb := SuperGriesmerPMRRW1.bounds_5T_6T (n := 2 * M) mul hadd hsmul hzdf D3 D4 D5 D6
      (by omega) (by omega) (by omega) (by omega)
      (fun R' Code hc hd => hstep n n R' Code (by omega) (by omega) (by omega) hc hd)
      (fun R' Code hc hd => hstep n D3 R' Code (by omega) (by omega) (by omega) hc hd)
      (fun R' Code hc hd => hstep n D4 R' Code (by omega) (by omega) (by omega) hc hd)
      (fun R' Code hc hd => hstep n D5 R' Code (by omega) (by omega) (by omega) hc hd)
    have hR := hb.1 R A1 A2 A3 A4 C hrep
    omega
  · intro hM A1 A2 A3 A4 A5 C hrep
    let n := 2 * M
    let D3 := n + 52 * (n / 50) + 1
    let D4 := n + 52 * (D3 / 50) + 1
    let D5 := n + 52 * (D4 / 50) + 1
    let D6 := n + 52 * (D5 / 50) + 1
    have hb := SuperGriesmerPMRRW1.bounds_5T_6T (n := 2 * M) mul hadd hsmul hzdf D3 D4 D5 D6
      (by omega) (by omega) (by omega) (by omega)
      (fun R' Code hc hd => hstep n n R' Code (by omega) (by omega) (by omega) hc hd)
      (fun R' Code hc hd => hstep n D3 R' Code (by omega) (by omega) (by omega) hc hd)
      (fun R' Code hc hd => hstep n D4 R' Code (by omega) (by omega) (by omega) hc hd)
      (fun R' Code hc hd => hstep n D5 R' Code (by omega) (by omega) (by omega) hc hd)
    have hR := hb.2 R A1 A2 A3 A4 A5 C hrep
    omega


theorem t_234ebef96fc8 :
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = 32 → ∀ (M R : Nat) (mul : (Fin (2 * M) → F) → (Fin (2 * M) → F) → (Fin (2 * M) → F)), (∀ (x y z : Fin (2 * M) → F) (m : Fin (2 * M)), mul x (fun j ↦ y j + z j) m = mul x y m + mul x z m) → (∀ (c : F) (x y : Fin (2 * M) → F) (m : Fin (2 * M)), mul x (fun j ↦ c * y j) m = c * mul x y m) → (∀ x y : Fin (2 * M) → F, (∃ i : Fin (2 * M), x i ≠ 0) → (∃ j : Fin (2 * M), y j ≠ 0) → (∃ m : Fin (2 * M), mul x y m ≠ 0)) → (200000 ≤ M → ∀ (A1 A2 A3 A4 C : Fin R → Fin (2 * M) → F), (∀ x1 x2 x3 x4 : Fin (2 * M) → F, ∀ m : Fin (2 * M), Finset.sum (Finset.univ : Finset (Fin R)) (fun l ↦ (Finset.sum (Finset.univ : Finset (Fin (2 * M))) (fun i ↦ A1 l i * x1 i)) * (Finset.sum (Finset.univ : Finset (Fin (2 * M))) (fun i ↦ A2 l i * x2 i)) * (Finset.sum (Finset.univ : Finset (Fin (2 * M))) (fun i ↦ A3 l i * x3 i)) * (Finset.sum (Finset.univ : Finset (Fin (2 * M))) (fun i ↦ A4 l i * x4 i)) * C l m) = mul x1 (mul x2 (mul x3 x4)) m) → 42 * M ≤ 5 * R) ∧ (200000 ≤ M → ∀ (A1 A2 A3 A4 A5 C : Fin R → Fin (2 * M) → F), (∀ x1 x2 x3 x4 x5 : Fin (2 * M) → F, ∀ m : Fin (2 * M), Finset.sum (Finset.univ : Finset (Fin R)) (fun l ↦ (Finset.sum (Finset.univ : Finset (Fin (2 * M))) (fun i ↦ A1 l i * x1 i)) * (Finset.sum (Finset.univ : Finset (Fin (2 * M))) (fun i ↦ A2 l i * x2 i)) * (Finset.sum (Finset.univ : Finset (Fin (2 * M))) (fun i ↦ A3 l i * x3 i)) * (Finset.sum (Finset.univ : Finset (Fin (2 * M))) (fun i ↦ A4 l i * x4 i)) * (Finset.sum (Finset.univ : Finset (Fin (2 * M))) (fun i ↦ A5 l i * x5 i)) * C l m) = mul x1 (mul x2 (mul x3 (mul x4 x5))) m) → 107 * M ≤ 10 * R) := by
  intro F _ _ _ hF M R mul hadd hsmul hzdf
  have hstep : ∀ (n D R' : ℕ) (Code : Finset (Fin R' → F)),
      400000 ≤ D → 1 ≤ n → 57 * (D / 50) ≤ n + D - 1 →
      Code.card = Fintype.card F ^ n →
      (∀ x ∈ Code, ∀ y ∈ Code, x ≠ y → D ≤ hammingDist x y) →
      n + 52 * (D / 50) + 1 ≤ R' := by
    intro n D R' Code hD_u0 hn1 hW_sing hcard hdist
    exact SuperGriesmerPMRRW1.one_step_code_bound
      32 50 57 2 52 15 8000 (34 / 1000) (12 / 10000)
      hF (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
      (fun u hu => by
        have h1 : ((2 * u - 15 : ℕ) : ℚ) = 2 * (u : ℚ) - 15 := by
          have : 15 ≤ 2 * u := by omega
          rw [Nat.cast_sub this]; push_cast; ring
        have hu_q : (8000 : ℚ) ≤ (u : ℚ) := by exact_mod_cast hu
        rw [h1]
        push_cast
        have hmin : (57.97 : ℚ) * (u : ℚ) - 442 ≤
            min ((2 * (u : ℚ) - 15) / (34 / 1000))
                (((32 : ℚ) - 1) * (55 * (u : ℚ)) * (34 / 1000)) := by
          apply le_min <;> linarith
        linarith)
      (by norm_num)
      R' n D hn1 hD_u0 hW_sing Code (by rw [← hF]; exact hcard) hdist
  constructor
  · intro hM A1 A2 A3 A4 C hrep
    let n := 2 * M
    let D3 := n + 52 * (n / 50) + 1
    let D4 := n + 52 * (D3 / 50) + 1
    let D5 := n + 52 * (D4 / 50) + 1
    let D6 := n + 52 * (D5 / 50) + 1
    have hb := SuperGriesmerPMRRW1.bounds_5T_6T (n := 2 * M) mul hadd hsmul hzdf D3 D4 D5 D6
      (by omega) (by omega) (by omega) (by omega)
      (fun R' Code hc hd => hstep n n R' Code (by omega) (by omega) (by omega) hc hd)
      (fun R' Code hc hd => hstep n D3 R' Code (by omega) (by omega) (by omega) hc hd)
      (fun R' Code hc hd => hstep n D4 R' Code (by omega) (by omega) (by omega) hc hd)
      (fun R' Code hc hd => hstep n D5 R' Code (by omega) (by omega) (by omega) hc hd)
    have hR := hb.1 R A1 A2 A3 A4 C hrep
    omega
  · intro hM A1 A2 A3 A4 A5 C hrep
    let n := 2 * M
    let D3 := n + 52 * (n / 50) + 1
    let D4 := n + 52 * (D3 / 50) + 1
    let D5 := n + 52 * (D4 / 50) + 1
    let D6 := n + 52 * (D5 / 50) + 1
    have hb := SuperGriesmerPMRRW1.bounds_5T_6T (n := 2 * M) mul hadd hsmul hzdf D3 D4 D5 D6
      (by omega) (by omega) (by omega) (by omega)
      (fun R' Code hc hd => hstep n n R' Code (by omega) (by omega) (by omega) hc hd)
      (fun R' Code hc hd => hstep n D3 R' Code (by omega) (by omega) (by omega) hc hd)
      (fun R' Code hc hd => hstep n D4 R' Code (by omega) (by omega) (by omega) hc hd)
      (fun R' Code hc hd => hstep n D5 R' Code (by omega) (by omega) (by omega) hc hd)
    have hR := hb.2 R A1 A2 A3 A4 A5 C hrep
    omega

#print axioms t_f37ba6d40611
#print axioms t_4e716afa1aeb
#print axioms t_63d79e9b2e1b
#print axioms t_234ebef96fc8
