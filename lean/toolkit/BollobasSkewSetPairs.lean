import Mathlib

/-!
DMP / PDL IM Frame (1d3482ca423b — Bollobás Skew Set-Pairs Theorem, Frankl 1982 / Lovász 1977):
- COUNT: naturals n m a b; families A, B : Fin m → Finset (Fin n) with |A i| = a, |B i| = b,
  Disjoint (A i) (B i) for all i, and ¬ Disjoint (A i) (B j) whenever i.val + 1 ≤ j.val.
- Brick: BollobasSkewSetPairs (generalized Laplace expansion of (a+b)×(a+b) Vandermonde matrices
  along the first a rows, yielding an explicit triangularly-paired family of vectors in
  {s : Finset (Fin (a+b)) // s.card = a} → ℚ).
- Quoted source: hub task 1d3482ca423b statement ("BOLLOBAS SKEW SET-PAIRS THEOREM (classical,
  Bollobas 1965; skew form Frankl 1982 and Lovasz 1977 via exterior algebra) for da25e3bba96c:
  if A_i has a elements, B_i has b elements, A_i and B_i are disjoint for every i, and A_i meets
  B_j whenever i comes before j, then the number of pairs m is at most choose(a+b, a).").
- WHY-LINKS:
  (1) Moment-curve embedding: for each i, j : Fin m, enumerate A i and B j into Fin a → Fin n
      and Fin b → Fin n, and concatenate via Fin.addCases to v i j : Fin (a+b) → ℚ.
  (2) Vandermonde determinant: det(vandermonde (v i j)) ≠ 0 when Disjoint (A i) (B j) (since v i j
      is injective), and det(vandermonde (v i j)) = 0 when ¬ Disjoint (A i) (B j) (two equal rows).
  (3) Generalized Laplace expansion: every permutation σ of Fin (a+b) factors uniquely as
      τ s * (blockPerm σ₁ σ₂) where s is the a-element image of {0..a-1} under σ and τ s is the
      order-preserving shuffle onto s and sᶜ. Thus det M = ∑ s, sign(τ s) * det(M_{<a, s}) * det(M_{≥a, sᶜ}).
  (4) Triangular linear independence: setting U i s = det(M(i,·)_{<a, s}) and
      W j s = sign(τ s) * det(M(·,j)_{≥a, sᶜ}) gives ⟨U i, W i⟩ ≠ 0 and ⟨U i, W j⟩ = 0 for i < j.
      Taking the maximal index j with c j ≠ 0 in ∑ c i • U i = 0 and pairing with W j forces c j = 0.
  (5) Dimension bound: m = card (Fin m) ≤ finrank ℚ (SubA a b → ℚ) = card (SubA a b) = Nat.choose (a + b) a.
- TICKS: (1) -> (2) -> (3) -> (4) -> (5).
- BREAK: if the skew condition fails for one pair i < j, ⟨U i, W j⟩ can be nonzero and triangular
  elimination fails; if a + b > n and m ≥ 1, no disjoint (a, b)-pair exists anyway.
- WHERE doubts sit: none after leancheck PASS.
-/

namespace BollobasSkewSetPairs

open Finset Matrix Equiv

/-- The type of a-element subsets of Fin (a + b). -/
abbrev SubA (a b : ℕ) := {s : Finset (Fin (a + b)) // s.card = a}

lemma card_compl_subA {a b : ℕ} (s : SubA a b) : s.1ᶜ.card = b := by
  have h := Finset.card_compl s.1
  rw [Fintype.card_fin, s.2] at h
  omega

lemma card_subA (a b : ℕ) : Fintype.card (SubA a b) = Nat.choose (a + b) a := by
  have h1 : Fintype.card (SubA a b) =
      (Finset.powersetCard a (Finset.univ : Finset (Fin (a + b)))).card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun s => ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
        invFun := fun s => ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The order-preserving shuffle permutation mapping Fin a onto s and Fin b onto sᶜ. -/
noncomputable def shufflePerm {a b : ℕ} (s : SubA a b) : Perm (Fin (a + b)) :=
  let eA : Fin a ↪o Fin (a + b) := s.1.orderEmbOfFin s.2
  let eB : Fin b ↪o Fin (a + b) := s.1ᶜ.orderEmbOfFin (card_compl_subA s)
  Equiv.ofBijective (Fin.addCases (fun i => eA i) (fun j => eB j)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, rfl⟩
    intro x y
    refine Fin.addCases (fun i => ?_) (fun j => ?_) x
    · refine Fin.addCases (fun i' => ?_) (fun j' => ?_) y
      · intro hxy
        simp only [Fin.addCases_left] at hxy
        exact congrArg (Fin.castAdd b) (eA.injective hxy)
      · intro hxy
        simp only [Fin.addCases_left, Fin.addCases_right] at hxy
        have h1 : eA i ∈ s.1 := Finset.orderEmbOfFin_mem s.1 s.2 i
        have h2 : eB j' ∈ s.1ᶜ := Finset.orderEmbOfFin_mem s.1ᶜ (card_compl_subA s) j'
        rw [hxy] at h1
        exact absurd h1 (Finset.mem_compl.mp h2)
    · refine Fin.addCases (fun i' => ?_) (fun j' => ?_) y
      · intro hxy
        simp only [Fin.addCases_left, Fin.addCases_right] at hxy
        have h1 : eB j ∈ s.1ᶜ := Finset.orderEmbOfFin_mem s.1ᶜ (card_compl_subA s) j
        have h2 : eA i' ∈ s.1 := Finset.orderEmbOfFin_mem s.1 s.2 i'
        rw [← hxy] at h2
        exact absurd h2 (Finset.mem_compl.mp h1)
      · intro hxy
        simp only [Fin.addCases_right] at hxy
        exact congrArg (Fin.natAdd a) (eB.injective hxy))

lemma shufflePerm_castAdd {a b : ℕ} (s : SubA a b) (i : Fin a) :
    shufflePerm s (Fin.castAdd b i) = s.1.orderEmbOfFin s.2 i := by
  simp [shufflePerm]

lemma shufflePerm_natAdd {a b : ℕ} (s : SubA a b) (j : Fin b) :
    shufflePerm s (Fin.natAdd a j) = s.1ᶜ.orderEmbOfFin (card_compl_subA s) j := by
  simp [shufflePerm]

/-- Block-diagonal permutation on Fin (a + b) built from Perm (Fin a) and Perm (Fin b). -/
def blockPerm {a b : ℕ} (σ₁ : Perm (Fin a)) (σ₂ : Perm (Fin b)) : Perm (Fin (a + b)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr σ₁ σ₂).trans finSumFinEquiv)

lemma blockPerm_castAdd {a b : ℕ} (σ₁ : Perm (Fin a)) (σ₂ : Perm (Fin b)) (i : Fin a) :
    blockPerm σ₁ σ₂ (Fin.castAdd b i) = Fin.castAdd b (σ₁ i) := by
  simp [blockPerm, finSumFinEquiv_symm_apply_castAdd]

lemma blockPerm_natAdd {a b : ℕ} (σ₁ : Perm (Fin a)) (σ₂ : Perm (Fin b)) (j : Fin b) :
    blockPerm σ₁ σ₂ (Fin.natAdd a j) = Fin.natAdd a (σ₂ j) := by
  simp [blockPerm, finSumFinEquiv_symm_apply_natAdd]

lemma sign_blockPerm {a b : ℕ} (σ₁ : Perm (Fin a)) (σ₂ : Perm (Fin b)) :
    Perm.sign (blockPerm σ₁ σ₂) = Perm.sign σ₁ * Perm.sign σ₂ := by
  have h1 : blockPerm σ₁ σ₂ = Equiv.permCongr finSumFinEquiv (Equiv.sumCongr σ₁ σ₂) := by
    ext x
    rfl
  rw [h1, Perm.sign_permCongr, Perm.sign_sumCongr]

/-- Bijection between (SubA a b × Perm (Fin a) × Perm (Fin b)) and Perm (Fin (a + b)). -/
noncomputable def permDecomp {a b : ℕ} :
    (SubA a b × Perm (Fin a) × Perm (Fin b)) ≃ Perm (Fin (a + b)) :=
  Equiv.ofBijective
    (fun ⟨s, σ₁, σ₂⟩ => shufflePerm s * blockPerm σ₁ σ₂)
    (by
      rw [Fintype.bijective_iff_injective_and_card]
      constructor
      · intro ⟨s, σ₁, σ₂⟩ ⟨s', σ₁', σ₂'⟩ h
        have hs : s = s' := by
          apply Subtype.ext
          ext x
          constructor
          · intro hx
            obtain ⟨i, hi⟩ := (Finset.range_orderEmbOfFin s.1 s.2).symm.subset hx
            have hval := Equiv.Perm.congr_fun h (Fin.castAdd b (σ₁⁻¹ i))
            simp only [Perm.coe_mul, Function.comp_apply, blockPerm_castAdd,
              Perm.inv_def, Equiv.apply_symm_apply, shufflePerm_castAdd] at hval
            rw [← hi, hval]
            exact Finset.orderEmbOfFin_mem s'.1 s'.2 _
          · intro hx
            obtain ⟨i, hi⟩ := (Finset.range_orderEmbOfFin s'.1 s'.2).symm.subset hx
            have hval := Equiv.Perm.congr_fun h (Fin.castAdd b (σ₁'⁻¹ i))
            simp only [Perm.coe_mul, Function.comp_apply, blockPerm_castAdd,
              Perm.inv_def, Equiv.apply_symm_apply, shufflePerm_castAdd] at hval
            rw [← hi, ← hval]
            exact Finset.orderEmbOfFin_mem s.1 s.2 _
        subst hs
        have hblk : blockPerm σ₁ σ₂ = blockPerm σ₁' σ₂' := mul_left_cancel h
        have h1 : σ₁ = σ₁' := by
          apply Equiv.ext
          intro i
          have := Equiv.Perm.congr_fun hblk (Fin.castAdd b i)
          simp only [blockPerm_castAdd] at this
          exact Fin.castAdd_injective a b this
        have h2 : σ₂ = σ₂' := by
          apply Equiv.ext
          intro j
          have := Equiv.Perm.congr_fun hblk (Fin.natAdd a j)
          simp only [blockPerm_natAdd] at this
          exact Fin.natAdd_injective b a this
        rw [h1, h2]
      · simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, card_subA]
        have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
        simp only [Nat.add_sub_cancel_left] at this
        linarith)

/-- Generalized Laplace expansion of an (a+b) × (a+b) determinant along the first a rows. -/
lemma det_laplace_blocks {a b : ℕ} (M : Matrix (Fin (a + b)) (Fin (a + b)) ℚ) :
    M.det = ∑ s : SubA a b,
      ((Perm.sign (shufflePerm s) : ℤ) : ℚ) *
      (M.submatrix (Fin.castAdd b) (s.1.orderEmbOfFin s.2)).det *
      (M.submatrix (Fin.natAdd a) (s.1ᶜ.orderEmbOfFin (card_compl_subA s))).det := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  rw [← Equiv.sum_comp permDecomp]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type]
  have hterm : ∀ (σ₁ : Perm (Fin a)) (σ₂ : Perm (Fin b)),
      (Perm.sign (permDecomp (s, σ₁, σ₂)) : ℤ) •
        (∏ k : Fin (a + b), M.transpose (permDecomp (s, σ₁, σ₂) k) k) =
      ((Perm.sign (shufflePerm s) : ℤ) : ℚ) *
        (((Perm.sign σ₁ : ℤ) : ℚ) * ∏ i : Fin a, M (Fin.castAdd b i) (s.1.orderEmbOfFin s.2 (σ₁ i))) *
        (((Perm.sign σ₂ : ℤ) : ℚ) * ∏ j : Fin b, M (Fin.natAdd a j) (s.1ᶜ.orderEmbOfFin (card_compl_subA s) (σ₂ j))) := by
    intro σ₁ σ₂
    change ((Perm.sign (shufflePerm s * blockPerm σ₁ σ₂) : ℤ) : ℚ) *
        (∏ k : Fin (a + b), M k ((shufflePerm s * blockPerm σ₁ σ₂) k)) = _
    rw [map_mul, sign_blockPerm, Units.val_mul, Units.val_mul, Int.cast_mul, Int.cast_mul]
    rw [Fin.prod_univ_add]
    simp only [Perm.coe_mul, Function.comp_apply, blockPerm_castAdd, blockPerm_natAdd,
      shufflePerm_castAdd, shufflePerm_natAdd]
    ring
  simp_rw [Units.smul_def, hterm]
  have hfactor : ∀ (c : ℚ) (f : Perm (Fin a) → ℚ) (g : Perm (Fin b) → ℚ),
      (∑ σ₁ : Perm (Fin a), ∑ σ₂ : Perm (Fin b), c * f σ₁ * g σ₂) =
      c * (∑ σ₁ : Perm (Fin a), f σ₁) * (∑ σ₂ : Perm (Fin b), g σ₂) := by
    intro c f g
    calc (∑ σ₁ : Perm (Fin a), ∑ σ₂ : Perm (Fin b), c * f σ₁ * g σ₂)
        = ∑ σ₁ : Perm (Fin a), (c * f σ₁) * (∑ σ₂ : Perm (Fin b), g σ₂) := by
            refine Finset.sum_congr rfl fun σ₁ _ => (Finset.mul_sum _ _ _).symm
      _ = (∑ σ₁ : Perm (Fin a), c * f σ₁) * (∑ σ₂ : Perm (Fin b), g σ₂) :=
            (Finset.sum_mul _ _ _).symm
      _ = c * (∑ σ₁ : Perm (Fin a), f σ₁) * (∑ σ₂ : Perm (Fin b), g σ₂) := by
            rw [← Finset.mul_sum]
  rw [hfactor]
  congr 1
  · congr 1
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ₁ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply, Matrix.submatrix_apply]
  · rw [← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ₂ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply, Matrix.submatrix_apply]

end BollobasSkewSetPairs

/-- Bollobás Skew Set-Pairs Theorem (Frankl 1982 / Lovász 1977). -/
theorem bollobas_skew_set_pairs :
    ∀ (n m a b : ℕ) (A B : Fin m → Finset (Fin n)),
      (∀ i, (A i).card = a) →
      (∀ i, (B i).card = b) →
      (∀ i, Disjoint (A i) (B i)) →
      (∀ i j : Fin m, i.val + 1 ≤ j.val → ¬ Disjoint (A i) (B j)) →
      m ≤ Nat.choose (a + b) a := by
  intro n m a b A B hA hB hdisj hskew
  open BollobasSkewSetPairs in
  let fA : Fin m → Fin a → Fin n := fun i r => ((Finset.equivFinOfCardEq (hA i)).symm r).val
  let fB : Fin m → Fin b → Fin n := fun j r => ((Finset.equivFinOfCardEq (hB j)).symm r).val
  let v : Fin m → Fin m → Fin (a + b) → ℚ := fun i j =>
    Fin.addCases (fun r : Fin a => ((fA i r).val : ℚ)) (fun r : Fin b => ((fB j r).val : ℚ))
  let U : Fin m → SubA a b → ℚ := fun i s =>
    ((Matrix.vandermonde (v i i)).submatrix (Fin.castAdd b) (s.1.orderEmbOfFin s.2)).det
  let W : Fin m → SubA a b → ℚ := fun j s =>
    ((Equiv.Perm.sign (shufflePerm s) : ℤ) : ℚ) *
      ((Matrix.vandermonde (v j j)).submatrix (Fin.natAdd a) (s.1ᶜ.orderEmbOfFin (card_compl_subA s))).det
  have hdot : ∀ i j : Fin m, ∑ s : SubA a b, U i s * W j s = (Matrix.vandermonde (v i j)).det := by
    intro i j
    rw [det_laplace_blocks (Matrix.vandermonde (v i j))]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hsubA : (Matrix.vandermonde (v i j)).submatrix (Fin.castAdd b) (s.1.orderEmbOfFin s.2) =
        (Matrix.vandermonde (v i i)).submatrix (Fin.castAdd b) (s.1.orderEmbOfFin s.2) := by
      ext r c
      simp [Matrix.submatrix_apply, Matrix.vandermonde_apply, v]
    have hsubB : (Matrix.vandermonde (v i j)).submatrix (Fin.natAdd a) (s.1ᶜ.orderEmbOfFin (card_compl_subA s)) =
        (Matrix.vandermonde (v j j)).submatrix (Fin.natAdd a) (s.1ᶜ.orderEmbOfFin (card_compl_subA s)) := by
      ext r c
      simp [Matrix.submatrix_apply, Matrix.vandermonde_apply, v]
    rw [hsubA, hsubB]
    dsimp only [U, W]
    ring
  have hdiag : ∀ i : Fin m, ∑ s : SubA a b, U i s * W i s ≠ 0 := by
    intro i
    rw [hdot i i, Matrix.det_vandermonde]
    apply Finset.prod_ne_zero_iff.mpr
    intro r _
    apply Finset.prod_ne_zero_iff.mpr
    intro c hc
    have hrc : r ≠ c := ne_of_lt (Finset.mem_Ioi.mp hc)
    refine sub_ne_zero.mpr (fun heq => hrc ?_)
    have hvinj : Function.Injective (v i i) := by
      intro x y
      refine Fin.addCases (fun r₁ => ?_) (fun r₂ => ?_) x
      · refine Fin.addCases (fun c₁ => ?_) (fun c₂ => ?_) y
        · intro hxy
          simp only [v, Fin.addCases_left, Nat.cast_inj] at hxy
          have : fA i r₁ = fA i c₁ := Fin.ext hxy
          have hsub : (Finset.equivFinOfCardEq (hA i)).symm r₁ = (Finset.equivFinOfCardEq (hA i)).symm c₁ :=
            Subtype.ext this
          exact congrArg (Fin.castAdd b) ((Finset.equivFinOfCardEq (hA i)).symm.injective hsub)
        · intro hxy
          simp only [v, Fin.addCases_left, Fin.addCases_right, Nat.cast_inj] at hxy
          have hmemA : fA i r₁ ∈ A i := ((Finset.equivFinOfCardEq (hA i)).symm r₁).2
          have hmemB : fB i c₂ ∈ B i := ((Finset.equivFinOfCardEq (hB i)).symm c₂).2
          have heq' : fA i r₁ = fB i c₂ := Fin.ext hxy
          rw [heq'] at hmemA
          exact absurd hmemA (Finset.disjoint_right.mp (hdisj i) hmemB)
      · refine Fin.addCases (fun c₁ => ?_) (fun c₂ => ?_) y
        · intro hxy
          simp only [v, Fin.addCases_left, Fin.addCases_right, Nat.cast_inj] at hxy
          have hmemB : fB i r₂ ∈ B i := ((Finset.equivFinOfCardEq (hB i)).symm r₂).2
          have hmemA : fA i c₁ ∈ A i := ((Finset.equivFinOfCardEq (hA i)).symm c₁).2
          have heq' : fB i r₂ = fA i c₁ := Fin.ext hxy
          rw [heq'] at hmemB
          exact absurd hmemB (Finset.disjoint_left.mp (hdisj i) hmemA)
        · intro hxy
          simp only [v, Fin.addCases_right, Nat.cast_inj] at hxy
          have : fB i r₂ = fB i c₂ := Fin.ext hxy
          have hsub : (Finset.equivFinOfCardEq (hB i)).symm r₂ = (Finset.equivFinOfCardEq (hB i)).symm c₂ :=
            Subtype.ext this
          exact congrArg (Fin.natAdd a) ((Finset.equivFinOfCardEq (hB i)).symm.injective hsub)
    exact (hvinj heq).symm
  have hoff : ∀ i j : Fin m, i.val + 1 ≤ j.val → ∑ s : SubA a b, U i s * W j s = 0 := by
    intro i j hij
    rw [hdot i j]
    have hnd := hskew i j hij
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨x, hxA, hxB⟩ := hnd
    let rA : Fin a := Finset.equivFinOfCardEq (hA i) ⟨x, hxA⟩
    let rB : Fin b := Finset.equivFinOfCardEq (hB j) ⟨x, hxB⟩
    have hne : Fin.castAdd b rA ≠ Fin.natAdd a rB := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
    have hrow : Matrix.vandermonde (v i j) (Fin.castAdd b rA) =
        Matrix.vandermonde (v i j) (Fin.natAdd a rB) := by
      ext k
      simp only [Matrix.vandermonde_apply, v, Fin.addCases_left, Fin.addCases_right, fA, fB, rA, rB,
        Equiv.symm_apply_apply]
    exact Matrix.det_zero_of_row_eq hne hrow
  have hli : LinearIndependent ℚ U := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    push Not at hne
    let S_nz : Finset (Fin m) := Finset.univ.filter (fun i => c i ≠ 0)
    have hS_ne : S_nz.Nonempty := by
      obtain ⟨i, hi⟩ := hne
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let j : Fin m := S_nz.max' hS_ne
    have hj_mem : j ∈ S_nz := Finset.max'_mem S_nz hS_ne
    have hj_nz : c j ≠ 0 := (Finset.mem_filter.mp hj_mem).2
    have hsum0 : ∑ s : SubA a b, (∑ i : Fin m, c i • U i) s * W j s = 0 := by
      rw [hc]
      simp
    have hswap : ∑ s : SubA a b, (∑ i : Fin m, c i • U i) s * W j s =
        ∑ i : Fin m, c i * ∑ s : SubA a b, U i s * W j s := by
      simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    rw [hswap] at hsum0
    have hsingle : ∑ i : Fin m, c i * ∑ s : SubA a b, U i s * W j s =
        c j * ∑ s : SubA a b, U j s * W j s := by
      refine Finset.sum_eq_single j ?_ (fun h => absurd (Finset.mem_univ j) h)
      intro i _ hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [hoff i j (Nat.succ_le_of_lt hlt), mul_zero]
      · have hci : c i = 0 := by
          by_contra hci_nz
          have hi_mem : i ∈ S_nz := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci_nz⟩
          have hle : i ≤ j := Finset.le_max' S_nz i hi_mem
          exact absurd hgt (not_lt.mpr hle)
        rw [hci, zero_mul]
    rw [hsingle] at hsum0
    exact mul_ne_zero hj_nz (hdiag j) hsum0
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_pi, card_subA] at hle
  exact hle

#print axioms bollobas_skew_set_pairs
