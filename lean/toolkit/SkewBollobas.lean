import Mathlib

/-!
# Skew Bollobás Theorem (Lovász 1977; Frankl 1982) — Row 47d3ee447532

DMP / PDL IM frame:
- COUNT: 4 stages (Vandermonde matrix M i j over ℚ; generalized Laplace expansion via
  permutation factorization Equiv.Perm (Fin (r + s)) ≃ Sub × Perm (Fin r) × Perm (Fin s);
  lower-triangular linear independence of a : Fin m → (Sub → ℚ); finrank dimension bound
  m ≤ Fintype.card Sub = Nat.choose (r + s) r).
- WHY-LINKS: Disjoint (A i) (B i) makes row indices of M i i pairwise distinct so
  Matrix.det_vandermonde ≠ 0; ¬ Disjoint (A i) (B j) for i < j gives two equal rows
  so Matrix.det_zero_of_row_eq = 0; the Laplace expansion factors (M i j).det as the inner
  product ∑ I : Sub, a i I * b j I in ℚ^Sub.
- TICKS: 4.
- BREAK FIRST: checked r = 0 or s = 0 (forces m ≤ 1 = Nat.choose (r+s) r, handled
  uniformly with no case split), m = 0 (0 ≤ choose), and n < r + s (m = 0 since no
  disjoint A i, B i of sizes r, s exist, also handled uniformly).
-/

namespace SkewBollobas

private abbrev Sub (r s : ℕ) := { I : Finset (Fin (r + s)) // I.card = r }

private lemma card_sub (r s : ℕ) : Fintype.card (Sub r s) = Nat.choose (r + s) r := by
  have h1 : Fintype.card (Sub r s) = ((Finset.univ : Finset (Fin (r + s))).powersetCard r).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext I
    simp [Finset.mem_powersetCard]
  rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma card_compl_sub {r s : ℕ} (I : Sub r s) : (I.1ᶜ : Finset (Fin (r + s))).card = s := by
  have h := Finset.card_compl I.1
  rw [Fintype.card_fin, I.2] at h
  omega

private noncomputable def eI {r s : ℕ} (I : Sub r s) : Fin r ≃ { y : Fin (r + s) // y ∈ I.1 } :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, I.2])).symm

private noncomputable def eIc {r s : ℕ} (I : Sub r s) : Fin s ≃ { y : Fin (r + s) // y ∉ I.1 } :=
  (Fintype.equivFinOfCardEq (by
    have h : Fintype.card { y : Fin (r + s) // y ∉ I.1 } = (I.1ᶜ : Finset (Fin (r + s))).card := by
      rw [Fintype.card_subtype]
      congr 1
      ext y
      simp
    rw [h, card_compl_sub I])).symm

private noncomputable def piShuffle {r s : ℕ} (I : Sub r s) : Equiv.Perm (Fin (r + s)) :=
  finSumFinEquiv.symm.trans (((eI I).sumCongr (eIc I)).trans (Equiv.sumCompl (· ∈ I.1)))

private lemma piShuffle_inl {r s : ℕ} (I : Sub r s) (p : Fin r) :
    piShuffle I (finSumFinEquiv (Sum.inl p)) = (eI I p).1 := by
  simp [piShuffle]

private lemma piShuffle_inr {r s : ℕ} (I : Sub r s) (q : Fin s) :
    piShuffle I (finSumFinEquiv (Sum.inr q)) = (eIc I q).1 := by
  simp [piShuffle]

private noncomputable def blockPerm {r s : ℕ} (τ₁ : Equiv.Perm (Fin r)) (τ₂ : Equiv.Perm (Fin s)) :
    Equiv.Perm (Fin (r + s)) :=
  finSumFinEquiv.symm.trans ((τ₁.sumCongr τ₂).trans finSumFinEquiv)

private lemma sign_sumCongr {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]
    (τ₁ : Equiv.Perm α) (τ₂ : Equiv.Perm β) :
    Equiv.Perm.sign (τ₁.sumCongr τ₂) = Equiv.Perm.sign τ₁ * Equiv.Perm.sign τ₂ := by
  have h1 : τ₁.sumCongr τ₂ = (τ₁.sumCongr (Equiv.refl β)) * ((Equiv.refl α).sumCongr τ₂) := by
    ext x
    cases x <;> simp
  rw [h1, map_mul]
  congr 1
  · let f : Equiv.Perm α →* Equiv.Perm (α ⊕ β) :=
      { toFun := fun σ => σ.sumCongr (Equiv.refl β)
        map_one' := by ext x; cases x <;> rfl
        map_mul' := fun σ₁ σ₂ => by ext x; cases x <;> rfl }
    clear h1
    change Equiv.Perm.sign (f τ₁) = Equiv.Perm.sign τ₁
    induction τ₁ using Equiv.Perm.swap_induction_on with
    | one => simp
    | swap_mul σ a b hab ih =>
      rw [map_mul, map_mul, map_mul, ih]
      congr 1
      have hswap : f (Equiv.swap a b) = Equiv.swap (Sum.inl a) (Sum.inl b) := by
        ext x
        cases x with
        | inl a' =>
          simp only [f, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.sumCongr_apply, Sum.map_inl]
          by_cases h1 : a' = a
          · subst h1; simp [Equiv.swap_apply_left]
          · by_cases h2 : a' = b
            · subst h2; simp [Equiv.swap_apply_right]
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
                  Equiv.swap_apply_of_ne_of_ne (by simp [h1]) (by simp [h2])]
        | inr b' =>
          simp [f, Equiv.swap_apply_of_ne_of_ne]
      rw [hswap, Equiv.Perm.sign_swap (by simp [hab]), Equiv.Perm.sign_swap hab]
  · let g : Equiv.Perm β →* Equiv.Perm (α ⊕ β) :=
      { toFun := fun σ => (Equiv.refl α).sumCongr σ
        map_one' := by ext x; cases x <;> rfl
        map_mul' := fun σ₁ σ₂ => by ext x; cases x <;> rfl }
    clear h1
    change Equiv.Perm.sign (g τ₂) = Equiv.Perm.sign τ₂
    induction τ₂ using Equiv.Perm.swap_induction_on with
    | one => simp
    | swap_mul σ a b hab ih =>
      rw [map_mul, map_mul, map_mul, ih]
      congr 1
      have hswap : g (Equiv.swap a b) = Equiv.swap (Sum.inr a) (Sum.inr b) := by
        ext x
        cases x with
        | inl a' =>
          simp [g, Equiv.swap_apply_of_ne_of_ne]
        | inr b' =>
          simp only [g, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.sumCongr_apply, Sum.map_inr]
          by_cases h1 : b' = a
          · subst h1; simp [Equiv.swap_apply_left]
          · by_cases h2 : b' = b
            · subst h2; simp [Equiv.swap_apply_right]
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
                  Equiv.swap_apply_of_ne_of_ne (by simp [h1]) (by simp [h2])]
      rw [hswap, Equiv.Perm.sign_swap (by simp [hab]), Equiv.Perm.sign_swap hab]

private lemma sign_blockPerm {r s : ℕ} (τ₁ : Equiv.Perm (Fin r)) (τ₂ : Equiv.Perm (Fin s)) :
    Equiv.Perm.sign (blockPerm τ₁ τ₂) = Equiv.Perm.sign τ₁ * Equiv.Perm.sign τ₂ := by
  have h : blockPerm τ₁ τ₂ = Equiv.permCongr finSumFinEquiv (τ₁.sumCongr τ₂) := rfl
  rw [h, Equiv.Perm.sign_permCongr, sign_sumCongr]

private noncomputable def permFactor {r s : ℕ} :
    (Sub r s × (Equiv.Perm (Fin r) × Equiv.Perm (Fin s))) ≃ Equiv.Perm (Fin (r + s)) :=
  Equiv.ofBijective
    (fun ⟨I, τ₁, τ₂⟩ => (blockPerm τ₁ τ₂).trans (piShuffle I))
    (by
      constructor
      · rintro ⟨I, τ₁, τ₂⟩ ⟨I', τ₁', τ₂'⟩ h
        have hI : I = I' := by
          apply Subtype.ext
          ext y
          constructor
          · intro hy
            let p : Fin r := (eI I).symm ⟨y, hy⟩
            have heq := Equiv.congr_fun h (finSumFinEquiv (Sum.inl (τ₁.symm p)))
            simp only [Equiv.trans_apply, blockPerm, Equiv.symm_apply_apply,
              Equiv.sumCongr_apply, Sum.map_inl, Equiv.apply_symm_apply, piShuffle_inl] at heq
            have hy' : (eI I p).1 = y := by simp [p]
            rw [hy'] at heq
            rw [heq]
            exact (eI I' (τ₁' (τ₁.symm p))).2
          · intro hy
            let p : Fin r := (eI I').symm ⟨y, hy⟩
            have heq := Equiv.congr_fun h (finSumFinEquiv (Sum.inl (τ₁'.symm p)))
            simp only [Equiv.trans_apply, blockPerm, Equiv.symm_apply_apply,
              Equiv.sumCongr_apply, Sum.map_inl, Equiv.apply_symm_apply, piShuffle_inl] at heq
            have hy' : (eI I' p).1 = y := by simp [p]
            rw [hy'] at heq
            rw [← heq]
            exact (eI I (τ₁ (τ₁'.symm p))).2
        subst hI
        have hb : blockPerm τ₁ τ₂ = blockPerm τ₁' τ₂' :=
          Equiv.ext fun x => (piShuffle I).injective (Equiv.congr_fun h x)
        have h1 : τ₁ = τ₁' := Equiv.ext fun p => by
          have hx := Equiv.congr_fun hb (finSumFinEquiv (Sum.inl p))
          simp only [blockPerm, Equiv.trans_apply, Equiv.symm_apply_apply,
            Equiv.sumCongr_apply, Sum.map_inl] at hx
          exact Sum.inl.inj (finSumFinEquiv.injective hx)
        have h2 : τ₂ = τ₂' := Equiv.ext fun q => by
          have hx := Equiv.congr_fun hb (finSumFinEquiv (Sum.inr q))
          simp only [blockPerm, Equiv.trans_apply, Equiv.symm_apply_apply,
            Equiv.sumCongr_apply, Sum.map_inr] at hx
          exact Sum.inr.inj (finSumFinEquiv.injective hx)
        subst h1; subst h2; rfl
      · intro σ
        let S : Finset (Fin (r + s)) := Finset.univ.image (fun p : Fin r => σ (finSumFinEquiv (Sum.inl p)))
        have hScard : S.card = r := by
          rw [Finset.card_image_of_injective]
          · simp
          · intro p₁ p₂ hp
            exact Sum.inl.inj (finSumFinEquiv.injective (σ.injective hp))
        let I : Sub r s := ⟨S, hScard⟩
        have hleft : ∀ p : Fin r, σ (finSumFinEquiv (Sum.inl p)) ∈ I.1 := by
          intro p
          exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩
        have hright : ∀ q : Fin s, σ (finSumFinEquiv (Sum.inr q)) ∉ I.1 := by
          intro q hmem
          rcases Finset.mem_image.mp hmem with ⟨p, _, hp⟩
          have := finSumFinEquiv.injective (σ.injective hp)
          cases this
        let τ₁ : Equiv.Perm (Fin r) :=
          Equiv.ofBijective (fun p => (eI I).symm ⟨σ (finSumFinEquiv (Sum.inl p)), hleft p⟩)
            ((Finite.injective_iff_bijective).mp fun p₁ p₂ hp => by
              have hp' := (eI I).symm.injective hp
              have hp'' : σ (finSumFinEquiv (Sum.inl p₁)) = σ (finSumFinEquiv (Sum.inl p₂)) :=
                congrArg Subtype.val hp'
              exact Sum.inl.inj (finSumFinEquiv.injective (σ.injective hp'')))
        let τ₂ : Equiv.Perm (Fin s) :=
          Equiv.ofBijective (fun q => (eIc I).symm ⟨σ (finSumFinEquiv (Sum.inr q)), hright q⟩)
            ((Finite.injective_iff_bijective).mp fun q₁ q₂ hq => by
              have hq' := (eIc I).symm.injective hq
              have hq'' : σ (finSumFinEquiv (Sum.inr q₁)) = σ (finSumFinEquiv (Sum.inr q₂)) :=
                congrArg Subtype.val hq'
              exact Sum.inr.inj (finSumFinEquiv.injective (σ.injective hq'')))
        refine ⟨⟨I, τ₁, τ₂⟩, Equiv.ext fun x => ?_⟩
        obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective x
        cases y with
        | inl p =>
          simp only [Equiv.trans_apply, blockPerm, Equiv.symm_apply_apply,
            Equiv.sumCongr_apply, Sum.map_inl, piShuffle_inl]
          change (eI I ((eI I).symm ⟨σ (finSumFinEquiv (Sum.inl p)), hleft p⟩)).1 = _
          simp
        | inr q =>
          simp only [Equiv.trans_apply, blockPerm, Equiv.symm_apply_apply,
            Equiv.sumCongr_apply, Sum.map_inr, piShuffle_inr]
          change (eIc I ((eIc I).symm ⟨σ (finSumFinEquiv (Sum.inr q)), hright q⟩)).1 = _
          simp)

private lemma permFactor_apply {r s : ℕ} (I : Sub r s) (τ₁ : Equiv.Perm (Fin r))
    (τ₂ : Equiv.Perm (Fin s)) :
    permFactor (I, τ₁, τ₂) = piShuffle I * blockPerm τ₁ τ₂ :=
  Equiv.ext fun _ => rfl

private lemma permFactor_inl {r s : ℕ} (I : Sub r s) (τ₁ : Equiv.Perm (Fin r))
    (τ₂ : Equiv.Perm (Fin s)) (p : Fin r) :
    permFactor (I, τ₁, τ₂) (finSumFinEquiv (Sum.inl p)) = (eI I (τ₁ p)).1 := by
  rw [permFactor_apply, Equiv.Perm.mul_apply]
  simp [blockPerm, piShuffle]

private lemma permFactor_inr {r s : ℕ} (I : Sub r s) (τ₁ : Equiv.Perm (Fin r))
    (τ₂ : Equiv.Perm (Fin s)) (q : Fin s) :
    permFactor (I, τ₁, τ₂) (finSumFinEquiv (Sum.inr q)) = (eIc I (τ₂ q)).1 := by
  rw [permFactor_apply, Equiv.Perm.mul_apply]
  simp [blockPerm, piShuffle]

private lemma laplace_split {r s : ℕ} (M : Matrix (Fin (r + s)) (Fin (r + s)) ℚ) :
    M.det = ∑ I : Sub r s,
      (∑ τ₁ : Equiv.Perm (Fin r), (Equiv.Perm.sign τ₁ : ℚ) *
        ∏ p : Fin r, M (finSumFinEquiv (Sum.inl p)) (eI I (τ₁ p)).1) *
      ((Equiv.Perm.sign (piShuffle I) : ℚ) *
        ∑ τ₂ : Equiv.Perm (Fin s), (Equiv.Perm.sign τ₂ : ℚ) *
          ∏ q : Fin s, M (finSumFinEquiv (Sum.inr q)) (eIc I (τ₂ q)).1) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  rw [← Equiv.sum_comp permFactor]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Fintype.sum_prod_type]
  have hterm : ∀ (τ₁ : Equiv.Perm (Fin r)) (τ₂ : Equiv.Perm (Fin s)),
      ((Equiv.Perm.sign (permFactor (I, τ₁, τ₂)) : ℤ) : ℚ) *
        ∏ x : Fin (r + s), M x (permFactor (I, τ₁, τ₂) x) =
      ((Equiv.Perm.sign τ₁ : ℚ) * ∏ p : Fin r, M (finSumFinEquiv (Sum.inl p)) (eI I (τ₁ p)).1) *
      ((Equiv.Perm.sign (piShuffle I) : ℚ) *
        ((Equiv.Perm.sign τ₂ : ℚ) * ∏ q : Fin s, M (finSumFinEquiv (Sum.inr q)) (eIc I (τ₂ q)).1)) := by
    intro τ₁ τ₂
    have hsign : (Equiv.Perm.sign (permFactor (I, τ₁, τ₂)) : ℤ) =
        (Equiv.Perm.sign (piShuffle I) : ℤ) * (Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ) := by
      rw [permFactor_apply, map_mul, sign_blockPerm]
      push_cast
      ring
    have hprod : ∏ x : Fin (r + s), M x (permFactor (I, τ₁, τ₂) x) =
        (∏ p : Fin r, M (finSumFinEquiv (Sum.inl p)) (eI I (τ₁ p)).1) *
        (∏ q : Fin s, M (finSumFinEquiv (Sum.inr q)) (eIc I (τ₂ q)).1) := by
      rw [← Equiv.prod_comp finSumFinEquiv, Fintype.prod_sum_type]
      congr 1
      · refine Finset.prod_congr rfl fun p _ => ?_
        rw [permFactor_inl]
      · refine Finset.prod_congr rfl fun q _ => ?_
        rw [permFactor_inr]
    rw [hsign, hprod]
    push_cast
    ring
  simp only [Matrix.transpose_apply, Units.smul_def, zsmul_eq_mul]
  calc
    ∑ τ₁ : Equiv.Perm (Fin r), ∑ τ₂ : Equiv.Perm (Fin s),
        ((Equiv.Perm.sign (permFactor (I, τ₁, τ₂)) : ℤ) : ℚ) *
          ∏ x : Fin (r + s), M x (permFactor (I, τ₁, τ₂) x)
      = ∑ τ₁ : Equiv.Perm (Fin r), ∑ τ₂ : Equiv.Perm (Fin s),
          ((Equiv.Perm.sign τ₁ : ℚ) * ∏ p : Fin r, M (finSumFinEquiv (Sum.inl p)) (eI I (τ₁ p)).1) *
          ((Equiv.Perm.sign (piShuffle I) : ℚ) *
            ((Equiv.Perm.sign τ₂ : ℚ) * ∏ q : Fin s, M (finSumFinEquiv (Sum.inr q)) (eIc I (τ₂ q)).1)) := by
          refine Finset.sum_congr rfl fun τ₁ _ => Finset.sum_congr rfl fun τ₂ _ => hterm τ₁ τ₂
    _ = (∑ τ₁ : Equiv.Perm (Fin r),
          (Equiv.Perm.sign τ₁ : ℚ) * ∏ p : Fin r, M (finSumFinEquiv (Sum.inl p)) (eI I (τ₁ p)).1) *
        ((Equiv.Perm.sign (piShuffle I) : ℚ) *
          ∑ τ₂ : Equiv.Perm (Fin s),
            (Equiv.Perm.sign τ₂ : ℚ) * ∏ q : Fin s, M (finSumFinEquiv (Sum.inr q)) (eIc I (τ₂ q)).1) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun τ₁ _ => ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum]

theorem skew_bollobas :
    ∀ (n m r s : ℕ) (A B : Fin m → Finset (Fin n)),
      (∀ i, (A i).card = r) → (∀ i, (B i).card = s) → (∀ i, Disjoint (A i) (B i)) →
      (∀ i j : Fin m, i.val + 1 ≤ j.val → ¬ Disjoint (A i) (B j)) →
      m ≤ Nat.choose (r + s) r := by
  intro n m r s A B hA hB hdisj hinter
  let eA : ∀ i : Fin m, Fin r ≃ A i := fun i =>
    (Fintype.equivFinOfCardEq (α := A i) (by rw [Fintype.card_coe, hA i])).symm
  let eB : ∀ j : Fin m, Fin s ≃ B j := fun j =>
    (Fintype.equivFinOfCardEq (α := B j) (by rw [Fintype.card_coe, hB j])).symm
  let α : Fin m → Fin r → Fin n := fun i p => (eA i p).1
  let β : Fin m → Fin s → Fin n := fun j q => (eB j q).1
  have hα_mem : ∀ i p, α i p ∈ A i := fun i p => (eA i p).2
  have hβ_mem : ∀ j q, β j q ∈ B j := fun j q => (eB j q).2
  have hα_inj : ∀ i, Function.Injective (α i) := fun i p₁ p₂ hp =>
    (eA i).injective (Subtype.ext hp)
  have hβ_inj : ∀ j, Function.Injective (β j) := fun j q₁ q₂ hq =>
    (eB j).injective (Subtype.ext hq)
  let γ : Fin m → Fin m → Fin (r + s) → ℚ := fun i j x =>
    match finSumFinEquiv.symm x with
    | Sum.inl p => ((α i p).val : ℚ)
    | Sum.inr q => ((β j q).val : ℚ)
  let M : Fin m → Fin m → Matrix (Fin (r + s)) (Fin (r + s)) ℚ := fun i j =>
    Matrix.vandermonde (γ i j)
  let a : Fin m → (Sub r s → ℚ) := fun i I =>
    ∑ τ₁ : Equiv.Perm (Fin r), (Equiv.Perm.sign τ₁ : ℚ) *
      ∏ p : Fin r, ((α i p).val : ℚ) ^ (eI I (τ₁ p)).1.val
  let b : Fin m → (Sub r s → ℚ) := fun j I =>
    (Equiv.Perm.sign (piShuffle I) : ℚ) *
      ∑ τ₂ : Equiv.Perm (Fin s), (Equiv.Perm.sign τ₂ : ℚ) *
        ∏ q : Fin s, ((β j q).val : ℚ) ^ (eIc I (τ₂ q)).1.val
  have hdot : ∀ i j, ∑ I : Sub r s, a i I * b j I = (M i j).det := by
    intro i j
    rw [laplace_split (M i j)]
    refine Finset.sum_congr rfl fun I _ => ?_
    simp [M, Matrix.vandermonde, γ, a, b]
  have hdiag : ∀ i, (M i i).det ≠ 0 := by
    intro i
    rw [Matrix.det_vandermonde]
    apply Finset.prod_ne_zero_iff.mpr
    intro x _
    apply Finset.prod_ne_zero_iff.mpr
    intro y hy
    have hxy : x ≠ y := ne_of_lt (Finset.mem_Ioi.mp hy)
    apply sub_ne_zero.mpr
    intro heq
    apply hxy
    have hγ_inj : Function.Injective (γ i i) := by
      intro x₁ x₂ hx
      obtain ⟨y₁, rfl⟩ := finSumFinEquiv.surjective x₁
      obtain ⟨y₂, rfl⟩ := finSumFinEquiv.surjective x₂
      simp only [γ, Equiv.symm_apply_apply] at hx
      cases y₁ with
      | inl p₁ =>
        cases y₂ with
        | inl p₂ =>
          have : α i p₁ = α i p₂ := Fin.ext (Nat.cast_injective hx)
          rw [hα_inj i this]
        | inr q₂ =>
          have hval : α i p₁ = β i q₂ := Fin.ext (Nat.cast_injective hx)
          exfalso
          exact Finset.disjoint_left.mp (hdisj i) (hα_mem i p₁) (hval ▸ hβ_mem i q₂)
      | inr q₁ =>
        cases y₂ with
        | inl p₂ =>
          have hval : β i q₁ = α i p₂ := Fin.ext (Nat.cast_injective hx)
          exfalso
          exact Finset.disjoint_left.mp (hdisj i) (hval ▸ hα_mem i p₂) (hβ_mem i q₁)
        | inr q₂ =>
          have : β i q₁ = β i q₂ := Fin.ext (Nat.cast_injective hx)
          rw [hβ_inj i this]
    exact (hγ_inj heq).symm
  have hupper : ∀ i j : Fin m, i.val + 1 ≤ j.val → (M i j).det = 0 := by
    intro i j hij
    have hnd := hinter i j hij
    rw [Finset.not_disjoint_iff] at hnd
    rcases hnd with ⟨u, huA, huB⟩
    let p : Fin r := (eA i).symm ⟨u, huA⟩
    let q : Fin s := (eB j).symm ⟨u, huB⟩
    have hp : α i p = u := by simp [α, p]
    have hq : β j q = u := by simp [β, q]
    let x₁ : Fin (r + s) := finSumFinEquiv (Sum.inl p)
    let x₂ : Fin (r + s) := finSumFinEquiv (Sum.inr q)
    have hne : x₁ ≠ x₂ := fun h => by
      have := finSumFinEquiv.injective h
      cases this
    apply Matrix.det_zero_of_row_eq hne
    ext k
    simp [M, Matrix.vandermonde, γ, x₁, x₂, hp, hq]
  have hli : LinearIndependent ℚ a := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    push Not at hne
    let S : Finset (Fin m) := Finset.univ.filter (fun i => c i ≠ 0)
    have hS : S.Nonempty := by
      rcases hne with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let j₀ : Fin m := S.max' hS
    have hj₀_mem : j₀ ∈ S := Finset.max'_mem S hS
    have hcj₀ : c j₀ ≠ 0 := (Finset.mem_filter.mp hj₀_mem).2
    have hsum0 : ∑ i : Fin m, c i * (∑ I : Sub r s, a i I * b j₀ I) = 0 := by
      have h1 : ∑ I : Sub r s, (∑ i : Fin m, c i • a i) I * b j₀ I = 0 := by
        rw [hc]
        simp
      rw [← h1]
      simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ => by ring
    have hsingle : ∑ i : Fin m, c i * (∑ I : Sub r s, a i I * b j₀ I) =
        c j₀ * (M j₀ j₀).det := by
      rw [Finset.sum_eq_single j₀]
      · rw [hdot j₀ j₀]
      · intro i _ hi
        by_cases hlt : i.val < j₀.val
        · rw [hdot i j₀, hupper i j₀ hlt, mul_zero]
        · have hgt : j₀ < i := by
            have : j₀.val < i.val := lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => hi (Fin.ext h.symm))
            exact this
          have hi_not : i ∉ S := fun hm => not_lt_of_ge (Finset.le_max' S i hm) hgt
          have hci : c i = 0 := by
            by_contra hci'
            exact hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci'⟩)
          rw [hci, zero_mul]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    rw [hsingle] at hsum0
    exact mul_ne_zero hcj₀ (hdiag j₀) hsum0
  have hle : Fintype.card (Fin m) ≤ Module.finrank ℚ (Sub r s → ℚ) :=
    hli.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_pi, card_sub] at hle
  exact hle

end SkewBollobas

theorem t_47d3ee447532 :
    ∀ (n m r s : ℕ) (A B : Fin m → Finset (Fin n)),
      (∀ i, (A i).card = r) → (∀ i, (B i).card = s) → (∀ i, Disjoint (A i) (B i)) →
      (∀ i j : Fin m, i.val + 1 ≤ j.val → ¬ Disjoint (A i) (B j)) →
      m ≤ Nat.choose (r + s) r := by
  exact SkewBollobas.skew_bollobas

#print axioms t_47d3ee447532
