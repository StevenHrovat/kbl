import Mathlib

open Finset MvPolynomial

namespace DegreeExtraction

/-! ### Part A: Lagrange moments -/

section Moments

variable {p : ℕ} [Fact (Nat.Prime p)] {d : ℕ}

noncomputable def lam (a : Fin (d + 1) → ZMod p) (j : Fin (d + 1)) : ZMod p :=
  ∏ k ∈ univ.erase j, (-a k) * (a j - a k)⁻¹

lemma eval_basis_zero (a : Fin (d + 1) → ZMod p) (j : Fin (d + 1)) :
    (Lagrange.basis univ a j).eval 0 = lam a j := by
  rw [Lagrange.basis, Polynomial.eval_prod, lam]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, zero_sub]
  ring

lemma moment (a : Fin (d + 1) → ZMod p) (ha : Function.Injective a)
    (f : Polynomial (ZMod p)) (hf : f.degree < (d + 1 : ℕ)) :
    f.eval 0 = ∑ j : Fin (d + 1), lam a j * f.eval (a j) := by
  have hinj : Set.InjOn a (univ : Finset (Fin (d + 1))) := ha.injOn
  have hcard : ((univ : Finset (Fin (d + 1))).card : ℕ) = d + 1 := by simp
  have hdeg : f.degree < (univ : Finset (Fin (d + 1))).card := by rw [hcard]; exact_mod_cast hf
  conv_lhs => rw [Lagrange.eq_interpolate hinj hdeg]
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, eval_basis_zero, mul_comm]

lemma degree_X_pow_lt (n : ℕ) (hn : n ≤ d) :
    ((Polynomial.X : Polynomial (ZMod p)) ^ n).degree < (d + 1 : ℕ) := by
  rw [Polynomial.degree_X_pow]
  exact_mod_cast Nat.lt_succ_of_le hn

lemma moment_zero (a : Fin (d + 1) → ZMod p) (ha : Function.Injective a) :
    ∑ j : Fin (d + 1), lam a j = 1 := by
  have h := moment a ha 1 (by rw [Polynomial.degree_one]; exact_mod_cast Nat.succ_pos d)
  simp only [Polynomial.eval_one, mul_one] at h
  exact h.symm

lemma moment_pow (a : Fin (d + 1) → ZMod p) (ha : Function.Injective a)
    {r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d) :
    ∑ j : Fin (d + 1), lam a j * a j ^ r = 0 := by
  have h := moment a ha _ (degree_X_pow_lt r hrd)
  simp only [Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega : r ≠ 0)] at h
  exact h.symm

lemma moment_top (a : Fin (d + 1) → ZMod p) (ha : Function.Injective a) :
    ∑ j : Fin (d + 1), lam a j * a j ^ (d + 1) = -∏ j, (-a j) := by
  set N : Polynomial (ZMod p) := Lagrange.nodal univ a with hN
  have hmonic : N.Monic := Lagrange.nodal_monic
  have hNd : N.natDegree = d + 1 := by rw [hN, Lagrange.natDegree_nodal]; simp
  have hXm : ((Polynomial.X : Polynomial (ZMod p)) ^ (d + 1)).Monic := Polynomial.monic_X_pow _
  have hXd : ((Polynomial.X : Polynomial (ZMod p)) ^ (d + 1)).natDegree = d + 1 :=
    Polynomial.natDegree_X_pow _
  have hdeg : Polynomial.degree (Polynomial.X ^ (d + 1) - N) < ((d + 1 : ℕ) : WithBot ℕ) := by
    have := Polynomial.degree_sub_lt_left (p := Polynomial.X ^ (d + 1)) (q := N)
      (by rw [Polynomial.degree_eq_natDegree hXm.ne_zero, Polynomial.degree_eq_natDegree hmonic.ne_zero,
        hXd, hNd]) hXm.ne_zero (by rw [hXm.leadingCoeff, hmonic.leadingCoeff])
    rwa [Polynomial.degree_eq_natDegree hXm.ne_zero, hXd, Nat.cast_add, Nat.cast_one] at this
  have h := moment a ha _ hdeg
  have hN0 : N.eval 0 = ∏ j, (-a j) := by
    rw [hN, Lagrange.eval_nodal]
    simp
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, zero_pow (Nat.succ_ne_zero d),
    zero_sub, hN0] at h
  have hnode : ∀ j : Fin (d + 1), a j ^ (d + 1) - Polynomial.eval (a j) N = a j ^ (d + 1) := by
    intro j
    rw [hN, Lagrange.eval_nodal_at_node (Finset.mem_univ j), sub_zero]
  have h' : -∏ j, (-a j) = ∑ j : Fin (d + 1), lam a j * (a j ^ (d + 1) - Polynomial.eval (a j) N) := h
  simp_rw [hnode] at h'
  exact h'.symm

lemma top_moment_ne_zero (a : Fin (d + 1) → ZMod p) (ha : Function.Injective a)
    (ha0 : ∀ j, a j ≠ 0) :
    ∑ j : Fin (d + 1), lam a j * a j ^ (d + 1) ≠ 0 := by
  rw [moment_top a ha, neg_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun j _ => neg_ne_zero.mpr (ha0 j)

end Moments

/-! ### Part B: the shifted expansion in the doubled variable set -/

section Expand

variable {p : ℕ} [Fact (Nat.Prime p)] {m : ℕ}

/-- Left inclusion of variables (the `x` block). -/
def eL : Fin m ↪ Fin m ⊕ Fin m := ⟨Sum.inl, Sum.inl_injective⟩
/-- Right inclusion of variables (the `h` block). -/
def eR : Fin m ↪ Fin m ⊕ Fin m := ⟨Sum.inr, Sum.inr_injective⟩

/-- The exponent on the doubled variables with `x`-part `α - β` and `h`-part `β`. -/
noncomputable def comb (α β : Fin m →₀ ℕ) : (Fin m ⊕ Fin m) →₀ ℕ :=
  Finsupp.embDomain (eL (m := m)) (α - β) + Finsupp.embDomain (eR (m := m)) β

lemma comb_inl (α β : Fin m →₀ ℕ) (i : Fin m) : comb α β (Sum.inl i) = (α - β) i := by
  unfold comb
  rw [Finsupp.add_apply]
  erw [Finsupp.embDomain_apply_self, Finsupp.embDomain_of_notMem_range, add_zero]
  rintro ⟨j, hj⟩; cases hj

lemma comb_inr (α β : Fin m →₀ ℕ) (i : Fin m) : comb α β (Sum.inr i) = β i := by
  unfold comb
  rw [Finsupp.add_apply]
  erw [Finsupp.embDomain_apply_self, Finsupp.embDomain_of_notMem_range, zero_add]
  rintro ⟨j, hj⟩; cases hj

lemma comb_injective_right (α : Fin m →₀ ℕ) : Function.Injective (comb α) := by
  intro β β' h
  ext i
  have := congrArg (fun γ => γ (Sum.inr i)) h
  simpa [comb_inr] using this

/-- A finitely supported exponent as a function. -/
def toFun (β : Fin m →₀ ℕ) : Fin m → ℕ := fun i => β i

lemma toFun_injective : Function.Injective (toFun (m := m)) := by
  intro β β' h
  ext i
  exact congrFun h i

lemma toFun_equivFunOnFinite_symm (k : Fin m → ℕ) :
    toFun (Finsupp.equivFunOnFinite.symm k) = k := rfl

/-- The box of exponents `β` with `β i ≤ α i` for all `i`. -/
noncomputable def box (α : Fin m →₀ ℕ) : Finset (Fin m →₀ ℕ) :=
  (Fintype.piFinset (fun i : Fin m => Finset.range (α i + 1))).image
    (fun k => Finsupp.equivFunOnFinite.symm k)

lemma mem_box {α β : Fin m →₀ ℕ} : β ∈ box α ↔ ∀ i, β i ≤ α i := by
  unfold box
  rw [Finset.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩ i
    rw [Fintype.mem_piFinset] at hk
    have := hk i
    rw [Finset.mem_range] at this
    exact Nat.lt_succ_iff.mp this
  · intro h
    refine ⟨toFun β, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_range]
      exact Nat.lt_succ_iff.mpr (h i)
    · ext i; rfl

/-- The coefficient weight of the term `β`. -/
def wt (c : ZMod p) (α β : Fin m →₀ ℕ) : ZMod p :=
  (∏ i, ((α i).choose (β i) : ZMod p)) * c ^ (∑ i, β i)

lemma expand_factor (c : ZMod p) (i : Fin m) (n : ℕ) :
    ((X (Sum.inl i) + C c * X (Sum.inr i)) ^ n : MvPolynomial (Fin m ⊕ Fin m) (ZMod p)) =
      ∑ k ∈ Finset.range (n + 1),
        monomial (Finsupp.single (Sum.inl i) (n - k) + Finsupp.single (Sum.inr i) k)
          ((n.choose k : ZMod p) * c ^ k) := by
  rw [add_pow, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hkn : k ≤ n := by omega
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self hkn, Nat.choose_symm hkn]
  rw [mul_pow, ← C_pow, X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, monomial_mul_monomial]
  simp only [one_mul, mul_one]
  rw [mul_comm, ← C_eq_natCast, C_mul_monomial]

lemma single_inl_add_single_inr (i : Fin m) (u v : ℕ) :
    Finsupp.single (Sum.inl i : Fin m ⊕ Fin m) u + Finsupp.single (Sum.inr i) v =
      Finsupp.embDomain (eL (m := m)) (Finsupp.single i u) +
        Finsupp.embDomain (eR (m := m)) (Finsupp.single i v) := by
  rw [Finsupp.embDomain_single, Finsupp.embDomain_single]
  rfl


/-- The substitution `X i ↦ X (inl i) + c * X (inr i)`. -/
noncomputable def shift (c : ZMod p) : Fin m → MvPolynomial (Fin m ⊕ Fin m) (ZMod p) :=
  fun i => X (Sum.inl i) + C c * X (Sum.inr i)

lemma prod_single_inl (k : Fin m → ℕ) :
    ∏ i, (monomial (Finsupp.single (Sum.inl i) (k i)) (1 : ZMod p) : MvPolynomial (Fin m ⊕ Fin m) (ZMod p)) =
      monomial (Finsupp.embDomain (eL (m := m)) (Finsupp.equivFunOnFinite.symm k)) 1 := by
  rw [← monomial_sum_prod, Finsupp.embDomain_eq_mapDomain, Finsupp.mapDomain, Finsupp.sum_fintype]
  · congr 1
    simp [eL, Finsupp.equivFunOnFinite]
  · intro; simp

lemma sum_single_eq_comb (α : Fin m →₀ ℕ) (k : Fin m → ℕ) :
    ∑ i, (Finsupp.single (Sum.inl i : Fin m ⊕ Fin m) (α i - k i) + Finsupp.single (Sum.inr i) (k i))
      = comb α (Finsupp.equivFunOnFinite.symm k) := by
  ext s
  rcases s with i | i
  · simp [Finsupp.single_apply, comb_inl, Finsupp.tsub_apply, Finsupp.equivFunOnFinite]
    have : ∀ x, (if x = i then α x else 0) - (if x = i then k x else 0) = if x = i then α i - k i else 0 := by
      intro x; split_ifs <;> simp_all
    simp_rw [this]
    simp
    rfl
  · simp [Finsupp.single_apply, comb_inr, Finsupp.equivFunOnFinite]
    rfl

lemma expand_monomial (c : ZMod p) (α : Fin m →₀ ℕ) (r : ZMod p) :
    bind₁ (shift c) (monomial α r) =
      ∑ β ∈ box α, monomial (comb α β) (r * wt c α β) := by
  rw [bind₁_monomial, ← Finsupp.prod, Finsupp.prod_fintype]
  swap
  · intro; simp
  simp_rw [shift, expand_factor]
  rw [Finset.prod_univ_sum, Finset.mul_sum]
  unfold box
  rw [Finset.sum_image (fun k _ k' _ h => Finsupp.equivFunOnFinite.symm.injective h)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Fintype.mem_piFinset] at hk
  have hkle : ∀ i, k i ≤ α i := fun i => Nat.lt_succ_iff.mp (Finset.mem_range.mp (hk i))
  -- the product of the chosen monomials
  have hprod : ∏ i, monomial (Finsupp.single (Sum.inl i) (α i - k i) + Finsupp.single (Sum.inr i) (k i))
      (((α i).choose (k i) : ZMod p) * c ^ k i) =
      monomial (comb α (Finsupp.equivFunOnFinite.symm k))
        (∏ i, (((α i).choose (k i) : ZMod p) * c ^ k i)) := by
    rw [← monomial_sum_prod]
    rw [sum_single_eq_comb α k]
  rw [hprod, C_mul_monomial]
  unfold wt
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rfl

end Expand



/-! ### Part C: coefficient extraction -/

section Extract

variable {p : ℕ} [Fact (Nat.Prime p)] {m : ℕ}

/-- The doubled exponent with x-part u and h-part β. -/
noncomputable def mk2 (u β : Fin m →₀ ℕ) : (Fin m ⊕ Fin m) →₀ ℕ :=
  Finsupp.embDomain (eL (m := m)) u + Finsupp.embDomain (eR (m := m)) β

lemma mk2_inl (u β : Fin m →₀ ℕ) (i : Fin m) : mk2 u β (Sum.inl i) = u i := by
  unfold mk2
  rw [Finsupp.add_apply]
  erw [Finsupp.embDomain_apply_self, Finsupp.embDomain_of_notMem_range, add_zero]
  rintro ⟨j, hj⟩; cases hj

lemma mk2_inr (u β : Fin m →₀ ℕ) (i : Fin m) : mk2 u β (Sum.inr i) = β i := by
  unfold mk2
  rw [Finsupp.add_apply]
  erw [Finsupp.embDomain_apply_self, Finsupp.embDomain_of_notMem_range, zero_add]
  rintro ⟨j, hj⟩; cases hj

/-- The h-degree of a doubled exponent. -/
def hdeg (γ : (Fin m ⊕ Fin m) →₀ ℕ) : ℕ := ∑ i, γ (Sum.inr i)

lemma hdeg_comb (α β : Fin m →₀ ℕ) : hdeg (comb α β) = ∑ i, β i := by
  simp [hdeg, comb_inr]

/-- Expansion of a general polynomial. -/
lemma expand_poly (c : ZMod p) (P : MvPolynomial (Fin m) (ZMod p)) :
    bind₁ (shift c) P =
      ∑ α ∈ P.support, ∑ β ∈ box α, monomial (comb α β) (P.coeff α * wt c α β) := by
  conv_lhs => rw [← support_sum_monomial_coeff P]
  rw [map_sum]
  exact Finset.sum_congr rfl fun α _ => expand_monomial c α _

/-- The coefficient of comb α₀ β₀ in the shifted polynomial. -/
lemma coeff_expand (c : ZMod p) (P : MvPolynomial (Fin m) (ZMod p)) (α₀ β₀ : Fin m →₀ ℕ)
    (hβ₀ : ∀ i, β₀ i ≤ α₀ i) :
    (bind₁ (shift c) P).coeff (comb α₀ β₀) = P.coeff α₀ * wt c α₀ β₀ := by
  classical
  rw [expand_poly, coeff_sum]
  have key : ∀ α ∈ P.support,
      (∑ β ∈ box α, monomial (comb α β) (P.coeff α * wt c α β) :
        MvPolynomial (Fin m ⊕ Fin m) (ZMod p)).coeff (comb α₀ β₀) =
      if α = α₀ then P.coeff α₀ * wt c α₀ β₀ else 0 := by
    intro α _
    rw [coeff_sum]
    by_cases hα : α = α₀
    · subst hα
      rw [ite_eq_left rfl]
      rw [Finset.sum_eq_single β₀]
      · rw [coeff_monomial, ite_eq_left rfl]
      · intro β _ hne
        rw [coeff_monomial, ite_eq_right]
        intro h
        exact hne (comb_injective_right α h)
      · intro hnot
        exact absurd (mem_box.mpr hβ₀) hnot
    · rw [ite_eq_right hα]
      refine Finset.sum_eq_zero fun β hβ => ?_
      rw [coeff_monomial, ite_eq_right]
      intro h
      apply hα
      have hβ' : β = β₀ := by
        ext i
        have := congrArg (fun γ => γ (Sum.inr i)) h
        simpa [comb_inr] using this
      subst hβ'
      have hle : ∀ i, β i ≤ α i := mem_box.mp hβ
      ext i
      have := congrArg (fun γ => γ (Sum.inl i)) h
      simp only [comb_inl, Finsupp.tsub_apply] at this
      have h1 := hle i
      have h2 := hβ₀ i
      omega
  rw [Finset.sum_congr rfl key]
  by_cases h : α₀ ∈ P.support
  · rw [Finset.sum_ite_eq', ite_eq_left h]
  · rw [Finset.sum_ite_eq', ite_eq_right h, notMem_support_iff.mp h, zero_mul]

/-- Coefficients of the renamed polynomial vanish when the h-part is nonzero. -/
lemma coeff_rename_zero (P : MvPolynomial (Fin m) (ZMod p)) (γ : (Fin m ⊕ Fin m) →₀ ℕ)
    (hγ : ∃ i, γ (Sum.inr i) ≠ 0) :
    (rename (Sum.inl : Fin m → Fin m ⊕ Fin m) P).coeff γ = 0 := by
  classical
  apply coeff_rename_eq_zero
  intro u hu
  exfalso
  obtain ⟨i, hi⟩ := hγ
  apply hi
  rw [← hu, Finsupp.mapDomain]
  simp [Finsupp.single_apply]

end Extract

/-! ### Part D: the reduced interpolant and evaluation -/

section Main

variable {p : ℕ} [Fact (Nat.Prime p)] {m : ℕ}

lemma card_zmod : Fintype.card (ZMod p) = p := ZMod.card p

lemma exists_reduced (g : (Fin m → ZMod p) → ZMod p) :
    ∃ P : MvPolynomial (Fin m) (ZMod p), (∀ s ∈ P.support, ∀ i, s i ≤ p - 1) ∧ ∀ x, eval x P = g x := by
  classical
  have h := MvPolynomial.map_restrict_dom_evalₗ (ZMod p) (Fin m)
  have hg : g ∈ (MvPolynomial.restrictDegree (Fin m) (ZMod p) (Fintype.card (ZMod p) - 1)).map
      (MvPolynomial.evalₗ (ZMod p) (Fin m)) := by rw [h]; trivial
  rw [Submodule.mem_map] at hg
  obtain ⟨P, hP, hPg⟩ := hg
  refine ⟨P, ?_, ?_⟩
  · rw [MvPolynomial.mem_restrictDegree] at hP
    intro s hs i
    have := hP s hs i
    rwa [card_zmod] at this
  · intro x
    have := congrFun hPg x
    simpa using this

lemma eval_shift (c : ZMod p) (P : MvPolynomial (Fin m) (ZMod p)) (x h : Fin m → ZMod p) :
    eval (Sum.elim x h) (bind₁ (shift c) P) = eval (x + c • h) P := by
  change aeval (Sum.elim x h) (bind₁ (shift c) P) = eval (x + c • h) P
  rw [aeval_bind₁]
  change eval (fun i => (aeval (Sum.elim x h)) (shift c i)) P = (eval (x + c • h)) P
  have hpt : (fun i => (aeval (Sum.elim x h)) (shift c i)) = x + c • h := by
    funext i
    simp [shift, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hpt]

end Main


/-! ### Part E: restricted degrees are preserved -/

section Restrict

variable {p : ℕ} [Fact (Nat.Prime p)] {m : ℕ}

lemma support_bound_shift (c : ZMod p) (P : MvPolynomial (Fin m) (ZMod p))
    (hP : ∀ s ∈ P.support, ∀ i, s i ≤ p - 1) :
    ∀ γ ∈ (bind₁ (shift c) P).support, ∀ s, γ s ≤ p - 1 := by
  classical
  intro γ hγ s
  rw [expand_poly] at hγ
  have h1 := support_sum hγ
  rw [Finset.mem_biUnion] at h1
  obtain ⟨α, hα, h2⟩ := h1
  have h3 := support_sum h2
  rw [Finset.mem_biUnion] at h3
  obtain ⟨β, hβ, h4⟩ := h3
  have h5 : γ = comb α β := by
    by_contra hne
    exact (mem_support_iff.mp h4) (by rw [coeff_monomial, ite_eq_right (Ne.symm hne)])
  subst h5
  have hβle := mem_box.mp hβ
  have hαle := hP α hα
  rcases s with i | i
  · rw [comb_inl, Finsupp.tsub_apply]; have := hαle i; omega
  · rw [comb_inr]; have := hβle i; have := hαle i; omega

lemma support_bound_rename (P : MvPolynomial (Fin m) (ZMod p))
    (hP : ∀ s ∈ P.support, ∀ i, s i ≤ p - 1) :
    ∀ γ ∈ (rename (Sum.inl : Fin m → Fin m ⊕ Fin m) P).support, ∀ s, γ s ≤ p - 1 := by
  classical
  intro γ hγ s
  rw [support_rename_of_injective Sum.inl_injective, Finset.mem_image] at hγ
  obtain ⟨α, hα, rfl⟩ := hγ
  have hαle := hP α hα
  rcases s with i | i
  · change (Finsupp.mapDomain (⇑(eL (m := m))) α) (Sum.inl i) ≤ _
    rw [← Finsupp.embDomain_eq_mapDomain]
    erw [Finsupp.embDomain_apply_self]
    exact hαle i
  · change (Finsupp.mapDomain (⇑(eL (m := m))) α) (Sum.inr i) ≤ _
    rw [← Finsupp.embDomain_eq_mapDomain]
    erw [Finsupp.embDomain_of_notMem_range]
    · exact Nat.zero_le _
    · rintro ⟨j, hj⟩; cases hj

lemma support_bound_sum {σ : Type*} {ι : Type*} (t : Finset ι) (f : ι → MvPolynomial σ (ZMod p))
    (hf : ∀ x ∈ t, ∀ γ ∈ (f x).support, ∀ s, γ s ≤ p - 1) :
    ∀ γ ∈ (∑ x ∈ t, f x).support, ∀ s, γ s ≤ p - 1 := by
  classical
  intro γ hγ s
  have := support_sum hγ
  rw [Finset.mem_biUnion] at this
  obtain ⟨x, hx, h⟩ := this
  exact hf x hx γ h s

lemma support_bound_C_mul (r : ZMod p) (Q : MvPolynomial (Fin m ⊕ Fin m) (ZMod p))
    (hQ : ∀ γ ∈ Q.support, ∀ s, γ s ≤ p - 1) :
    ∀ γ ∈ (C r * Q).support, ∀ s, γ s ≤ p - 1 := by
  intro γ hγ
  intro s
  apply hQ γ _ s
  rw [mem_support_iff] at hγ ⊢
  rw [coeff_C_mul] at hγ
  exact right_ne_zero_of_mul hγ

lemma support_bound_sub (Q Q' : MvPolynomial (Fin m ⊕ Fin m) (ZMod p))
    (hQ : ∀ γ ∈ Q.support, ∀ s, γ s ≤ p - 1) (hQ' : ∀ γ ∈ Q'.support, ∀ s, γ s ≤ p - 1) :
    ∀ γ ∈ (Q - Q').support, ∀ s, γ s ≤ p - 1 := by
  classical
  intro γ hγ
  have := support_sub (R := ZMod p) (σ := Fin m ⊕ Fin m) Q Q' hγ
  rw [Finset.mem_union] at this
  rcases this with h | h
  · exact hQ γ h
  · exact hQ' γ h

end Restrict

/-! ### Part F: choosing the h-exponents -/

section Choose

variable {m : ℕ}

lemma sum_le_of_le {β α : Fin m →₀ ℕ} (h : ∀ i, β i ≤ α i) : ∑ i, β i ≤ ∑ i, α i :=
  Finset.sum_le_sum fun i _ => h i

/-- If the total degree of α exceeds d, some β ≤ α has total d + 1. -/ 
lemma exists_beta (d : ℕ) {m : ℕ} (α : Fin m →₀ ℕ) (h : d + 1 ≤ ∑ i, α i) :
    ∃ β : Fin m →₀ ℕ, (∀ i, β i ≤ α i) ∧ ∑ i, β i = d + 1 := by
  classical
  induction d generalizing α with
  | zero =>
    have hne : α ≠ 0 := by
      intro h0; subst h0; simp at h
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
    rw [Finsupp.mem_support_iff] at hi
    refine ⟨Finsupp.single i 1, ?_, ?_⟩
    · intro j
      rw [Finsupp.single_apply]
      split_ifs with hij
      · subst hij; omega
      · exact Nat.zero_le _
    · simp
  | succ d ih =>
    obtain ⟨β, hβ, hsum⟩ := ih α (by omega)
    have hlt : ∑ i, β i < ∑ i, α i := by omega
    have hex : ∃ i, β i < α i := by
      by_contra hc
      push Not at hc
      have : ∀ i, α i ≤ β i := fun i => hc i
      have := Finset.sum_le_sum (s := (univ : Finset (Fin m))) (fun i _ => this i)
      omega
    obtain ⟨i, hi⟩ := hex
    refine ⟨β + Finsupp.single i 1, ?_, ?_⟩
    · intro j
      rw [Finsupp.add_apply, Finsupp.single_apply]
      split_ifs with hij
      · subst hij
        have := hβ i
        omega
      · have := hβ j
        omega
    · simp only [Finsupp.add_apply]
      rw [Finset.sum_add_distrib, hsum]
      simp

end Choose

/-! ### Part G: the degree extraction theorem -/ 

section Final

variable {p : ℕ} [Fact (Nat.Prime p)] {m : ℕ}

lemma choose_cast_ne_zero {n k : ℕ} (hk : k ≤ n) (hn : n ≤ p - 1) :
    ((n.choose k : ℕ) : ZMod p) ≠ 0 := by
  have hp : Nat.Prime p := Fact.out
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hdvd
  have h1 : p ∣ n.choose k * (k.factorial * (n - k).factorial) := Dvd.dvd.mul_right hdvd _
  rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hk] at h1
  have h2 := (Nat.Prime.dvd_factorial hp).mp h1
  have h3 := hp.two_le
  omega

lemma totalDegree_le_of_support_sum (P : MvPolynomial (Fin m) (ZMod p)) (d : ℕ)
    (h : ∀ α ∈ P.support, ∑ i, α i ≤ d) : P.totalDegree ≤ d := by
  rw [totalDegree_eq]
  refine Finset.sup_le fun α hα => ?_
  have := h α hα
  change (Finsupp.toMultiset α).card ≤ d
  rw [Finsupp.card_toMultiset, Finsupp.sum_fintype α (fun _ => id) (fun _ => rfl)]
  exact this

lemma restricted_eq_zero (Q : MvPolynomial (Fin m ⊕ Fin m) (ZMod p))
    (hQ : ∀ γ ∈ Q.support, ∀ s, γ s ≤ p - 1) (hev : ∀ v, eval v Q = 0) : Q = 0 := by
  apply MvPolynomial.eq_zero_of_eval_eq_zero (Fin m ⊕ Fin m) (ZMod p) Q hev
  rw [MvPolynomial.mem_restrictDegree]
  intro s hs i
  rw [show Fintype.card (ZMod p) = p from ZMod.card p]
  exact hQ s hs i

end Final

open Classical Finset in
theorem t_74d02bbe989f :
  ∀ {p m d : ℕ} [Fact (Nat.Prime p)] (hd : d + 2 ≤ p)
    (a : Fin (d + 1) → ZMod p) (ha_inj : Function.Injective a) (ha_ne0 : ∀ j, a j ≠ 0)
    (g : (Fin m → ZMod p) → ZMod p),
    (∀ x h : Fin m → ZMod p, g x = ∑ j : Fin (d + 1), (∏ k ∈ univ.erase j, (-a k) * (a j - a k)⁻¹) * g (x + a j • h)) →
    ∃ P : MvPolynomial (Fin m) (ZMod p), P.totalDegree ≤ d ∧ ∀ x, g x = MvPolynomial.eval x P := by
  intro p m d _ hd a ha_inj ha_ne0 g hg
  classical
  obtain ⟨P, hPred, hPg⟩ := DegreeExtraction.exists_reduced (p := p) g
  refine ⟨P, ?_, fun x => (hPg x).symm⟩
  -- the doubled polynomial
  set Q : MvPolynomial (Fin m ⊕ Fin m) (ZMod p) :=
    rename (Sum.inl : Fin m → Fin m ⊕ Fin m) P -
      ∑ j : Fin (d + 1), C (DegreeExtraction.lam a j) * bind₁ (DegreeExtraction.shift (a j)) P with hQ
  have hQeval : ∀ v, eval v Q = 0 := by
    intro v
    have hv : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by
      funext s; rcases s with i | i <;> rfl
    rw [hQ, map_sub, map_sum, eval_rename]
    have hcomp : (v ∘ Sum.inl) = v ∘ Sum.inl := rfl
    have h1 : eval (v ∘ Sum.inl) P = g (v ∘ Sum.inl) := hPg _
    have h2 : ∀ j, eval v (C (DegreeExtraction.lam a j) * bind₁ (DegreeExtraction.shift (a j)) P) =
        DegreeExtraction.lam a j * g (v ∘ Sum.inl + a j • (v ∘ Sum.inr)) := by
      intro j
      rw [map_mul, eval_C]
      congr 1
      conv_lhs => rw [hv]
      rw [DegreeExtraction.eval_shift, hPg]
    rw [Finset.sum_congr rfl fun j _ => h2 j, h1, hg (v ∘ Sum.inl) (v ∘ Sum.inr), sub_eq_zero]
    rfl
  have hQred : ∀ γ ∈ Q.support, ∀ s, γ s ≤ p - 1 := by
    rw [hQ]
    apply DegreeExtraction.support_bound_sub
    · exact DegreeExtraction.support_bound_rename P hPred
    · apply DegreeExtraction.support_bound_sum
      intro j _
      exact DegreeExtraction.support_bound_C_mul _ _ (DegreeExtraction.support_bound_shift _ _ hPred)
  have hQ0 : Q = 0 := DegreeExtraction.restricted_eq_zero Q hQred hQeval
  apply DegreeExtraction.totalDegree_le_of_support_sum
  intro α hα
  by_contra hdeg
  push Not at hdeg
  obtain ⟨β, hβ, hβsum⟩ := DegreeExtraction.exists_beta d α hdeg
  have hγ : ∃ i, DegreeExtraction.comb α β (Sum.inr i) ≠ 0 := by
    by_contra hc
    push Not at hc
    have : ∑ i, β i = 0 := Finset.sum_eq_zero fun i _ => by
      have := hc i; rwa [DegreeExtraction.comb_inr] at this
    omega
  have hcoeff : Q.coeff (DegreeExtraction.comb α β) =
      -(P.coeff α * (∏ i, ((α i).choose (β i) : ZMod p)) *
        ∑ j : Fin (d + 1), DegreeExtraction.lam a j * a j ^ (d + 1)) := by
    rw [hQ, coeff_sub, DegreeExtraction.coeff_rename_zero P _ hγ, coeff_sum, zero_sub]
    congr 1
    have : ∀ j ∈ (univ : Finset (Fin (d + 1))),
        (C (DegreeExtraction.lam a j) * bind₁ (DegreeExtraction.shift (a j)) P).coeff
          (DegreeExtraction.comb α β) =
        P.coeff α * (∏ i, ((α i).choose (β i) : ZMod p)) *
          (DegreeExtraction.lam a j * a j ^ (d + 1)) := by
      intro j _
      rw [coeff_C_mul, DegreeExtraction.coeff_expand (a j) P α β hβ, DegreeExtraction.wt, hβsum]
      ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
  rw [hQ0] at hcoeff
  have hne : -(P.coeff α * (∏ i, ((α i).choose (β i) : ZMod p)) *
      ∑ j : Fin (d + 1), DegreeExtraction.lam a j * a j ^ (d + 1)) ≠ 0 := by
    rw [neg_ne_zero]
    refine mul_ne_zero (mul_ne_zero (mem_support_iff.mp hα) ?_) (DegreeExtraction.top_moment_ne_zero a ha_inj ha_ne0)
    refine Finset.prod_ne_zero_iff.mpr fun i _ => DegreeExtraction.choose_cast_ne_zero (hβ i) ?_
    exact hPred α hα i
  exact hne hcoeff.symm

#print axioms t_74d02bbe989f

end DegreeExtraction
