import Mathlib

/-!
DMP / PDL IM Frame (cc0202234e8f — Lifted non-equality matrix rank upper bound over any field
with (K : F) ≠ 0):
- COUNT: field F, naturals N K d with 2 ≤ K, (K : F) ≠ 0, d ≤ N; function g : (Fin N → Bool) → F
  orthogonal to all indicator monomials ∏ e ∈ S, 1_{z e = true} of degree |S| ≤ d; lifted matrix
  W_g : Matrix (Fin N → Fin K) (Fin N → Fin K) F given by
  W_g x y = g (fun e => decide (x e ≠ y e)) * ∏ e, (if x e = y e then -1 else 1).
- Brick: LiftedNeqRankUpper (explicit A * B rank factorization of lifted non-equality matrices
  via the centered rank-1 / rank-(K-1) projection basis P0 = K⁻¹ J, P1 = I - K⁻¹ J).
- Quoted source: hub task cc0202234e8f statement ("LIFTED-NEQ-MATRIX-RANK-UPPER (Mathlib): over any
  field F with K at least 2, (K : F) nonzero, d at most N, if g on (Fin N to Bool) is orthogonal to
  all monomials of degree at most d, prove the lifted matrix W_g(x,y) = g(x neq y) * prod_e (if
  x e = y e then -1 else 1) has rank at most sum_{w above d} C(N,w)*(K-1)^(N-w).").
- WHY-LINKS:
  (1) Coordinate indicator expansion: W_g x y = ∑ z, g z * ∏ e, M(z e, x e, y e), where
      M(true) = J - I = (K - 1) P0 - P1 and M(false) = -I = -P0 - P1, so uniformly
      M(b) = (K * 1_{b = true} + (-1)) P0 + (-P1).
  (2) Kronecker expansion over T ⊆ Fin N: W_g = ∑ T, c(T) • (⨂_{e ∈ T} P0 ⊗ ⨂_{e ∉ T} (-P1)),
      where c(T) = ∑ z, g z * ∏ e ∈ T, (K * 1_{z e = true} + (-1)).
  (3) Degree-d vanishing: expanding the product in c(T) over S ⊆ T expresses c(T) as a linear
      combination of degree-|S| moments of g; for |T| ≤ d every S ⊆ T has |S| ≤ d, so c(T) = 0.
  (4) Explicit rank-(K-1) factorization of -P1: -P1 i j = ∑ a : Fin (K - 1), u a i * v a j with
      u a i = δ_{i, a+1} - K⁻¹ and v a j = -δ_{j, a+1} + δ_{j, 0}.
  (5) Global factorization W_g = A * B with inner index type
      Idx = Σ T : {T // d + 1 ≤ T.card}, (↑Tᶜ → Fin (K - 1)), giving
      W_g.rank ≤ A.rank ≤ Fintype.card Idx = ∑_{w ≥ d+1} C(N, w) * (K - 1)^(N - w).
- TICKS: (1) -> (2) -> (3) kills |T| ≤ d -> (4)+(5) factors W_g = A * B -> card Idx = bound.
- BREAK: if (K : F) = 0, then P0 = K⁻¹ J is undefined and the all-ones subspace lies inside the
  zero-sum hyperplane {∑ v_i = 0}, breaking the direct-sum decomposition V = V0 ⊕ V1; (K : F) ≠ 0
  is essential at steps (1) and (4).
-/

namespace LiftedNeqRankUpper

open scoped BigOperators

private def p0 (F : Type) [Field F] (K : ℕ) (_ _ : Fin K) : F := (K : F)⁻¹

private def p1 (F : Type) [Field F] (K : ℕ) (i j : Fin K) : F :=
  (if i = j then (1 : F) else 0) - (K : F)⁻¹

private def zFin (K : ℕ) (hK : 2 ≤ K) : Fin K := ⟨0, by omega⟩

private def sFin (K : ℕ) (hK : 2 ≤ K) (a : Fin (K - 1)) : Fin K := ⟨a.val + 1, by omega⟩

private lemma coord_decomp (F : Type) [Field F] (K : ℕ) (hK0 : (K : F) ≠ 0)
    (b : Bool) (i j : Fin K) :
    ((K : F) * (if b = true then (1 : F) else 0) + (-1 : F)) * p0 F K i j + (-1 : F) * p1 F K i j =
      if b = true then (if i ≠ j then (1 : F) else 0) else (if i = j then (-1 : F) else 0) := by
  unfold p0 p1
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add]
    split_ifs <;> ring
  · simp only [↓reduceIte, mul_one]
    have hK : (K : F) * (K : F)⁻¹ = 1 := mul_inv_cancel₀ hK0
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, ne_eq, not_true_eq_false]
      linear_combination hK
    · simp only [hij, ↓reduceIte, ne_eq, not_false_eq_true]
      linear_combination hK

private def uVec (F : Type) [Field F] (K : ℕ) (hK : 2 ≤ K) (a : Fin (K - 1)) (i : Fin K) : F :=
  (if i = sFin K hK a then (1 : F) else 0) - (K : F)⁻¹

private def vVec (F : Type) [Field F] (K : ℕ) (hK : 2 ≤ K) (a : Fin (K - 1)) (j : Fin K) : F :=
  if j = sFin K hK a then (-1 : F) else if j = zFin K hK then (1 : F) else 0

private lemma neg_p1_eq_sum (F : Type) [Field F] (K : ℕ) (hK : 2 ≤ K) (hK0 : (K : F) ≠ 0)
    (i j : Fin K) :
    -p1 F K i j = ∑ a : Fin (K - 1), uVec F K hK a i * vVec F K hK a j := by
  unfold p1 uVec vVec
  by_cases hj0 : j = zFin K hK
  · subst hj0
    have hne : ∀ a : Fin (K - 1), zFin K hK ≠ sFin K hK a := by
      intro a h
      have := congrArg Fin.val h
      simp [zFin, sFin] at this
    have hsum :
        ∑ a : Fin (K - 1),
          ((if i = sFin K hK a then (1 : F) else 0) - (K : F)⁻¹) *
            (if zFin K hK = sFin K hK a then (-1 : F) else if zFin K hK = zFin K hK then 1 else 0) =
        (∑ a : Fin (K - 1), if i = sFin K hK a then (1 : F) else 0) -
          ((K - 1 : ℕ) : F) * (K : F)⁻¹ := by
      calc
        _ = ∑ a : Fin (K - 1),
              ((if i = sFin K hK a then (1 : F) else 0) - (K : F)⁻¹) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            simp [hne a]
        _ = (∑ a : Fin (K - 1), if i = sFin K hK a then (1 : F) else 0) -
              ∑ _a : Fin (K - 1), (K : F)⁻¹ := Finset.sum_sub_distrib _ _
        _ = _ := by simp
    rw [hsum]
    have hcast : ((K - 1 : ℕ) : F) = (K : F) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    rw [hcast]
    have hKinv : (K : F) * (K : F)⁻¹ = 1 := mul_inv_cancel₀ hK0
    by_cases hi0 : i = zFin K hK
    · subst hi0
      have hzero : (∑ a : Fin (K - 1), if zFin K hK = sFin K hK a then (1 : F) else 0) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        simp [hne a]
      rw [hzero]
      simp only [↓reduceIte]
      linear_combination hKinv
    · have hi_pos : 0 < i.val := by
        by_contra h
        apply hi0
        ext
        simp [zFin]
        omega
      let b : Fin (K - 1) := ⟨i.val - 1, by omega⟩
      have hone : (∑ a : Fin (K - 1), if i = sFin K hK a then (1 : F) else 0) = 1 := by
        rw [Finset.sum_eq_single b]
        · have hb : i = sFin K hK b := by
            ext
            simp [sFin, b]
            omega
          simp [hb]
        · intro a _ hab
          have hne_i : i ≠ sFin K hK a := by
            intro h
            apply hab
            ext
            have := congrArg Fin.val h
            simp [sFin, b] at this ⊢
            omega
          simp [hne_i]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      rw [hone]
      simp only [hi0, ↓reduceIte]
      linear_combination hKinv
  · have hj_pos : 0 < j.val := by
      by_contra h
      apply hj0
      ext
      simp [zFin]
      omega
    let b : Fin (K - 1) := ⟨j.val - 1, by omega⟩
    have hjb : j = sFin K hK b := by
      ext
      simp [sFin, b]
      omega
    rw [Finset.sum_eq_single b]
    · simp only [hjb, ↓reduceIte]
      ring
    · intro a _ hab
      have hne_j : j ≠ sFin K hK a := by
        intro h
        apply hab
        ext
        have := congrArg Fin.val h
        simp [sFin, b] at this ⊢
        omega
      simp [hne_j, hj0]
    · intro hb; exact absurd (Finset.mem_univ b) hb

private lemma coeff_zero_of_card_le (F : Type) [Field F] (N K d : ℕ)
    (g : (Fin N → Bool) → F)
    (hg : ∀ S : Finset (Fin N), S.card ≤ d →
      ∑ z : Fin N → Bool, g z * (∏ e ∈ S, if (z e = true) then (1 : F) else 0) = 0)
    (T : Finset (Fin N)) (hT : T.card ≤ d) :
    ∑ z : Fin N → Bool, g z * ∏ e ∈ T, ((K : F) * (if z e = true then (1 : F) else 0) + (-1 : F)) = 0 := by
  have hexp : ∀ z : Fin N → Bool,
      g z * ∏ e ∈ T, ((K : F) * (if z e = true then (1 : F) else 0) + (-1 : F)) =
      ∑ S ∈ T.powerset,
        ((K : F) ^ S.card * (-1 : F) ^ (T \ S).card) *
          (g z * ∏ e ∈ S, if z e = true then (1 : F) else 0) := by
    intro z
    rw [Finset.prod_add]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun S hS => ?_
  rw [← Finset.mul_sum]
  have hS_le : S.card ≤ d := le_trans (Finset.card_le_card (Finset.mem_powerset.mp hS)) hT
  rw [hg S hS_le, mul_zero]

private lemma card_idx_eq (N K d : ℕ) :
    Fintype.card (Σ T : { T : Finset (Fin N) // d + 1 ≤ T.card }, (↑(T.1ᶜ) → Fin (K - 1))) =
      ∑ w ∈ (Finset.range (N + 1)).filter (fun w => d + 1 ≤ w),
        Nat.choose N w * (K - 1) ^ (N - w) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  have hcompl : ∀ T : Finset (Fin N), (Tᶜ : Finset (Fin N)).card = N - T.card := by
    intro T
    rw [Finset.card_compl, Fintype.card_fin]
  simp_rw [hcompl]
  rw [← Finset.sum_subtype (Finset.univ.filter fun T : Finset (Fin N) => d + 1 ≤ T.card)
    (fun T => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
    (fun T => (K - 1) ^ (N - T.card))]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun T : Finset (Fin N) => T.card)
    (t := (Finset.range (N + 1)).filter (fun w => d + 1 ≤ w))]
  · refine Finset.sum_congr rfl fun w hw => ?_
    have hw_le : d + 1 ≤ w := (Finset.mem_filter.mp hw).2
    have hfilt :
        (Finset.univ.filter (fun T : Finset (Fin N) => d + 1 ≤ T.card)).filter
          (fun T : Finset (Fin N) => T.card = w) =
        Finset.powersetCard w (Finset.univ : Finset (Fin N)) := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hw_le, h⟩⟩
    rw [hfilt]
    rw [Finset.sum_const_nat (fun T hT => by rw [(Finset.mem_powersetCard.mp hT).2])]
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hT ⊢
    exact ⟨Nat.lt_succ_of_le (le_trans (Finset.card_le_univ T) (by simp)), hT⟩

private abbrev RankIdx (N K d : ℕ) :=
  Σ T : { T : Finset (Fin N) // d + 1 ≤ T.card }, (↑(T.1ᶜ) → Fin (K - 1))

private lemma rank_mul_le_card {F : Type} [Field F] {m n ι : Type}
    [Fintype m] [Fintype n] [Fintype ι]
    (A : Matrix m ι F) (B : Matrix ι n F) :
    (A * B).rank ≤ Fintype.card ι :=
  le_trans (Matrix.rank_mul_le_left A B) (Matrix.rank_le_card_width A)

theorem lifted_neq_matrix_rank_upper :
    ∀ {F : Type} [Field F] (N K d : ℕ), 2 ≤ K → (K : F) ≠ 0 → d ≤ N →
      ∀ g : (Fin N → Bool) → F,
        (∀ S : Finset (Fin N), S.card ≤ d →
          ∑ z : Fin N → Bool, g z * (∏ e ∈ S, if (z e = true) then (1 : F) else 0) = 0) →
        let W_g : Matrix (Fin N → Fin K) (Fin N → Fin K) F :=
          fun x y => g (fun e => decide (x e ≠ y e)) * ∏ e : Fin N, if x e = y e then (-1 : F) else 1
        W_g.rank ≤ ∑ w ∈ (Finset.range (N + 1)).filter (fun w => d + 1 ≤ w),
          Nat.choose N w * (K - 1) ^ (N - w) := by
  intro F _ N K d hK hK0 _hd g hg
  dsimp only
  let W_g : Matrix (Fin N → Fin K) (Fin N → Fin K) F :=
    fun x y => g (fun e => decide (x e ≠ y e)) * ∏ e : Fin N, if x e = y e then (-1 : F) else 1
  let c : Finset (Fin N) → F := fun T =>
    ∑ z : Fin N → Bool, g z * ∏ e ∈ T, ((K : F) * (if z e = true then (1 : F) else 0) + (-1 : F))
  let A : Matrix (Fin N → Fin K) (RankIdx N K d) F := fun x p =>
    c p.1.1 * (∏ _e ∈ p.1.1, (K : F)⁻¹) * ∏ e : ↑(p.1.1ᶜ), uVec F K hK (p.2 e) (x e.1)
  let B : Matrix (RankIdx N K d) (Fin N → Fin K) F := fun p y =>
    ∏ e : ↑(p.1.1ᶜ), vVec F K hK (p.2 e) (y e.1)
  have hW_eq : W_g = A * B := by
    ext x y
    have h1 : W_g x y =
        ∑ z : Fin N → Bool, g z * ∏ e : Fin N,
          if z e = true then (if x e ≠ y e then (1 : F) else 0)
          else (if x e = y e then (-1 : F) else 0) := by
      let z0 : Fin N → Bool := fun e => decide (x e ≠ y e)
      rw [Finset.sum_eq_single z0]
      · dsimp only [W_g, z0]
        congr 1
        refine Finset.prod_congr rfl fun e _ => ?_
        by_cases hxy : x e = y e <;> simp [hxy]
      · intro z _ hne
        have ⟨e, he⟩ : ∃ e : Fin N, z e ≠ z0 e := by
          by_contra hall
          push Not at hall
          exact hne (funext hall)
        have hprod0 :
            (∏ e' : Fin N,
              if z e' = true then (if x e' ≠ y e' then (1 : F) else 0)
              else (if x e' = y e' then (-1 : F) else 0)) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
          dsimp only [z0] at he
          by_cases hxy : x e = y e
          · simp only [hxy, ne_eq, not_true_eq_false, decide_false] at he
            have hzt : z e = true := by cases h : z e <;> simp_all
            simp [hzt, hxy]
          · simp only [hxy, ne_eq, not_false_eq_true, decide_true] at he
            have hzf : z e = false := by cases h : z e <;> simp_all
            simp [hzf, hxy]
        rw [hprod0, mul_zero]
      · intro hz0; exact absurd (Finset.mem_univ z0) hz0
    have h2 : W_g x y =
        ∑ T : Finset (Fin N), c T *
          ((∏ e ∈ T, p0 F K (x e) (y e)) * ∏ e ∈ Tᶜ, (-p1 F K (x e) (y e))) := by
      rw [h1]
      have hcoord : ∀ z : Fin N → Bool,
          g z * ∏ e : Fin N,
            (if z e = true then (if x e ≠ y e then (1 : F) else 0)
              else (if x e = y e then (-1 : F) else 0)) =
          ∑ T : Finset (Fin N),
            (g z * ∏ e ∈ T, ((K : F) * (if z e = true then (1 : F) else 0) + (-1 : F))) *
              ((∏ e ∈ T, p0 F K (x e) (y e)) * ∏ e ∈ Tᶜ, (-p1 F K (x e) (y e))) := by
        intro z
        have hstep :
            ∏ e : Fin N,
              (if z e = true then (if x e ≠ y e then (1 : F) else 0)
                else (if x e = y e then (-1 : F) else 0)) =
            ∏ e : Fin N,
              (((K : F) * (if z e = true then (1 : F) else 0) + (-1 : F)) * p0 F K (x e) (y e) +
                (-1 : F) * p1 F K (x e) (y e)) := by
          refine Finset.prod_congr rfl fun e _ => (coord_decomp F K hK0 (z e) (x e) (y e)).symm
        rw [hstep, Fintype.prod_add]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [Finset.prod_mul_distrib]
        have hneg : ∏ e ∈ Tᶜ, (-1 : F) * p1 F K (x e) (y e) = ∏ e ∈ Tᶜ, -p1 F K (x e) (y e) := by
          refine Finset.prod_congr rfl fun e _ => by ring
        rw [hneg]
        ring
      simp_rw [hcoord]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [← Finset.sum_mul]
    rw [h2]
    rw [Matrix.mul_apply]
    rw [Fintype.sum_sigma]
    have hsplit :
        ∑ T : Finset (Fin N), c T *
          ((∏ e ∈ T, p0 F K (x e) (y e)) * ∏ e ∈ Tᶜ, (-p1 F K (x e) (y e))) =
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin N) => d + 1 ≤ T.card),
          c T * ((∏ e ∈ T, p0 F K (x e) (y e)) * ∏ e ∈ Tᶜ, (-p1 F K (x e) (y e))) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun T _ hnot => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      have hc0 : c T = 0 := coeff_zero_of_card_le F N K d g hg T (by omega)
      rw [hc0, zero_mul]
    rw [hsplit]
    rw [Finset.sum_subtype (Finset.univ.filter fun T : Finset (Fin N) => d + 1 ≤ T.card)
      (p := fun T : Finset (Fin N) => d + 1 ≤ T.card)
      (fun T => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (fun T => c T * ((∏ e ∈ T, p0 F K (x e) (y e)) * ∏ e ∈ Tᶜ, (-p1 F K (x e) (y e))))]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hprod_p1 :
        ∏ e ∈ T.1ᶜ, (-p1 F K (x e) (y e)) =
        ∑ α : (↑(T.1ᶜ) → Fin (K - 1)),
          (∏ e : ↑(T.1ᶜ), uVec F K hK (α e) (x e.1)) *
          (∏ e : ↑(T.1ᶜ), vVec F K hK (α e) (y e.1)) := by
      rw [← Finset.prod_coe_sort (T.1ᶜ)]
      have hsub :
          ∏ e : ↑(T.1ᶜ), (-p1 F K (x e.1) (y e.1)) =
          ∏ e : ↑(T.1ᶜ), ∑ a : Fin (K - 1), uVec F K hK a (x e.1) * vVec F K hK a (y e.1) := by
        refine Finset.prod_congr rfl fun e _ => neg_p1_eq_sum F K hK hK0 (x e.1) (y e.1)
      rw [hsub, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.prod_mul_distrib]
    rw [hprod_p1, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    dsimp only [A, B, p0]
    ring
  change W_g.rank ≤ _
  rw [hW_eq]
  exact le_trans (rank_mul_le_card A B) (le_of_eq (card_idx_eq N K d))

end LiftedNeqRankUpper
