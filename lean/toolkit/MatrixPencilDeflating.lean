import Mathlib

/-!
# Matrix-pencil deflating-subspace lemma and sharpened mixed-split tradeoff (558cd66c056d)

Brick: MatrixPencilDeflating (over AlgebraicClosure ℚ).
DMP IM frame:
- COUNT: finrank over K = AlgebraicClosure ℚ of U (k), F' (≤ (s - 1) * k), and ker Φ (≤ k * finrank F').
- WHY-LINKS:
  1. `deflating`: for any two linear maps D0, D1 : V →ₗ[K] W between equal-dimension finite-dimensional
     vector spaces over an algebraically closed field K and k ≤ finrank K V, there exists a k-dim
     subspace U ≤ V with finrank K (U.map D0 ⊔ U.map D1) ≤ k (induction on k via eigenvector/kernel + quotient).
  2. `F'`: join of U.map D0 ⊔ U.map D1 (dim ≤ k) and U.map D_j for j ≥ 2 (each dim ≤ k, s - 2 of them),
     giving finrank K F' ≤ (s - 1) * k.
  3. Kernel inclusion: for Φ : (Fin k → Fin q → K) →ₗ[K] (Fin r → K) sending g to
     i ↦ ∑ a b, (∑ α, u α a * g α b) * A i a b, the mixed-split identity forces every g ∈ ker Φ
     to satisfy ∑ α, u α c * g α d ∈ F' for each c; linear independence of {u α} then forces g α ∈ F'
     for every α, so finrank K (ker Φ) ≤ k * finrank K F' ≤ k * ((s - 1) * k).
  4. Rank-nullity on Φ gives k * q ≤ r + k * ((s - 1) * k), hence k * (q - (s - 1) * k) ≤ r.
- TICKS: finite induction of depth k + rank-nullity on finite-dimensional K-spaces.
- BREAK: requires 2 ≤ s (to form the pencil (D0, D1)), k ≤ q (for deflating), and (s - 1) * k ≤ q
  (for Nat subtraction q - (s - 1) * k).
-/

namespace MatrixPencilDeflating

open Module

section Deflating

lemma dim_formula {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (L B : Submodule K V) :
    finrank K ↥B = finrank K ↥(B.map L.mkQ) + finrank K ↥(B ⊓ L) := by
  have h := LinearMap.finrank_range_add_finrank_ker (L.mkQ.domRestrict B)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ] at h
  have h2 : finrank K ↥(Submodule.comap B.subtype L) = finrank K ↥(B ⊓ L) := by
    rw [show Submodule.comap B.subtype L = Submodule.comap B.subtype (B ⊓ L) from ?_]
    · exact (Submodule.comapSubtypeEquivOfLe (inf_le_left : B ⊓ L ≤ B)).finrank_eq
    · ext ⟨x, hx⟩
      simp
  omega

lemma deflating {K : Type*} [Field K] [IsAlgClosed K] :
    ∀ (k : ℕ) {V W : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      [AddCommGroup W] [Module K W] [FiniteDimensional K W],
      finrank K V = finrank K W → ∀ (D0 D1 : V →ₗ[K] W), k ≤ finrank K V →
      ∃ B : Submodule K V, finrank K B = k ∧
        finrank K ↥(B.map D0 ⊔ B.map D1) ≤ k := by
  intro k
  induction k with
  | zero =>
    intro V W _ _ _ _ _ _ _ D0 D1 _
    refine ⟨⊥, by simp, ?_⟩
    simp
  | succ k ih =>
    intro V W _ _ _ _ _ _ hVW D0 D1 hk
    have hVpos : 0 < finrank K V := by omega
    have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos hVpos
    have hdep : ∃ v : V, v ≠ 0 ∧ finrank K ↥((K ∙ v).map D0 ⊔ (K ∙ v).map D1) ≤ 1 := by
      by_cases hker : LinearMap.ker D0 = ⊥
      · have hinj : Function.Injective D0 := LinearMap.ker_eq_bot.mp hker
        have hsurj : Function.Surjective D0 :=
          (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hVW).mp hinj
        let e := LinearEquiv.ofBijective D0 ⟨hinj, hsurj⟩
        have he : ∀ x, e x = D0 x := fun x => rfl
        let f : Module.End K V := (e.symm : W →ₗ[K] V) ∘ₗ D1
        obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
        obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
        refine ⟨v, hv.2, ?_⟩
        have hfv : f v = c • v := hv.apply_eq_smul
        have hD1 : D1 v = c • D0 v := by
          have h1 : e (f v) = D1 v := by simp [f]
          have h2 : e (c • v) = c • D0 v := by rw [map_smul, he]
          rw [← h1, hfv, h2]
        have hle : (K ∙ v).map D0 ⊔ (K ∙ v).map D1 ≤ K ∙ D0 v := by
          apply sup_le
          · rw [Submodule.map_span]
            apply Submodule.span_le.mpr
            rintro _ ⟨x, hx, rfl⟩
            simp only [Set.mem_singleton_iff] at hx
            subst hx
            exact Submodule.mem_span_singleton_self _
          · rw [Submodule.map_span]
            apply Submodule.span_le.mpr
            rintro _ ⟨x, hx, rfl⟩
            simp only [Set.mem_singleton_iff] at hx
            subst hx
            rw [hD1]
            exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
        calc finrank K ↥((K ∙ v).map D0 ⊔ (K ∙ v).map D1)
            ≤ finrank K ↥(K ∙ D0 v) := Submodule.finrank_mono hle
          _ ≤ 1 := finrank_span_le_card _ |>.trans (by simp)
      · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
        refine ⟨v, hv0, ?_⟩
        have hD0 : D0 v = 0 := hv
        have hle : (K ∙ v).map D0 ⊔ (K ∙ v).map D1 ≤ K ∙ D1 v := by
          apply sup_le
          · rw [Submodule.map_span]
            apply Submodule.span_le.mpr
            rintro _ ⟨x, hx, rfl⟩
            simp only [Set.mem_singleton_iff] at hx
            subst hx
            simp [hD0]
          · rw [Submodule.map_span]
            apply Submodule.span_le.mpr
            rintro _ ⟨x, hx, rfl⟩
            simp only [Set.mem_singleton_iff] at hx
            subst hx
            exact Submodule.mem_span_singleton_self _
        calc finrank K ↥((K ∙ v).map D0 ⊔ (K ∙ v).map D1)
            ≤ finrank K ↥(K ∙ D1 v) := Submodule.finrank_mono hle
          _ ≤ 1 := finrank_span_le_card _ |>.trans (by simp)
    obtain ⟨v, hv0, hM0⟩ := hdep
    set L : Submodule K V := K ∙ v with hL
    have hL1 : finrank K L = 1 := finrank_span_singleton hv0
    set M0 : Submodule K W := L.map D0 ⊔ L.map D1 with hM0def
    have hWpos : 0 < finrank K W := by omega
    obtain ⟨M, hM0M, hM1⟩ : ∃ M : Submodule K W, M0 ≤ M ∧ finrank K M = 1 := by
      by_cases h0 : M0 = ⊥
      · have hntW : Nontrivial W := Module.nontrivial_of_finrank_pos hWpos
        obtain ⟨w, hw⟩ := exists_ne (0 : W)
        refine ⟨K ∙ w, by rw [h0]; exact bot_le, finrank_span_singleton hw⟩
      · have : finrank K M0 ≠ 0 := fun h => h0 (Submodule.finrank_eq_zero.mp h)
        exact ⟨M0, le_rfl, by omega⟩
    have hqV : finrank K (V ⧸ L) = finrank K V - 1 := by
      have := Submodule.finrank_quotient_add_finrank L
      omega
    have hqW : finrank K (W ⧸ M) = finrank K W - 1 := by
      have := Submodule.finrank_quotient_add_finrank M
      omega
    have hL0 : L ≤ M.comap D0 := by
      intro x hx
      simp only [Submodule.mem_comap]
      exact hM0M ((le_sup_left : L.map D0 ≤ M0) (Submodule.mem_map_of_mem hx))
    have hL1' : L ≤ M.comap D1 := by
      intro x hx
      simp only [Submodule.mem_comap]
      exact hM0M ((le_sup_right : L.map D1 ≤ M0) (Submodule.mem_map_of_mem hx))
    let D0' := L.mapQ M D0 hL0
    let D1' := L.mapQ M D1 hL1'
    have hk' : k ≤ finrank K (V ⧸ L) := by omega
    obtain ⟨B', hB'dim, hB'img⟩ := ih (by omega : finrank K (V ⧸ L) = finrank K (W ⧸ M)) D0' D1' hk'
    refine ⟨B'.comap L.mkQ, ?_, ?_⟩
    · have hsurj : Function.Surjective L.mkQ := Submodule.mkQ_surjective L
      have hmap : (B'.comap L.mkQ).map L.mkQ = B' := Submodule.map_comap_eq_of_surjective hsurj _
      have hLB : L ≤ B'.comap L.mkQ := by
        intro x hx
        simp only [Submodule.mem_comap]
        have : L.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero L).mpr hx
        rw [this]
        exact B'.zero_mem
      have hd := dim_formula L (B'.comap L.mkQ)
      rw [hmap, inf_eq_right.mpr hLB, hB'dim, hL1] at hd
      omega
    · set B := B'.comap L.mkQ with hB
      set S : Submodule K W := B.map D0 ⊔ B.map D1 with hS
      have hd := dim_formula M S
      have himg : S.map M.mkQ ≤ B'.map D0' ⊔ B'.map D1' := by
        rw [hS, Submodule.map_sup]
        apply sup_le
        · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          apply Submodule.mem_sup_left
          exact ⟨L.mkQ x, hx, rfl⟩
        · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          apply Submodule.mem_sup_right
          exact ⟨L.mkQ x, hx, rfl⟩
      have h1 : finrank K ↥(S.map M.mkQ) ≤ k := (Submodule.finrank_mono himg).trans hB'img
      have h2 : finrank K ↥(S ⊓ M) ≤ 1 := (Submodule.finrank_mono inf_le_right).trans hM1.le
      omega

end Deflating

lemma finrank_sup_le {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (P Q : Submodule K V) :
    finrank K ↥(P ⊔ Q) ≤ finrank K ↥P + finrank K ↥Q := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq P Q
  omega

lemma finrank_finset_sup_le {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (t : Finset ι) (f : ι → Submodule K V) :
    finrank K ↥(t.sup f) ≤ ∑ i ∈ t, finrank K ↥(f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    exact (finrank_sup_le (f a) (t.sup f)).trans (Nat.add_le_add_left ih _)

theorem sharpened_mixed_split_tradeoff :
    ∀ (q r s k : ℕ) (A B : Fin r → Fin q → Fin q → ℚ) (C D : Fin s → Fin q → Fin q → ℚ),
      2 ≤ s → k ≤ q → (s - 1) * k ≤ q →
      (∀ a b c d : Fin q,
        (∑ i, A i a b * B i c d) + (∑ j, C j b c * D j a d) =
          if a = c ∧ b = d then (1 : ℚ) else 0) →
      k * (q - (s - 1) * k) ≤ r := by
  intro q r s k A B C D hs hk hsk hid
  let K := AlgebraicClosure ℚ
  let ι : ℚ →+* K := algebraMap ℚ K
  have hidK : ∀ a b c d : Fin q,
      (∑ i : Fin r, ι (A i a b) * ι (B i c d)) + (∑ j : Fin s, ι (C j b c) * ι (D j a d)) =
        if a = c ∧ b = d then (1 : K) else 0 := by
    intro a b c d
    have h := congr_arg ι (hid a b c d)
    simp only [map_add, map_sum, map_mul, apply_ite ι, map_one, map_zero] at h
    exact h
  let Dlin : Fin s → (Fin q → K) →ₗ[K] (Fin q → K) := fun j =>
    { toFun := fun v d => ∑ a : Fin q, ι (D j a d) * v a
      map_add' := fun v w => by ext d; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        ext d
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        ring }
  have hfinq : finrank K (Fin q → K) = q := Module.finrank_fin_fun K
  let j0 : Fin s := ⟨0, by omega⟩
  let j1 : Fin s := ⟨1, by omega⟩
  have hkV : k ≤ finrank K (Fin q → K) := by rw [hfinq]; exact hk
  obtain ⟨U, hUdim, hU01⟩ := deflating k (rfl : finrank K (Fin q → K) = finrank K (Fin q → K))
    (Dlin j0) (Dlin j1) hkV
  let rest : Finset (Fin s) := Finset.univ.filter (fun j => j ≠ j0 ∧ j ≠ j1)
  let F' : Submodule K (Fin q → K) :=
    (U.map (Dlin j0) ⊔ U.map (Dlin j1)) ⊔ rest.sup (fun j => U.map (Dlin j))
  have hF'mem : ∀ (j : Fin s) (v : Fin q → K), v ∈ U → Dlin j v ∈ F' := by
    intro j v hv
    by_cases h0 : j = j0
    · subst h0
      exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_map_of_mem hv))
    · by_cases h1 : j = j1
      · subst h1
        exact Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_map_of_mem hv))
      · apply Submodule.mem_sup_right
        have hj : j ∈ rest := Finset.mem_filter.mpr ⟨Finset.mem_univ j, h0, h1⟩
        exact (Finset.le_sup (f := fun j => U.map (Dlin j)) hj) (Submodule.mem_map_of_mem hv)
  have hrest_card : rest.card = s - 2 := by
    have hj01 : j0 ≠ j1 := by simp [j0, j1]
    have heq : rest = sdiff Finset.univ {j0, j1} := by
      ext j
      simp [rest]
    rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hj01]
  have hF'dim : finrank K ↥F' ≤ (s - 1) * k := by
    have h1 := finrank_sup_le (U.map (Dlin j0) ⊔ U.map (Dlin j1))
      (rest.sup (fun j => U.map (Dlin j)))
    have h2 := finrank_finset_sup_le rest (fun j => U.map (Dlin j))
    have h3 : ∀ j ∈ rest, finrank K ↥(U.map (Dlin j)) ≤ k := by
      intro j _
      have := Submodule.finrank_map_le (Dlin j) U
      omega
    have h4 : ∑ j ∈ rest, finrank K ↥(U.map (Dlin j)) ≤ (s - 2) * k := by
      calc ∑ j ∈ rest, finrank K ↥(U.map (Dlin j))
          ≤ ∑ _j ∈ rest, k := Finset.sum_le_sum h3
        _ = rest.card * k := by simp
        _ = (s - 2) * k := by rw [hrest_card]
    have h5 : k + (s - 2) * k = (s - 1) * k := by
      cases s with
      | zero => omega
      | succ s' =>
        cases s' with
        | zero => omega
        | succ s'' =>
          simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
          ring
    calc finrank K ↥F'
        ≤ finrank K ↥(U.map (Dlin j0) ⊔ U.map (Dlin j1)) +
            finrank K ↥(rest.sup (fun j => U.map (Dlin j))) := h1
      _ ≤ k + ∑ j ∈ rest, finrank K ↥(U.map (Dlin j)) := Nat.add_le_add hU01 h2
      _ ≤ k + (s - 2) * k := Nat.add_le_add_left h4 k
      _ = (s - 1) * k := h5
  let bU : Basis (Fin k) K U := Module.finBasisOfFinrankEq K U hUdim
  let u : Fin k → (Fin q → K) := fun α => (bU α : Fin q → K)
  have hu_mem : ∀ α, u α ∈ U := fun α => (bU α).2
  have hu_indep : LinearIndependent K u := by
    have h1 : LinearIndependent K (fun α => (bU α : U)) := bU.linearIndependent
    exact h1.map' U.subtype (Submodule.ker_subtype U)
  let Φ : (Fin k → Fin q → K) →ₗ[K] (Fin r → K) :=
    { toFun := fun g i => ∑ a : Fin q, ∑ b : Fin q, (∑ α : Fin k, u α a * g α b) * ι (A i a b)
      map_add' := fun g1 g2 => by
        ext i
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, add_mul]
      map_smul' := fun c g => by
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        ring }
  let P : Submodule K (Fin k → Fin q → K) := Submodule.pi Set.univ (fun _ => F')
  have hker_le : LinearMap.ker Φ ≤ P := by
    intro g hg
    rw [LinearMap.mem_ker] at hg
    have hΦ0 : ∀ i : Fin r,
        ∑ a : Fin q, ∑ b : Fin q, (∑ α : Fin k, u α a * g α b) * ι (A i a b) = 0 :=
      fun i => congr_fun hg i
    have hrow : ∀ c : Fin q, (fun d : Fin q => ∑ α : Fin k, u α c * g α d) ∈ F' := by
      intro c
      have heq : (fun d : Fin q => ∑ α : Fin k, u α c * g α d) =
          ∑ j : Fin s, ∑ b : Fin q, ∑ α : Fin k, (ι (C j b c) * g α b) • Dlin j (u α) := by
        ext d
        have hLHS : ∑ α : Fin k, u α c * g α d =
            ∑ a : Fin q, ∑ b : Fin q, (∑ α : Fin k, u α a * g α b) *
              (if a = c ∧ b = d then (1 : K) else 0) := by
          rw [Finset.sum_eq_single c]
          · rw [Finset.sum_eq_single d]
            · simp
            · intro b _ hbd; simp [hbd]
            · intro hd; exact absurd (Finset.mem_univ d) hd
          · intro a _ hac
            apply Finset.sum_eq_zero
            intro b _
            simp [hac]
          · intro hc; exact absurd (Finset.mem_univ c) hc
        rw [hLHS]
        have hsub :
            (∑ a : Fin q, ∑ b : Fin q, (∑ α : Fin k, u α a * g α b) *
              (if a = c ∧ b = d then (1 : K) else 0)) =
            (∑ i : Fin r, (∑ a : Fin q, ∑ b : Fin q,
              (∑ α : Fin k, u α a * g α b) * ι (A i a b)) * ι (B i c d)) +
            (∑ j : Fin s, ∑ b : Fin q, ∑ α : Fin k,
              (ι (C j b c) * g α b) * (∑ a : Fin q, ι (D j a d) * u α a)) := by
          simp_rw [← hidK]
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          · simp_rw [Finset.mul_sum]
            conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            ring
          · simp_rw [Finset.mul_sum]
            conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            simp only [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun α _ => ?_
            refine Finset.sum_congr rfl fun a _ => ?_
            ring
        rw [hsub]
        have hzero : (∑ i : Fin r, (∑ a : Fin q, ∑ b : Fin q,
            (∑ α : Fin k, u α a * g α b) * ι (A i a b)) * ι (B i c d)) = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          rw [hΦ0 i, zero_mul]
        rw [hzero, zero_add]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; rfl
      rw [heq]
      refine Submodule.sum_mem F' fun j _ => Submodule.sum_mem F' fun b _ =>
        Submodule.sum_mem F' fun α _ => Submodule.smul_mem F' _ (hF'mem j (u α) (hu_mem α))
    intro α _
    change g α ∈ F'
    rw [← Submodule.Quotient.mk_eq_zero F']
    let bQ := Module.finBasis K ((Fin q → K) ⧸ F')
    apply bQ.ext_elem
    intro t
    rw [map_zero]
    have hlin : ∑ β : Fin k, (bQ.coord t (F'.mkQ (g β))) • u β = 0 := by
      ext c
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have h1 : F'.mkQ (fun d : Fin q => ∑ β : Fin k, u β c * g β d) = 0 :=
        (Submodule.Quotient.mk_eq_zero F').mpr (hrow c)
      have h2 : (fun d : Fin q => ∑ β : Fin k, u β c * g β d) =
          ∑ β : Fin k, u β c • g β := by
        ext d; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [h2, map_sum] at h1
      simp only [map_smul] at h1
      have h3 := congr_arg (bQ.coord t) h1
      simp only [map_sum, map_smul, map_zero, smul_eq_mul] at h3
      convert h3 using 1
      refine Finset.sum_congr rfl fun β _ => mul_comm _ _
    have h0 := Fintype.linearIndependent_iff.mp hu_indep (fun β => bQ.coord t (F'.mkQ (g β))) hlin α
    exact h0
  let eP : ↥P ≃ₗ[K] (Fin k → ↥F') :=
    { toFun := fun ⟨g, hg⟩ α => ⟨g α, hg α (Set.mem_univ α)⟩
      invFun := fun f => ⟨fun α => (f α : Fin q → K), fun α _ => (f α).2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hPdim : finrank K ↥P = k * finrank K ↥F' := by
    rw [eP.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  have hdom : finrank K (Fin k → Fin q → K) = k * q := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, hfinq]
  have hrng : finrank K (LinearMap.range Φ) ≤ r := by
    calc finrank K (LinearMap.range Φ)
        ≤ finrank K (Fin r → K) := Submodule.finrank_le _
      _ = r := Module.finrank_fin_fun K
  have hker_dim : finrank K (LinearMap.ker Φ) ≤ k * ((s - 1) * k) := by
    calc finrank K (LinearMap.ker Φ)
        ≤ finrank K ↥P := Submodule.finrank_mono hker_le
      _ = k * finrank K ↥F' := hPdim
      _ ≤ k * ((s - 1) * k) := Nat.mul_le_mul_left k hF'dim
  have hkq : k * q ≤ r + k * ((s - 1) * k) := by omega
  have hsub : k * (q - (s - 1) * k) + k * ((s - 1) * k) = k * q := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hsk]
  omega

end MatrixPencilDeflating
