import Mathlib

open Polynomial

private lemma coeff_sum_finset {F ι : Type} [CommSemiring F] (S : Finset ι) (f : ι → Polynomial F) (k : ℕ) :
    (∑ i ∈ S, f i).coeff k = ∑ i ∈ S, (f i).coeff k := by
  exact map_sum (Polynomial.lcoeff F k) f S

private lemma eval_sum_finset {F ι : Type} [CommSemiring F] (S : Finset ι) (f : ι → Polynomial F) (x : F) :
    (∑ i ∈ S, f i).eval x = ∑ i ∈ S, (f i).eval x := by
  exact map_sum (Polynomial.evalRingHom x) f S

private lemma eval_comp_C_mul_X {F : Type} [CommSemiring F] (f : Polynomial F) (c x : F) :
    (f.comp (C c * X)).eval x = f.eval (c * x) := by
  simp [eval_comp]

private lemma coeff_comp_C_mul_X {F : Type} [CommSemiring F] (f : Polynomial F) (c : F) (j : ℕ) :
    (f.comp (C c * X)).coeff j = f.coeff j * c ^ j := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [add_comp, hp, hq, add_mul]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow,
      ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; ring
    · simp

private lemma natDegree_comp_C_mul_X_le {F : Type} [CommSemiring F] (f : Polynomial F) (c : F) :
    (f.comp (C c * X)).natDegree ≤ f.natDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_
  intro k hk
  rw [coeff_comp_C_mul_X, Polynomial.coeff_eq_zero_of_natDegree_lt hk, zero_mul]

private lemma exists_interp {F : Type} [Field F] {n m s d D : ℕ}
    (γ : F) (α : Fin n → F) (y : Fin n → Fin m → F)
    (hs : s ≤ m)
    (hcount : n * (m - s + 1) < (s + 1) * (D + 1) + d) :
    ∃ (A₀ : Polynomial F) (A : Fin s → Polynomial F),
      (A₀ ≠ 0 ∨ ∃ r : Fin s, A r ≠ 0) ∧
      A₀.natDegree ≤ D + d ∧
      (∀ r : Fin s, (A r).natDegree ≤ D) ∧
      ∀ (i : Fin n) (j : ℕ) (hj : j + s ≤ m),
        A₀.eval (γ ^ j * α i) +
          ∑ r : Fin s, (A r).eval (γ ^ j * α i) *
            y i ⟨j + r.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt j) hj⟩ = 0 := by
  let V := (Fin (D + d + 1) → F) × (Fin s → Fin (D + 1) → F)
  let W_cod := Fin n × Fin (m - s + 1) → F
  let toPoly0 : (Fin (D + d + 1) → F) →ₗ[F] Polynomial F :=
    { toFun := fun c => ∑ k : Fin (D + d + 1), C (c k) * X ^ k.val
      map_add' := fun c₁ c₂ => by
        simp [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        simp [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, Finset.mul_sum,
          Polynomial.smul_eq_C_mul] }
  let toPolyR : (Fin (D + 1) → F) →ₗ[F] Polynomial F :=
    { toFun := fun c => ∑ k : Fin (D + 1), C (c k) * X ^ k.val
      map_add' := fun c₁ c₂ => by
        simp [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        simp [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, Finset.mul_sum,
          Polynomial.smul_eq_C_mul] }
  have hdeg0 : ∀ c, (toPoly0 c).natDegree ≤ D + d := by
    intro c
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
    intro k _
    exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (Nat.lt_succ_iff.mp k.isLt)
  have hdegR : ∀ c, (toPolyR c).natDegree ≤ D := by
    intro c
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
    intro k _
    exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (Nat.lt_succ_iff.mp k.isLt)
  have hcoeff0 : ∀ c (k : Fin (D + d + 1)), (toPoly0 c).coeff k.val = c k := by
    intro c k
    simp [toPoly0, ← Fin.ext_iff]
  have hcoeffR : ∀ c (k : Fin (D + 1)), (toPolyR c).coeff k.val = c k := by
    intro c k
    simp [toPolyR, ← Fin.ext_iff]
  let L : V →ₗ[F] W_cod :=
    { toFun := fun v p =>
        let i := p.1
        let j := p.2
        have hj : j.val + s ≤ m := by omega
        (toPoly0 v.1).eval (γ ^ j.val * α i) +
          ∑ r : Fin s, (toPolyR (v.2 r)).eval (γ ^ j.val * α i) *
            y i ⟨j.val + r.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt j.val) hj⟩
      map_add' := fun v₁ v₂ => by
        funext p
        change (toPoly0 (v₁.1 + v₂.1)).eval _ +
            ∑ r : Fin s, (toPolyR (v₁.2 r + v₂.2 r)).eval _ * _ =
          ((toPoly0 v₁.1).eval _ + ∑ r : Fin s, (toPolyR (v₁.2 r)).eval _ * _) +
          ((toPoly0 v₂.1).eval _ + ∑ r : Fin s, (toPolyR (v₂.2 r)).eval _ * _)
        simp only [map_add, eval_add, add_mul, Finset.sum_add_distrib]
        ring
      map_smul' := fun a v => by
        funext p
        change (toPoly0 (a • v.1)).eval _ +
            ∑ r : Fin s, (toPolyR (a • v.2 r)).eval _ * _ =
          a * ((toPoly0 v.1).eval _ + ∑ r : Fin s, (toPolyR (v.2 r)).eval _ * _)
        simp only [map_smul, eval_smul, smul_eq_mul, mul_add, Finset.mul_sum, mul_assoc] }
  have hfinV : Module.finrank F V = (s + 1) * (D + 1) + d := by
    simp [V, Module.finrank_prod, Module.finrank_pi_fintype]
    ring
  have hfinW : Module.finrank F W_cod = n * (m - s + 1) := by
    simp [W_cod, Fintype.card_prod]
  have hlt : Module.finrank F W_cod < Module.finrank F V := by
    rw [hfinV, hfinW]; exact hcount
  have hker : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨toPoly0 v.1, fun r => toPolyR (v.2 r), ?_, hdeg0 v.1, fun r => hdegR (v.2 r), ?_⟩
  · by_contra hzero
    push Not at hzero
    apply hv_ne
    apply Prod.ext
    · funext k
      have h1 := congr_arg (fun p : Polynomial F => p.coeff k.val) hzero.1
      simpa [hcoeff0] using h1
    · funext r k
      have h2 := congr_arg (fun p : Polynomial F => p.coeff k.val) (hzero.2 r)
      simpa [hcoeffR] using h2
  · intro i j hj
    have hjlt : j < m - s + 1 := by omega
    have hL := congr_fun (LinearMap.mem_ker.mp hv_mem) (i, ⟨j, hjlt⟩)
    simpa [L] using hL

theorem t_c1462b2dae0b :
    ∀ {F : Type} [Field F] [DecidableEq F] {n m s d D : ℕ} (γ : F) (α : Fin n → F)
      (y : Fin n → Fin m → F), 1 ≤ s → s ≤ m →
      Function.Injective (fun p : Fin n × Fin m => γ ^ p.2.val * α p.1) →
      Function.Injective (fun j : Fin (d + 1) => γ ^ j.val) →
      n * (m - s + 1) < (s + 1) * (D + 1) + d →
      let IsInterp := fun (A₀ : Polynomial F) (A : Fin s → Polynomial F) =>
        (A₀ ≠ 0 ∨ ∃ r : Fin s, A r ≠ 0) ∧ A₀.natDegree ≤ D + d ∧
        (∀ r : Fin s, (A r).natDegree ≤ D) ∧
        ∀ (i : Fin n) (j : ℕ) (hj : j + s ≤ m),
          A₀.eval (γ ^ j * α i) +
            ∑ r : Fin s, (A r).eval (γ ^ j * α i) *
              y i ⟨j + r.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt j) hj⟩ = 0;
      let agree := fun f : Polynomial F =>
        (Finset.univ.filter (fun i : Fin n => ∀ j : Fin m, f.eval (γ ^ j.val * α i) = y i j)).card;
      ∃ (f₀ : Polynomial F) (W : Submodule F (Polynomial F)),
        Module.Finite F W ∧ Module.finrank F W ≤ s - 1 ∧
        ∀ f : Polynomial F, f.natDegree ≤ d → D + d < agree f * (m - s + 1) → f - f₀ ∈ W := by
  intro F _ _ n m s d D γ α y hs1 hsm hα hγ hcount _IsInterp agree
  obtain ⟨A₀, A, hne, hdegA₀, hdegA, hinterp⟩ := exists_interp γ α y hsm hcount
  have hfunc : ∀ f : Polynomial F, f.natDegree ≤ d → D + d < agree f * (m - s + 1) →
      A₀ + ∑ r : Fin s, A r * f.comp (C (γ ^ r.val) * X) = 0 := by
    intro f hdegf hagree
    set R : Polynomial F := A₀ + ∑ r : Fin s, A r * f.comp (C (γ ^ r.val) * X)
    have hdegR : R.natDegree ≤ D + d := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le hdegA₀ ?_)
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
      intro r _
      exact le_trans (Polynomial.natDegree_mul_le)
        (Nat.add_le_add (hdegA r) (le_trans (natDegree_comp_C_mul_X_le f _) hdegf))
    by_contra hRne
    let S_i := Finset.univ.filter (fun i : Fin n => ∀ j : Fin m, f.eval (γ ^ j.val * α i) = y i j)
    let pts : Finset (Fin n × Fin m) :=
      S_i.biUnion (fun i =>
        (Finset.univ : Finset (Fin (m - s + 1))).map
          ⟨fun j => (i, ⟨j.val, by omega⟩), by
            intro a b h
            simp only [Prod.mk.injEq, Fin.mk.injEq] at h
            exact Fin.ext h.2⟩)
    have hpts_card : pts.card = agree f * (m - s + 1) := by
      rw [Finset.card_biUnion]
      · simp [agree, S_i, Finset.sum_const, smul_eq_mul]
      · intro i₁ _ i₂ _ hne_i
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_map] at hp1 hp2
        obtain ⟨_, _, rfl⟩ := hp1
        obtain ⟨_, _, heq⟩ := hp2
        exact hne_i (congr_arg Prod.fst heq).symm
    let rootsSet : Finset F := pts.image (fun p => γ ^ p.2.val * α p.1)
    have hroots_card : rootsSet.card = agree f * (m - s + 1) := by
      rw [Finset.card_image_of_injective _ hα, hpts_card]
    have hroots_sub : rootsSet ⊆ R.roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hRne, Polynomial.IsRoot.def]
      simp only [rootsSet, Finset.mem_image] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      simp only [pts, Finset.mem_biUnion, Finset.mem_map] at hp
      obtain ⟨i, hi, j, _, rfl⟩ := hp
      have hi_eq : ∀ t : Fin m, f.eval (γ ^ t.val * α i) = y i t := (Finset.mem_filter.mp hi).2
      have hj : j.val + s ≤ m := by omega
      have hevalR : R.eval (γ ^ j.val * α i) =
          A₀.eval (γ ^ j.val * α i) +
            ∑ r : Fin s, (A r).eval (γ ^ j.val * α i) *
              f.eval (γ ^ r.val * (γ ^ j.val * α i)) := by
        simp only [R, eval_add, eval_sum_finset, eval_mul, eval_comp_C_mul_X]
      change R.eval (γ ^ j.val * α i) = 0
      rw [hevalR]
      have hterm : ∀ r : Fin s,
          f.eval (γ ^ r.val * (γ ^ j.val * α i)) =
          y i ⟨j.val + r.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt j.val) hj⟩ := by
        intro r
        have hpow : γ ^ r.val * (γ ^ j.val * α i) = γ ^ (j.val + r.val) * α i := by
          rw [pow_add]; ring
        rw [hpow]
        exact hi_eq ⟨j.val + r.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt j.val) hj⟩
      simp_rw [hterm]
      exact hinterp i j.val hj
    have hle1 : rootsSet.card ≤ R.roots.toFinset.card := Finset.card_le_card hroots_sub
    have hle2 : R.roots.toFinset.card ≤ R.roots.card := Multiset.toFinset_card_le R.roots
    have hle3 : R.roots.card ≤ R.natDegree := Polynomial.card_roots' R
    omega
  by_cases hex : ∃ f : Polynomial F, f.natDegree ≤ d ∧ D + d < agree f * (m - s + 1)
  · obtain ⟨f₀, hf₀_deg, hf₀_ag⟩ := hex
    have hR₀ := hfunc f₀ hf₀_deg hf₀_ag
    have hA_ne : ∃ r : Fin s, A r ≠ 0 := by
      by_contra hA0
      push Not at hA0
      have hA₀_eq : A₀ = 0 := by
        have hsum : (∑ r : Fin s, A r * f₀.comp (C (γ ^ r.val) * X)) = 0 :=
          Finset.sum_eq_zero fun r _ => by rw [hA0 r, zero_mul]
        rw [hsum, add_zero] at hR₀
        exact hR₀
      rcases hne with h1 | h2
      · exact h1 hA₀_eq
      · obtain ⟨r, hr⟩ := h2; exact hr (hA0 r)
    have hex_v : ∃ k : ℕ, ∃ r : Fin s, (A r).coeff k ≠ 0 := by
      obtain ⟨r, hr⟩ := hA_ne
      by_contra hall
      push Not at hall
      exact hr (by ext k; simpa using hall k r)
    let v : ℕ := Nat.find hex_v
    have hv_spec : ∃ r : Fin s, (A r).coeff v ≠ 0 := Nat.find_spec hex_v
    have hv_min : ∀ k < v, ∀ r : Fin s, (A r).coeff k = 0 := by
      intro k hk r
      by_contra hck
      exact Nat.find_min hex_v hk ⟨r, hck⟩
    let B : Polynomial F := ∑ r : Fin s, C ((A r).coeff v) * X ^ r.val
    have hB_coeff : ∀ r : Fin s, B.coeff r.val = (A r).coeff v := by
      intro r
      simp [B, ← Fin.ext_iff]
    have hB_ne : B ≠ 0 := by
      obtain ⟨r, hr⟩ := hv_spec
      intro hB0
      have := congr_arg (fun p : Polynomial F => p.coeff r.val) hB0
      rw [hB_coeff r, coeff_zero] at this
      exact hr this
    have hB_deg : B.natDegree ≤ s - 1 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
      intro r _
      exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (by omega)
    let degSub : Submodule F (Polynomial F) := Polynomial.degreeLT F (d + 1)
    let homMap : Polynomial F →ₗ[F] Polynomial F :=
      { toFun := fun g => ∑ r : Fin s, A r * g.comp (C (γ ^ r.val) * X)
        map_add' := fun g₁ g₂ => by
          simp [add_comp, mul_add, Finset.sum_add_distrib]
        map_smul' := fun a g => by
          simp [Polynomial.smul_eq_C_mul, mul_comp, C_comp, mul_left_comm, Finset.mul_sum] }
    let W : Submodule F (Polynomial F) := degSub ⊓ LinearMap.ker homMap
    have hW_fin : Module.Finite F W := by
      have hdeg_fin : Module.Finite F degSub := by
        have hle : degSub ≤ Submodule.span F ((Finset.range (d + 1)).image (fun k => (X : Polynomial F) ^ k)) := by
          intro p hp
          rw [Polynomial.mem_degreeLT] at hp
          have hp' : p = ∑ k ∈ Finset.range (d + 1), C (p.coeff k) * X ^ k := by
            conv_lhs => rw [Polynomial.as_sum_range' p (d + 1) (by
              have hcz := (Polynomial.degree_lt_iff_coeff_zero p (d + 1)).mp hp
              exact Nat.lt_of_le_of_lt (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun m hm => hcz m (by omega))) (Nat.lt_succ_self d))]
            exact Finset.sum_congr rfl fun k _ => (Polynomial.C_mul_X_pow_eq_monomial).symm
          rw [hp']
          refine Submodule.sum_mem _ fun k hk => ?_
          rw [← Polynomial.smul_eq_C_mul]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ hk))
        exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
      exact Module.Finite.of_injective (Submodule.inclusion inf_le_left) (Submodule.inclusion_injective inf_le_left)
    let Z_set : Finset (Fin (d + 1)) := Finset.univ.filter (fun k : Fin (d + 1) => B.eval (γ ^ k.val) = 0)
    have hZ_card : Z_set.card ≤ s - 1 := by
      let img := Z_set.image (fun k : Fin (d + 1) => γ ^ k.val)
      have himg_card : img.card = Z_set.card := Finset.card_image_of_injective _ hγ
      have himg_sub : img ⊆ B.roots.toFinset := by
        intro x hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hB_ne, Polynomial.IsRoot.def]
        simp only [img, Finset.mem_image] at hx
        obtain ⟨k, hk, rfl⟩ := hx
        exact (Finset.mem_filter.mp hk).2
      have h1 : img.card ≤ B.roots.toFinset.card := Finset.card_le_card himg_sub
      have h2 : B.roots.toFinset.card ≤ B.roots.card := Multiset.toFinset_card_le B.roots
      have h3 : B.roots.card ≤ B.natDegree := Polynomial.card_roots' B
      omega
    let φ : W →ₗ[F] (Z_set → F) :=
      { toFun := fun g k => g.1.coeff k.1.val
        map_add' := fun g₁ g₂ => by funext k; simp
        map_smul' := fun a g => by funext k; simp }
    have hφ_inj : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro g hg
      have hφ0 : ∀ k : Fin (d + 1), B.eval (γ ^ k.val) = 0 → g.1.coeff k.val = 0 := by
        intro k hk
        have := congr_fun (LinearMap.mem_ker.mp hg) ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
        simpa [φ] using this
      have hg_deg : g.1.natDegree ≤ d := by
        have hlt := Polynomial.mem_degreeLT.mp g.2.1
        have hcz := (Polynomial.degree_lt_iff_coeff_zero g.1 (d + 1)).mp hlt
        exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun m hm => hcz m (by omega))
      have hg_hom : ∑ r : Fin s, A r * g.1.comp (C (γ ^ r.val) * X) = 0 :=
        LinearMap.mem_ker.mp g.2.2
      have hcoeff_zero : ∀ k : ℕ, g.1.coeff k = 0 := by
        intro k
        induction k using Nat.strong_induction_on with
        | ind k ih =>
          by_cases hkd : k ≤ d
          · by_cases hBk : B.eval (γ ^ k) = 0
            · exact hφ0 ⟨k, Nat.lt_succ_of_le hkd⟩ hBk
            · have hc := congr_arg (fun p : Polynomial F => p.coeff (v + k)) hg_hom
              rw [coeff_zero, coeff_sum_finset] at hc
              have hterm_eq : ∀ r : Fin s,
                  (A r * g.1.comp (C (γ ^ r.val) * X)).coeff (v + k) =
                    (A r).coeff v * (g.1.coeff k * (γ ^ k) ^ r.val) := by
                intro r
                rw [coeff_mul]
                rw [Finset.sum_eq_single (v, k)]
                · rw [coeff_comp_C_mul_X, ← pow_mul, mul_comm r.val k, pow_mul]
                · intro ab hab hne_vk
                  simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hab
                  by_cases ha : ab.1 < v
                  · rw [hv_min ab.1 ha r, zero_mul]
                  · have hb : ab.2 < k := by
                      rcases eq_or_lt_of_le (not_lt.mp ha) with heq | hgt
                      · exfalso; apply hne_vk; exact Prod.ext heq.symm (by omega)
                      · omega
                    rw [coeff_comp_C_mul_X, ih ab.2 hb, zero_mul, mul_zero]
                · intro hnot
                  exfalso; exact hnot (by simp)
              simp_rw [hterm_eq] at hc
              have hB_eval : B.eval (γ ^ k) = ∑ r : Fin s, (A r).coeff v * (γ ^ k) ^ r.val := by
                simp [B, eval_sum_finset]
              have hprod : B.eval (γ ^ k) * g.1.coeff k = 0 := by
                rw [hB_eval, Finset.sum_mul]
                convert hc using 1
                refine Finset.sum_congr rfl fun r _ => ?_
                ring
              exact (mul_eq_zero.mp hprod).resolve_left hBk
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      exact Subtype.ext (by ext k; simp [hcoeff_zero k])
    have hW_rank : Module.finrank F W ≤ s - 1 := by
      have h1 := LinearMap.finrank_le_finrank_of_injective hφ_inj
      have h2 : Module.finrank F (Z_set → F) = Z_set.card := by simp
      omega
    refine ⟨f₀, W, hW_fin, hW_rank, ?_⟩
    intro f hdegf hagree
    refine ⟨?_, ?_⟩
    · show f - f₀ ∈ degSub
      rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      rw [coeff_sub, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < m),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f₀.natDegree < m), sub_zero]
    · show f - f₀ ∈ LinearMap.ker homMap
      rw [LinearMap.mem_ker]
      have hRf := hfunc f hdegf hagree
      have hdiff : (A₀ + ∑ r : Fin s, A r * f.comp (C (γ ^ r.val) * X)) -
                   (A₀ + ∑ r : Fin s, A r * f₀.comp (C (γ ^ r.val) * X)) = 0 := by
        rw [hRf, hR₀, sub_self]
      simpa [homMap, sub_comp, mul_sub, Finset.sum_sub_distrib] using hdiff
  · push Not at hex
    refine ⟨0, ⊥, inferInstance, by simp, ?_⟩
    intro f hdegf hagree
    exact absurd hagree (not_lt.mpr (hex f hdegf))

#print axioms t_c1462b2dae0b
