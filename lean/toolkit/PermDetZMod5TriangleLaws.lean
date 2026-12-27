import Mathlib

/-!
# PermDetZMod5TriangleLaws — Complementary-Triangle Zero-Edge Forcing for `(0,2,4,4)` & `(0,3,3,4)`,
  `O334`-Pairing Dichotomy, Exact `(2,2,3,3)` Sum/Equality Dichotomy, and Global `O2233`
  Non-Isolation on `K_5` for `74a155dd9008`

## Verbose IM Frame (DMP / PDL)
- **COUNT:** 1 quadratic-residue obstruction (`zmod5_quad_res_obstruction`);
  2 `IsOrbit0244` complementary-triangle zero-edge forcing theorems
  (`orbit_0244_complementary_has_zero_edge`, `orbit_0244_any_complementary_has_zero_edge`);
  3 `IsOrbit0334` complementary-triangle dichotomy & pairing theorems
  (`orbit_0334_complementary_dichotomy`, `orbit_0334_any_complementary_has_zero_edge`,
  `orbit_0334_any_complementary_no_mixed_0023_0334`);
  4 `IsOrbit2233` complementary-triangle dichotomy & global `K_5` non-isolation theorems
  (`half_pair_2233_classify`, `orbit_2233_complementary_dichotomy`,
  `orbit_2233_any_complementary_has_2233`, `orbit_2233_non_isolated_on_K5`);
  and 2 sharpness BREAK witnesses (`break_0244_two_nonzeros_realized`,
  `break_2233_law2_sum_realized`).
- **WHY-LINKS:**
  - Directly extends toolkit bricks `2nl` (`PermDetZMod5DiagObs.lean`), `2nm`
    (`PermDetZMod5OrbitStruct.lean`), and `2nn` (`PermDetZMod5OrbitCollapse.lean`) for the
    live open 30p certified-cut piece `74a155dd9008` (piece 1 of 3 of `4b71a43678c7`,
    `R_{F_5}(perm_5) >= 5` full-support half, question `4fa5e4a46e08`).
  - For `edgeV B i j = ![0, 2, 4, 4]` or `![0, 3, 3, 4]`, the 4 surviving `S_3` pairs on the
    complementary triangle `{a, b, c}` split into two exact branches:
    (A) `P_0 = (4,4,4,3,3), P_last = (4,4,4,2,2)`, where the remaining pair sums to
    `(3,3,3,4,4)`; if all three complementary edges were nonzero, then `P_a * P_b = 2` on all
    three edges so `(P_a(c_+) P_b(c_+))(P_a(c_-) P_b(c_-)) = 2^3 = 3 (mod 5)`, contradicting
    `zmod5_quad_res_obstruction` (`x + y = 4 => x * y ∈ {3, 4} => prod ∈ {1, 2, 4} ≠ 3`).
    (B) The 3 permuted `(2,2,4,1,1) / (3,3,4,1,1)` survivors, where ONE edge is forced to
    `![0,0,0,0]` and BOTH remaining edges lie in `{![3,0,3,4], ![3,3,0,4]}` (for `![0,3,3,4]`).
    Hence BOTH `IsOrbit0244` and `IsOrbit0334` always force ≥ 1 zero complementary edge, and
    `IsOrbit0334` forbids 1 or 3 `IsOrbit0334` complementary edges as well as mixing
    `IsOrbit0334` with `IsOrbit0023`.
  - For `edgeV B i j = ![2, 2, 3, 3]`, `P_0 + P_1 = P_2 + P_3 = (3, 3, 3, 2, 2)` on
    `S_3({a, b, c})`. Every valid half-pair puts `(4, 4)` on ONE edge and the SAME pair from
    `{(1, 2), (2, 1)}` on the other TWO edges (`half_pair_2233_classify`). Superposing the two
    half-pairs gives the exact 2-law dichotomy:
    Law 1 (same `(4,4)` edge): one edge is `![0,0,0,0]` and the other two are EQUAL in
    `{![2,3,2,3], ![2,3,3,2], ![3,2,2,3], ![3,2,3,2]}`.
    Law 2 (distinct `(4,4)` edges): those two edges are disjoint-support `IsOrbit0023` vectors
    whose pointwise sum equals the third edge, which lies in that same 4-set of `IsOrbit2233`.
    In every branch, the complementary triangle contains at least one `IsOrbit2233` edge,
    giving global non-isolation of `IsOrbit2233` on `K_5`.
- **TICKS:** Purely algebraic ring/field derivations + small 4-variable `decide` kernels over
  `ZMod 5` (≤ 625 cases each) using Fermat inverse `x ^ 3`; zero `sorry`, no `native_decide`,
  standard axioms only.
- **BREAK:**
  1. `break_0244_two_nonzeros_realized`: `![0,0,0,0], ![0,0,2,3], ![0,0,2,3]` IS realized on
     `S_3` for `![0,2,4,4]`, proving the ≥ 1 zero-edge bound is sharp (2 nonzeros survive).
  2. `break_2233_law2_sum_realized`: `![0,0,2,3], ![2,3,0,0], ![2,3,2,3]` IS realized on
     `S_3` for `![2,2,3,3]`, proving Law 2 is sharp and realized.

Created with AI assistance (hunt/2026-12-27-1013).
-/

namespace KBL.PermDetZMod5TriangleLaws

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

open Equiv Finset

set_option synthInstance.maxSize 1024

/-- Eta expansion for `Fin 4 → ZMod 5`. -/
lemma fin4_eta (v : Fin 4 → ZMod 5) : v = ![v 0, v 1, v 2, v 3] := by
  funext k; fin_cases k <;> rfl

/-- Fermat inverse in `ZMod 5`: for `x ≠ 0`, `x * x ^ 3 = 1`. -/
private lemma zmod5_mul_cube (x : ZMod 5) (hx : x ≠ 0) : x * x ^ 3 = 1 := by
  revert x hx; decide

/-- Normalized 4-term full-support `Fin 5` family over `ZMod 5` with unit diagonal
    and negated sign sum `-sign(σ)`. -/
structure IsNormalizedZMod5 (B : Fin 4 → Fin 5 → Fin 5 → ZMod 5) : Prop where
  diag : ∀ k i, B k i i = 1
  nonzero : ∀ k i j, B k i j ≠ 0
  sum_eq : ∀ σ : Equiv.Perm (Fin 5),
    (∑ k : Fin 4, ∏ i : Fin 5, B k i (σ i)) = -(((Equiv.Perm.sign σ : ℤ)) : ZMod 5)

/-- Edge weight `w_k(i, j) = B k i j * B k j i`. -/
def edgeW (B : Fin 4 → Fin 5 → Fin 5 → ZMod 5) (i j : Fin 5) (k : Fin 4) : ZMod 5 :=
  B k i j * B k j i

/-- Shifted edge vector `v_k(i, j) = w_k(i, j) + 1`. -/
def edgeV (B : Fin 4 → Fin 5 → Fin 5 → ZMod 5) (i j : Fin 5) (k : Fin 4) : ZMod 5 :=
  edgeW B i j k + 1

/-- Permutation product `P_k(σ) = ∏ i, B k i (σ i)`. -/
def permProd (B : Fin 4 → Fin 5 → Fin 5 → ZMod 5) (k : Fin 4) (σ : Equiv.Perm (Fin 5)) : ZMod 5 :=
  ∏ i : Fin 5, B k i (σ i)

abbrev IsOrbit0023 (v : Fin 4 → ZMod 5) : Prop :=
  (Finset.univ.filter (fun k => v k = 0)).card = 2 ∧
  (Finset.univ.filter (fun k => v k = 2)).card = 1 ∧
  (Finset.univ.filter (fun k => v k = 3)).card = 1

abbrev IsOrbit0244 (v : Fin 4 → ZMod 5) : Prop :=
  (Finset.univ.filter (fun k => v k = 0)).card = 1 ∧
  (Finset.univ.filter (fun k => v k = 2)).card = 1 ∧
  (Finset.univ.filter (fun k => v k = 4)).card = 2

abbrev IsOrbit0334 (v : Fin 4 → ZMod 5) : Prop :=
  (Finset.univ.filter (fun k => v k = 0)).card = 1 ∧
  (Finset.univ.filter (fun k => v k = 3)).card = 2 ∧
  (Finset.univ.filter (fun k => v k = 4)).card = 1

/-- The remaining 43-vector subspace `V_rem ⊂ V ⊂ e^⊥` after brick `2nl`. -/
abbrev InVRem (v : Fin 4 → ZMod 5) : Prop :=
  (∑ k, v k) = 0 ∧ (∀ k, v k ≠ 1) ∧
  ¬ ((Finset.univ.filter (fun k => v k = 2)).card = 3 ∧
     (Finset.univ.filter (fun k => v k = 4)).card = 1) ∧
  ¬ ((Finset.univ.filter (fun k => v k = 3)).card = 1 ∧
     (Finset.univ.filter (fun k => v k = 4)).card = 3)

abbrev IsOrbit2233 (v : Fin 4 → ZMod 5) : Prop :=
  (Finset.univ.filter (fun k => v k = 2)).card = 2 ∧
  (Finset.univ.filter (fun k => v k = 3)).card = 2

/-- An `S_3` product 5-tuple `(t01, t02, t12, c1, c2)` over `(ZMod 5)^×`. -/
abbrev IsS3Tuple (t01 t02 t12 c1 c2 : ZMod 5) : Prop :=
  t01 ≠ 0 ∧ t02 ≠ 0 ∧ t12 ≠ 0 ∧ c1 ≠ 0 ∧ c2 ≠ 0 ∧ t01 * t02 * t12 = c1 * c2

/-- The 4 `IsOrbit2233` vectors orthogonal to `![2, 2, 3, 3]`. -/
abbrev IsMixed2233 (v : Fin 4 → ZMod 5) : Prop :=
  v = ![2, 3, 2, 3] ∨ v = ![2, 3, 3, 2] ∨ v = ![3, 2, 2, 3] ∨ v = ![3, 2, 3, 2]

/-! ## Section 0: Reindexing Invariance and `S_3` Bridge -/

lemma IsNormalizedZMod5.reindex {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5}
    (hB : IsNormalizedZMod5 B) (π : Equiv.Perm (Fin 4)) :
    IsNormalizedZMod5 (fun k => B (π k)) where
  diag k i := hB.diag (π k) i
  nonzero k i j := hB.nonzero (π k) i j
  sum_eq σ := by
    rw [Equiv.sum_comp π (fun k => ∏ i : Fin 5, B k i (σ i))]
    exact hB.sum_eq σ

lemma edgeV_reindex (B : Fin 4 → Fin 5 → Fin 5 → ZMod 5) (π : Equiv.Perm (Fin 4))
    (i j : Fin 5) (k : Fin 4) :
    edgeV (fun m => B (π m)) i j k = edgeV B i j (π k) := rfl

lemma card_filter_comp_perm (v : Fin 4 → ZMod 5) (π : Equiv.Perm (Fin 4)) (a : ZMod 5) :
    (Finset.univ.filter (fun k : Fin 4 => v (π k) = a)).card =
    (Finset.univ.filter (fun k : Fin 4 => v k = a)).card := by
  refine Finset.card_bij (fun k _ => π k) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk
  · intro k₁ _ k₂ _ h
    exact π.injective h
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨π.symm k, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
    exact hk

lemma IsOrbit0023.reindex_iff (v : Fin 4 → ZMod 5) (π : Equiv.Perm (Fin 4)) :
    IsOrbit0023 (fun k => v (π k)) ↔ IsOrbit0023 v := by
  simp [IsOrbit0023, card_filter_comp_perm]

lemma IsOrbit0244.reindex_iff (v : Fin 4 → ZMod 5) (π : Equiv.Perm (Fin 4)) :
    IsOrbit0244 (fun k => v (π k)) ↔ IsOrbit0244 v := by
  simp [IsOrbit0244, card_filter_comp_perm]

lemma IsOrbit0334.reindex_iff (v : Fin 4 → ZMod 5) (π : Equiv.Perm (Fin 4)) :
    IsOrbit0334 (fun k => v (π k)) ↔ IsOrbit0334 v := by
  simp [IsOrbit0334, card_filter_comp_perm]

lemma IsOrbit2233.reindex_iff (v : Fin 4 → ZMod 5) (π : Equiv.Perm (Fin 4)) :
    IsOrbit2233 (fun k => v (π k)) ↔ IsOrbit2233 v := by
  simp [IsOrbit2233, card_filter_comp_perm]

lemma InVRem.reindex_iff (v : Fin 4 → ZMod 5) (π : Equiv.Perm (Fin 4)) :
    InVRem (fun k => v (π k)) ↔ InVRem v := by
  unfold InVRem
  have hsum : (∑ k : Fin 4, v (π k)) = ∑ k : Fin 4, v k :=
    Equiv.sum_comp π v
  have hne : (∀ k : Fin 4, v (π k) ≠ 1) ↔ (∀ k : Fin 4, v k ≠ 1) :=
    ⟨fun h k => by simpa using h (π.symm k), fun h k => h (π k)⟩
  simp [hsum, hne, card_filter_comp_perm]

lemma isZero_reindex_iff (v : Fin 4 → ZMod 5) (π : Equiv.Perm (Fin 4)) :
    (fun k => v (π k)) = ![0, 0, 0, 0] ↔ v = ![0, 0, 0, 0] := by
  constructor
  · intro h
    funext k
    have hk := congrFun h (π.symm k)
    simp only [Equiv.apply_symm_apply] at hk
    have h0 : (![0, 0, 0, 0] : Fin 4 → ZMod 5) (π.symm k) = 0 := by
      generalize π.symm k = m; fin_cases m <;> rfl
    have h1 : (![0, 0, 0, 0] : Fin 4 → ZMod 5) k = 0 := by fin_cases k <;> rfl
    rw [hk, h0, h1]
  · intro h
    funext k
    have hk := congrFun h (π k)
    have h0 : (![0, 0, 0, 0] : Fin 4 → ZMod 5) (π k) = 0 := by
      generalize π k = m; fin_cases m <;> rfl
    have h1 : (![0, 0, 0, 0] : Fin 4 → ZMod 5) k = 0 := by fin_cases k <;> rfl
    rw [hk, h0, h1]

private lemma exists_perm_0244_kernel :
    ∀ v0 v1 v2 v3 : ZMod 5,
      IsOrbit0244 ![v0, v1, v2, v3] →
      ∃ π : Equiv.Perm (Fin 4), (fun k => (![v0, v1, v2, v3] : Fin 4 → ZMod 5) (π k)) = ![0, 2, 4, 4] := by
  decide

lemma exists_perm_of_isOrbit0244 {v : Fin 4 → ZMod 5} (hv : IsOrbit0244 v) :
    ∃ π : Equiv.Perm (Fin 4), (fun k => v (π k)) = ![0, 2, 4, 4] := by
  rw [fin4_eta v] at hv ⊢
  exact exists_perm_0244_kernel (v 0) (v 1) (v 2) (v 3) hv

private lemma exists_perm_0334_kernel :
    ∀ v0 v1 v2 v3 : ZMod 5,
      IsOrbit0334 ![v0, v1, v2, v3] →
      ∃ π : Equiv.Perm (Fin 4), (fun k => (![v0, v1, v2, v3] : Fin 4 → ZMod 5) (π k)) = ![0, 3, 3, 4] := by
  decide

lemma exists_perm_of_isOrbit0334 {v : Fin 4 → ZMod 5} (hv : IsOrbit0334 v) :
    ∃ π : Equiv.Perm (Fin 4), (fun k => v (π k)) = ![0, 3, 3, 4] := by
  rw [fin4_eta v] at hv ⊢
  exact exists_perm_0334_kernel (v 0) (v 1) (v 2) (v 3) hv

private lemma exists_perm_2233_kernel :
    ∀ v0 v1 v2 v3 : ZMod 5,
      IsOrbit2233 ![v0, v1, v2, v3] →
      ∃ π : Equiv.Perm (Fin 4), (fun k => (![v0, v1, v2, v3] : Fin 4 → ZMod 5) (π k)) = ![2, 2, 3, 3] := by
  decide

lemma exists_perm_of_isOrbit2233 {v : Fin 4 → ZMod 5} (hv : IsOrbit2233 v) :
    ∃ π : Equiv.Perm (Fin 4), (fun k => v (π k)) = ![2, 2, 3, 3] := by
  rw [fin4_eta v] at hv ⊢
  exact exists_perm_2233_kernel (v 0) (v 1) (v 2) (v 3) hv

lemma isS3Tuple_of_normalized
    {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    (k : Fin 4) (r s t : Fin 5) :
    IsS3Tuple
      (B k r s * B k s r)
      (B k r t * B k t r)
      (B k s t * B k t s)
      (B k r s * B k s t * B k t r)
      (B k r t * B k t s * B k s r) := by
  refine ⟨mul_ne_zero (hB.nonzero k r s) (hB.nonzero k s r),
          mul_ne_zero (hB.nonzero k r t) (hB.nonzero k t r),
          mul_ne_zero (hB.nonzero k s t) (hB.nonzero k t s),
          mul_ne_zero (mul_ne_zero (hB.nonzero k r s) (hB.nonzero k s t)) (hB.nonzero k t r),
          mul_ne_zero (mul_ne_zero (hB.nonzero k r t) (hB.nonzero k t s)) (hB.nonzero k s r),
          ?_⟩
  ring

lemma permProd_swap {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    (k : Fin 4) {r s : Fin 5} (hrs : r ≠ s) :
    permProd B k (Equiv.swap r s) = edgeW B r s k := by
  unfold permProd edgeW
  have h1 : ∀ x : Fin 5, x ∉ ({r, s} : Finset (Fin 5)) →
      B k x (Equiv.swap r s x) = 1 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rw [Equiv.swap_apply_of_ne_of_ne hx.1 hx.2, hB.diag]
  rw [← Finset.prod_subset (Finset.subset_univ ({r, s} : Finset (Fin 5)))
        (fun x _ hx => h1 x hx)]
  rw [Finset.prod_pair hrs, Equiv.swap_apply_left, Equiv.swap_apply_right]

lemma permProd_cycle3 {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    (k : Fin 4) {r s t : Fin 5} (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    permProd B k (Equiv.swap r s * Equiv.swap s t) = B k r s * B k s t * B k t r := by
  unfold permProd
  set σ : Equiv.Perm (Fin 5) := Equiv.swap r s * Equiv.swap s t
  have hσr : σ r = s := by
    simp [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hrs hrt, Equiv.swap_apply_left]
  have hσs : σ s = t := by
    simp [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hrt.symm hst.symm]
  have hσt : σ t = r := by
    simp [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  have h1 : ∀ x : Fin 5, x ∉ ({r, s, t} : Finset (Fin 5)) → B k x (σ x) = 1 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    have hfix : σ x = x := by
      simp [σ, Equiv.Perm.mul_apply,
            Equiv.swap_apply_of_ne_of_ne hx.2.1 hx.2.2,
            Equiv.swap_apply_of_ne_of_ne hx.1 hx.2.1]
    rw [hfix, hB.diag]
  rw [← Finset.prod_subset (Finset.subset_univ ({r, s, t} : Finset (Fin 5)))
        (fun x _ hx => h1 x hx)]
  have hr_not : r ∉ ({s, t} : Finset (Fin 5)) := by simp [hrs, hrt]
  rw [Finset.prod_insert hr_not, Finset.prod_pair hst, hσr, hσs, hσt]
  ring

lemma permProd_mul_disjoint_swap {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5}
    (hB : IsNormalizedZMod5 B) (k : Fin 4) {i j : Fin 5} (hij : i ≠ j)
    (τ : Equiv.Perm (Fin 5)) (hτi : τ i = i) (hτj : τ j = j) :
    permProd B k (Equiv.swap i j * τ) = edgeW B i j k * permProd B k τ := by
  unfold permProd edgeW
  have hsplit : ∀ x : Fin 5,
      B k x ((Equiv.swap i j * τ) x) =
      (if x = i then B k i j else if x = j then B k j i else 1) * B k x (τ x) := by
    intro x
    by_cases hxi : x = i
    · subst hxi
      simp [Equiv.Perm.mul_apply, hτi, hB.diag]
    · by_cases hxj : x = j
      · subst hxj
        simp [Equiv.Perm.mul_apply, hτj, hxi, hB.diag]
      · have hτx_ne_i : τ x ≠ i := fun h => hxi (τ.injective (h.trans hτi.symm))
        have hτx_ne_j : τ x ≠ j := fun h => hxj (τ.injective (h.trans hτj.symm))
        simp [Equiv.Perm.mul_apply, hxi, hxj, Equiv.swap_apply_of_ne_of_ne hτx_ne_i hτx_ne_j]
  simp_rw [hsplit]
  rw [Finset.prod_mul_distrib]
  congr 1
  have h1 : ∀ x : Fin 5, x ∉ ({i, j} : Finset (Fin 5)) →
      (if x = i then B k i j else if x = j then B k j i else 1) = 1 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp [hx.1, hx.2]
  rw [← Finset.prod_subset (Finset.subset_univ ({i, j} : Finset (Fin 5)))
        (fun x _ hx => h1 x hx)]
  rw [Finset.prod_pair hij]
  simp [hij, hij.symm]

lemma edgeV_dot_permProd_eq_zero {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5}
    (hB : IsNormalizedZMod5 B) {i j : Fin 5} (hij : i ≠ j)
    (τ : Equiv.Perm (Fin 5)) (hτi : τ i = i) (hτj : τ j = j) :
    ∑ k : Fin 4, edgeV B i j k * permProd B k τ = 0 := by
  have h1 : ∑ k : Fin 4, edgeV B i j k * permProd B k τ =
      (∑ k : Fin 4, edgeW B i j k * permProd B k τ) + ∑ k : Fin 4, permProd B k τ := by
    simp_rw [edgeV, add_mul, one_mul, Finset.sum_add_distrib]
  rw [h1]
  have h2 : ∑ k : Fin 4, edgeW B i j k * permProd B k τ =
      ∑ k : Fin 4, permProd B k (Equiv.swap i j * τ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    exact (permProd_mul_disjoint_swap hB k hij τ hτi hτj).symm
  rw [h2]
  change (∑ k : Fin 4, ∏ x : Fin 5, B k x ((Equiv.swap i j * τ) x)) +
      (∑ k : Fin 4, ∏ x : Fin 5, B k x (τ x)) = 0
  rw [hB.sum_eq (Equiv.swap i j * τ), hB.sum_eq τ]
  rw [map_mul, Equiv.Perm.sign_swap hij]
  push_cast
  ring

lemma sum_permProd_swap {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5}
    (hB : IsNormalizedZMod5 B) {r s : Fin 5} (hrs : r ≠ s) :
    ∑ k : Fin 4, edgeW B r s k = 1 := by
  have h := hB.sum_eq (Equiv.swap r s)
  rw [Equiv.Perm.sign_swap hrs] at h
  have hcongr : ∑ k : Fin 4, ∏ x : Fin 5, B k x (Equiv.swap r s x) =
      ∑ k : Fin 4, edgeW B r s k := by
    refine Finset.sum_congr rfl fun k _ => permProd_swap hB k hrs
  rw [hcongr] at h
  simpa using h

lemma sum_permProd_cycle3 {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5}
    (hB : IsNormalizedZMod5 B) {r s t : Fin 5} (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    ∑ k : Fin 4, B k r s * B k s t * B k t r = 4 := by
  have h := hB.sum_eq (Equiv.swap r s * Equiv.swap s t)
  rw [map_mul, Equiv.Perm.sign_swap hrs, Equiv.Perm.sign_swap hst] at h
  have hcongr : ∑ k : Fin 4, ∏ x : Fin 5, B k x ((Equiv.swap r s * Equiv.swap s t) x) =
      ∑ k : Fin 4, B k r s * B k s t * B k t r := by
    refine Finset.sum_congr rfl fun k _ => permProd_cycle3 hB k hrs hrt hst
  rw [hcongr] at h
  have h4 : (-1 : ZMod 5) = 4 := by decide
  simpa [h4] using h

private lemma swap_fixes {i j r s : Fin 5} (hir : i ≠ r) (his : i ≠ s) (hjr : j ≠ r) (hjs : j ≠ s) :
    Equiv.swap r s i = i ∧ Equiv.swap r s j = j :=
  ⟨Equiv.swap_apply_of_ne_of_ne hir his, Equiv.swap_apply_of_ne_of_ne hjr hjs⟩

private lemma cycle3_fixes {i j r s t : Fin 5}
    (hir : i ≠ r) (his : i ≠ s) (hit : i ≠ t)
    (hjr : j ≠ r) (hjs : j ≠ s) (hjt : j ≠ t) :
    (Equiv.swap r s * Equiv.swap s t) i = i ∧ (Equiv.swap r s * Equiv.swap s t) j = j := by
  constructor
  · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne his hit,
          Equiv.swap_apply_of_ne_of_ne hir his]
  · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hjs hjt,
          Equiv.swap_apply_of_ne_of_ne hjr hjs]

/-! ## Section 1: Quadratic-Residue Obstruction & `(0, 2, 4, 4)` Zero-Edge Forcing -/

/-- Pure quadratic-residue obstruction in `ZMod 5`: if `x1 + y1 = 4` and `x2 + y2 = 4`
    over `(ZMod 5)^×`, then `(x1 * y1) * (x2 * y2) ∈ {1, 2, 4}`, never `3`. -/
theorem zmod5_quad_res_obstruction (x1 y1 x2 y2 : ZMod 5)
    (hx1 : x1 ≠ 0) (hy1 : y1 ≠ 0) (hx2 : x2 ≠ 0) (hy2 : y2 ≠ 0)
    (h1 : x1 + y1 = 4) (h2 : x2 + y2 = 4) :
    (x1 * y1) * (x2 * y2) ≠ 3 := by
  revert x1 y1 x2 y2 hx1 hy1 hx2 hy2 h1 h2; decide

/-- Small 4-variable kernel: if `P_2, P_3` are `S_3` tuples with `P_2 + P_3 = (3, 3, 3, 4, 4)`,
    then at least one of the three edges has `P_2 = 4 ∧ P_3 = 4`, and every edge has
    `(P_2, P_3) ∈ {(4, 4), (1, 2), (2, 1)}`. -/
private lemma s3_sum_33344_kernel :
    ∀ a0 a1 a2 c0 : ZMod 5,
      a0 ≠ 0 → a1 ≠ 0 → a2 ≠ 0 → c0 ≠ 0 →
      let c1 := (a0 * a1 * a2) * c0 ^ 3
      let b0 := 3 - a0; let b1 := 3 - a1; let b2 := 3 - a2
      let d0 := 4 - c0; let d1 := 4 - c1
      IsS3Tuple b0 b1 b2 d0 d1 →
      ((a0 = 4 ∧ b0 = 4) ∨ (a1 = 4 ∧ b1 = 4) ∨ (a2 = 4 ∧ b2 = 4)) ∧
      ((a0 = 4 ∧ b0 = 4) ∨ (a0 = 1 ∧ b0 = 2) ∨ (a0 = 2 ∧ b0 = 1)) ∧
      ((a1 = 4 ∧ b1 = 4) ∨ (a1 = 1 ∧ b1 = 2) ∨ (a1 = 2 ∧ b1 = 1)) ∧
      ((a2 = 4 ∧ b2 = 4) ∨ (a2 = 1 ∧ b2 = 2) ∨ (a2 = 2 ∧ b2 = 1)) := by
  decide

lemma s3_sum_33344_has_four_four {a0 a1 a2 c0 c1 b0 b1 b2 d0 d1 : ZMod 5}
    (ha : IsS3Tuple a0 a1 a2 c0 c1) (hb : IsS3Tuple b0 b1 b2 d0 d1)
    (h0 : a0 + b0 = 3) (h1 : a1 + b1 = 3) (h2 : a2 + b2 = 3)
    (hc0 : c0 + d0 = 4) (hc1 : c1 + d1 = 4) :
    ((a0 = 4 ∧ b0 = 4) ∨ (a1 = 4 ∧ b1 = 4) ∨ (a2 = 4 ∧ b2 = 4)) ∧
    ((a0 = 4 ∧ b0 = 4) ∨ (a0 = 1 ∧ b0 = 2) ∨ (a0 = 2 ∧ b0 = 1)) ∧
    ((a1 = 4 ∧ b1 = 4) ∨ (a1 = 1 ∧ b1 = 2) ∨ (a1 = 2 ∧ b1 = 1)) ∧
    ((a2 = 4 ∧ b2 = 4) ∨ (a2 = 1 ∧ b2 = 2) ∨ (a2 = 2 ∧ b2 = 1)) := by
  have hc1_eq : c1 = (a0 * a1 * a2) * c0 ^ 3 := by
    have hmul := ha.2.2.2.2.2
    have hinv := zmod5_mul_cube c0 ha.2.2.2.1
    calc c1 = c1 * (c0 * c0 ^ 3) := by rw [hinv, mul_one]
      _ = (c0 * c1) * c0 ^ 3 := by ring
      _ = (a0 * a1 * a2) * c0 ^ 3 := by rw [← hmul]
  have hb0 : b0 = 3 - a0 := eq_sub_of_add_eq' h0
  have hb1 : b1 = 3 - a1 := eq_sub_of_add_eq' h1
  have hb2 : b2 = 3 - a2 := eq_sub_of_add_eq' h2
  have hd0 : d0 = 4 - c0 := eq_sub_of_add_eq' hc0
  have hd1 : d1 = 4 - c1 := eq_sub_of_add_eq' hc1
  subst hb0 hb1 hb2 hd0 hd1 hc1_eq
  exact s3_sum_33344_kernel a0 a1 a2 c0 ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 hb

/-- Small 4-variable kernel for the 3 permuted `(2, 2, 4, 1, 1)` branches:
    if `P_x + P_y = (1, 1, 3, 2, 2)` and edges 1, 2 lie in `{2, 4}` (forced by `InVRem`),
    then edge 3 is forced to `(4, 4)`! -/
private lemma s3_sum_11322_kernel :
    ∀ a0 a1 a2 c0 : ZMod 5,
      (a0 = 2 ∨ a0 = 4) → (a1 = 2 ∨ a1 = 4) → a2 ≠ 0 → c0 ≠ 0 →
      IsS3Tuple (1 - a0) (1 - a1) (3 - a2) (2 - c0) (2 - (a0 * a1 * a2) * c0 ^ 3) →
      (a2 = 4 ∧ (3 - a2 : ZMod 5) = 4) := by
  decide

lemma s3_sum_11322_rigidity {a0 a1 a2 c0 c1 b0 b1 b2 d0 d1 : ZMod 5}
    (ha : IsS3Tuple a0 a1 a2 c0 c1) (hb : IsS3Tuple b0 b1 b2 d0 d1)
    (h0 : a0 + b0 = 1) (h1 : a1 + b1 = 1) (h2 : a2 + b2 = 3)
    (hc0 : c0 + d0 = 2) (hc1 : c1 + d1 = 2)
    (ha0 : a0 = 2 ∨ a0 = 4) (ha1 : a1 = 2 ∨ a1 = 4) :
    a2 = 4 ∧ b2 = 4 := by
  have hc1_eq : c1 = (a0 * a1 * a2) * c0 ^ 3 := by
    have hmul := ha.2.2.2.2.2
    have hinv := zmod5_mul_cube c0 ha.2.2.2.1
    calc c1 = c1 * (c0 * c0 ^ 3) := by rw [hinv, mul_one]
      _ = (c0 * c1) * c0 ^ 3 := by ring
      _ = (a0 * a1 * a2) * c0 ^ 3 := by rw [← hmul]
  have hb0 : b0 = 1 - a0 := eq_sub_of_add_eq' h0
  have hb1 : b1 = 1 - a1 := eq_sub_of_add_eq' h1
  have hb2 : b2 = 3 - a2 := eq_sub_of_add_eq' h2
  have hd0 : d0 = 2 - c0 := eq_sub_of_add_eq' hc0
  have hd1 : d1 = 2 - c1 := eq_sub_of_add_eq' hc1
  subst hb0 hb1 hb2 hd0 hd1 hc1_eq
  exact s3_sum_11322_kernel a0 a1 a2 c0 ha0 ha1 ha.2.2.1 ha.2.2.2.1 hb

private lemma inVRem_w0_eq_2_forces :
    ∀ w2 w3 : ZMod 5, w2 ≠ 0 → w3 ≠ 0 → w2 + w3 = 1 →
      InVRem ![2 + 1, 3 + 1, w2 + 1, w3 + 1] →
      (w2 = 2 ∧ w3 = 4) ∨ (w2 = 4 ∧ w3 = 2) := by
  decide

private lemma inVRem_w0_eq_3_forces :
    ∀ w2 w3 : ZMod 5, w2 ≠ 0 → w3 ≠ 0 → w2 + w3 = 2 →
      InVRem ![3 + 1, 1 + 1, w2 + 1, w3 + 1] →
      (w2 = 3 ∧ w3 = 4) ∨ (w2 = 4 ∧ w3 = 3) := by
  decide

private lemma zmod5_prod_222_impossible :
    ∀ u0 v0 u1 v1 : ZMod 5,
      u0 ≠ 0 → v0 ≠ 0 → u1 ≠ 0 → v1 ≠ 0 →
      u0 + v0 = 2 → u1 + v1 = 4 →
      (u0 * v0) * (u1 * v1) ≠ 2 := by
  decide

private lemma zmod5_prod_223_impossible :
    ∀ u0 v0 u1 v1 : ZMod 5,
      u0 ≠ 0 → v0 ≠ 0 → u1 ≠ 0 → v1 ≠ 0 →
      u0 + v0 = 2 → u1 + v1 = 3 →
      (u0 * v0) * (u1 * v1) ≠ 3 := by
  decide

/-- Small 4-variable kernel classifying ALL 12 `(P_0, P_1)` solutions of `P_1 = 3 P_0 + 2` on swaps
    and `P_1 = 3 P_0 + 3` on 3-cycles (the `![0, 2, 4, 4]` linear constraint on `S_3`). -/
private lemma s3_0244_p0_classify_kernel :
    ∀ a0 a1 a2 c0 : ZMod 5,
      a0 ≠ 0 → a1 ≠ 0 → a2 ≠ 0 → c0 ≠ 0 →
      IsS3Tuple (3 * a0 + 2) (3 * a1 + 2) (3 * a2 + 2)
        (3 * c0 + 3) (3 * ((a0 * a1 * a2) * c0 ^ 3) + 3) →
      (a0 = 4 ∧ a1 = 4 ∧ a2 = 4 ∧ c0 = 3 ∧ (a0 * a1 * a2) * c0 ^ 3 = 3) ∨
      (a0 = 2 ∧ a1 = 2 ∧ a2 = 4 ∧ c0 = 1 ∧ (a0 * a1 * a2) * c0 ^ 3 = 1) ∨
      (a0 = 2 ∧ a1 = 4 ∧ a2 = 2 ∧ c0 = 1 ∧ (a0 * a1 * a2) * c0 ^ 3 = 1) ∨
      (a0 = 4 ∧ a1 = 2 ∧ a2 = 2 ∧ c0 = 1 ∧ (a0 * a1 * a2) * c0 ^ 3 = 1) ∨
      (a0 = 2 ∧ a1 = 2 ∧ a2 = 2 ∧
        ((c0 = 1 ∧ (a0 * a1 * a2) * c0 ^ 3 = 3) ∨ (c0 = 3 ∧ (a0 * a1 * a2) * c0 ^ 3 = 1))) ∨
      (((a0 = 2 ∧ a1 = 2 ∧ a2 = 3) ∨ (a0 = 2 ∧ a1 = 3 ∧ a2 = 2) ∨ (a0 = 3 ∧ a1 = 2 ∧ a2 = 2)) ∧
        ((c0 = 1 ∧ (a0 * a1 * a2) * c0 ^ 3 = 2) ∨ (c0 = 2 ∧ (a0 * a1 * a2) * c0 ^ 3 = 1))) := by
  decide

/-- Exact `(0, 2, 4, 4)` complementary-triangle dichotomy under `InVRem`: if
    `edgeV B i j = ![0, 2, 4, 4]` and the three complementary edges lie in `InVRem`, then
    - EITHER (Branch A) all three edges lie in `{![0,0,0,0], ![0,0,2,3], ![0,0,3,2]}` with at
      least one `![0,0,0,0]`,
    - OR (Branch B) exactly ONE edge is `![0,0,0,0]` and BOTH remaining edges lie in
      `{![3,4,3,0], ![3,4,0,3]}`. -/
theorem orbit_0244_complementary_dichotomy
    {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    {i j a b c : Fin 5}
    (hij : i ≠ j)
    (hia : i ≠ a) (hib : i ≠ b) (hic : i ≠ c)
    (hja : j ≠ a) (hjb : j ≠ b) (hjc : j ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hv : edgeV B i j = ![0, 2, 4, 4])
    (hVab : InVRem (edgeV B a b))
    (hVac : InVRem (edgeV B a c))
    (hVbc : InVRem (edgeV B b c)) :
    let e1 := edgeV B a b
    let e2 := edgeV B a c
    let e3 := edgeV B b c
    let inA (v : Fin 4 → ZMod 5) : Prop :=
      v = ![0, 0, 0, 0] ∨ v = ![0, 0, 2, 3] ∨ v = ![0, 0, 3, 2]
    let inB (v : Fin 4 → ZMod 5) : Prop :=
      v = ![3, 4, 3, 0] ∨ v = ![3, 4, 0, 3]
    ((e1 = ![0, 0, 0, 0] ∨ e2 = ![0, 0, 0, 0] ∨ e3 = ![0, 0, 0, 0]) ∧
      inA e1 ∧ inA e2 ∧ inA e3) ∨
    ((e1 = ![0, 0, 0, 0] ∧ inB e2 ∧ inB e3) ∨
     (e2 = ![0, 0, 0, 0] ∧ inB e1 ∧ inB e3) ∨
     (e3 = ![0, 0, 0, 0] ∧ inB e1 ∧ inB e2)) := by
  have hrel : ∀ (τ : Equiv.Perm (Fin 5)), τ i = i → τ j = j →
      2 * permProd B 1 τ + 4 * permProd B 2 τ + 4 * permProd B 3 τ = 0 := by
    intro τ hτi hτj
    have hdot := edgeV_dot_permProd_eq_zero hB hij τ hτi hτj
    rw [Fin.sum_univ_four] at hdot
    simp only [hv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_mul, zero_add] at hdot
    simpa [add_assoc] using hdot
  have hs_ab := swap_fixes hia hib hja hjb
  have hs_ac := swap_fixes hia hic hja hjc
  have hs_bc := swap_fixes hib hic hjb hjc
  have hc_pos := cycle3_fixes hia hib hic hja hjb hjc
  have hc_neg := cycle3_fixes hia hic hib hja hjc hjb
  have lin_swap : ∀ (r s : Fin 5) (hrs : r ≠ s) (hfix : Equiv.swap r s i = i ∧ Equiv.swap r s j = j),
      edgeW B r s 1 = 3 * edgeW B r s 0 + 2 ∧
      edgeW B r s 2 + edgeW B r s 3 = 1 - edgeW B r s 0 - edgeW B r s 1 := by
    intro r s hrs hfix
    have hsum := sum_permProd_swap hB hrs
    rw [Fin.sum_univ_four] at hsum
    have hr := hrel (Equiv.swap r s) hfix.1 hfix.2
    simp only [permProd_swap hB _ hrs] at hr
    constructor
    · have h2 : 2 * edgeW B r s 1 = 4 - 4 * edgeW B r s 0 := by
        linear_combination 4 * hsum - hr
      have h3 : (3 : ZMod 5) * 2 = 1 := by decide
      have hmod : ∀ x : ZMod 5, 3 * (4 - 4 * x) = 3 * x + 2 := by decide
      calc edgeW B r s 1 = 3 * (2 * edgeW B r s 1) := by rw [← mul_assoc, h3, one_mul]
        _ = 3 * (4 - 4 * edgeW B r s 0) := by rw [h2]
        _ = 3 * edgeW B r s 0 + 2 := hmod _
    · linear_combination hsum
  have lin_c3 : ∀ (r s t : Fin 5) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
      (hfix : (Equiv.swap r s * Equiv.swap s t) i = i ∧ (Equiv.swap r s * Equiv.swap s t) j = j),
      B 1 r s * B 1 s t * B 1 t r = 3 * (B 0 r s * B 0 s t * B 0 t r) + 3 ∧
      (B 2 r s * B 2 s t * B 2 t r) + (B 3 r s * B 3 s t * B 3 t r) =
        4 - (B 0 r s * B 0 s t * B 0 t r) - (B 1 r s * B 1 s t * B 1 t r) := by
    intro r s t hrs hrt hst hfix
    have hsum := sum_permProd_cycle3 hB hrs hrt hst
    rw [Fin.sum_univ_four] at hsum
    have hr := hrel (Equiv.swap r s * Equiv.swap s t) hfix.1 hfix.2
    simp only [permProd_cycle3 hB _ hrs hrt hst] at hr
    constructor
    · have h2 : 2 * (B 1 r s * B 1 s t * B 1 t r) = 16 - 4 * (B 0 r s * B 0 s t * B 0 t r) := by
        linear_combination 4 * hsum - hr
      have h3 : (3 : ZMod 5) * 2 = 1 := by decide
      have hmod : ∀ x : ZMod 5, 3 * (16 - 4 * x) = 3 * x + 3 := by decide
      calc B 1 r s * B 1 s t * B 1 t r
          = 3 * (2 * (B 1 r s * B 1 s t * B 1 t r)) := by rw [← mul_assoc, h3, one_mul]
        _ = 3 * (16 - 4 * (B 0 r s * B 0 s t * B 0 t r)) := by rw [h2]
        _ = 3 * (B 0 r s * B 0 s t * B 0 t r) + 3 := hmod _
    · linear_combination hsum
  have hlab := lin_swap a b hab hs_ab
  have hlac := lin_swap a c hac hs_ac
  have hlbc := lin_swap b c hbc hs_bc
  have hlc1 := lin_c3 a b c hab hac hbc hc_pos
  have hlc2 := lin_c3 a c b hac hab hbc.symm hc_neg
  have hT0 : IsS3Tuple (edgeW B a b 0) (edgeW B a c 0) (edgeW B b c 0)
      (B 0 a b * B 0 b c * B 0 c a) (B 0 a c * B 0 c b * B 0 b a) :=
    isS3Tuple_of_normalized hB 0 a b c
  have hT1 : IsS3Tuple (edgeW B a b 1) (edgeW B a c 1) (edgeW B b c 1)
      (B 1 a b * B 1 b c * B 1 c a) (B 1 a c * B 1 c b * B 1 b a) :=
    isS3Tuple_of_normalized hB 1 a b c
  have hT2 : IsS3Tuple (edgeW B a b 2) (edgeW B a c 2) (edgeW B b c 2)
      (B 2 a b * B 2 b c * B 2 c a) (B 2 a c * B 2 c b * B 2 b a) :=
    isS3Tuple_of_normalized hB 2 a b c
  have hT3 : IsS3Tuple (edgeW B a b 3) (edgeW B a c 3) (edgeW B b c 3)
      (B 3 a b * B 3 b c * B 3 c a) (B 3 a c * B 3 c b * B 3 b a) :=
    isS3Tuple_of_normalized hB 3 a b c
  have hc1_eq : B 0 a c * B 0 c b * B 0 b a =
      (edgeW B a b 0 * edgeW B a c 0 * edgeW B b c 0) * (B 0 a b * B 0 b c * B 0 c a) ^ 3 := by
    have hmul : edgeW B a b 0 * edgeW B a c 0 * edgeW B b c 0 =
        (B 0 a b * B 0 b c * B 0 c a) * (B 0 a c * B 0 c b * B 0 b a) := hT0.2.2.2.2.2
    have hinv := zmod5_mul_cube (B 0 a b * B 0 b c * B 0 c a) hT0.2.2.2.1
    calc B 0 a c * B 0 c b * B 0 b a
        = (B 0 a c * B 0 c b * B 0 b a) * ((B 0 a b * B 0 b c * B 0 c a) * (B 0 a b * B 0 b c * B 0 c a) ^ 3) := by
            rw [hinv, mul_one]
      _ = ((B 0 a b * B 0 b c * B 0 c a) * (B 0 a c * B 0 c b * B 0 b a)) * (B 0 a b * B 0 b c * B 0 c a) ^ 3 := by ring
      _ = (edgeW B a b 0 * edgeW B a c 0 * edgeW B b c 0) * (B 0 a b * B 0 b c * B 0 c a) ^ 3 := by rw [← hmul]
  have hT1' : IsS3Tuple
      (3 * edgeW B a b 0 + 2) (3 * edgeW B a c 0 + 2) (3 * edgeW B b c 0 + 2)
      (3 * (B 0 a b * B 0 b c * B 0 c a) + 3)
      (3 * ((edgeW B a b 0 * edgeW B a c 0 * edgeW B b c 0) * (B 0 a b * B 0 b c * B 0 c a) ^ 3) + 3) := by
    rw [← hc1_eq, ← hlab.1, ← hlac.1, ← hlbc.1, ← hlc1.1, ← hlc2.1]
    exact hT1
  have hcases := s3_0244_p0_classify_kernel
    (edgeW B a b 0) (edgeW B a c 0) (edgeW B b c 0) (B 0 a b * B 0 b c * B 0 c a)
    hT0.1 hT0.2.1 hT0.2.2.1 hT0.2.2.2.1 hT1'
  rw [← hc1_eq] at hcases
  have mk_vec : ∀ (r s : Fin 5) (w0 w1 w2 w3 v0 v1 v2 v3 : ZMod 5),
      edgeW B r s 0 = w0 → edgeW B r s 1 = w1 → edgeW B r s 2 = w2 → edgeW B r s 3 = w3 →
      w0 + 1 = v0 → w1 + 1 = v1 → w2 + 1 = v2 → w3 + 1 = v3 →
      edgeV B r s = ![v0, v1, v2, v3] := by
    intro r s w0 w1 w2 w3 v0 v1 v2 v3 h0 h1 h2 h3 hv0 hv1 hv2 hv3
    funext k; fin_cases k <;> simp [edgeV, h0, h1, h2, h3, hv0, hv1, hv2, hv3]
  have edge_w0_2 : ∀ (r s : Fin 5),
      InVRem (edgeV B r s) →
      edgeW B r s 0 = 2 →
      edgeW B r s 1 = 3 * edgeW B r s 0 + 2 →
      edgeW B r s 2 + edgeW B r s 3 = 1 - edgeW B r s 0 - edgeW B r s 1 →
      edgeW B r s 2 ≠ 0 → edgeW B r s 3 ≠ 0 →
      (edgeW B r s 2 = 2 ∧ edgeW B r s 3 = 4) ∨ (edgeW B r s 2 = 4 ∧ edgeW B r s 3 = 2) := by
    intro r s hV h0 h1 h23 hn2 hn3
    have h1' : edgeW B r s 1 = 3 := by rw [h1, h0]; decide
    have h23' : edgeW B r s 2 + edgeW B r s 3 = 1 := by rw [h23, h0, h1']; decide
    have hV' : InVRem ![2 + 1, 3 + 1, edgeW B r s 2 + 1, edgeW B r s 3 + 1] := by
      convert hV using 1
      funext k; fin_cases k <;> simp [edgeV, h0, h1']
    exact inVRem_w0_eq_2_forces _ _ hn2 hn3 h23' hV'
  have edge_w0_3 : ∀ (r s : Fin 5),
      InVRem (edgeV B r s) →
      edgeW B r s 0 = 3 →
      edgeW B r s 1 = 3 * edgeW B r s 0 + 2 →
      edgeW B r s 2 + edgeW B r s 3 = 1 - edgeW B r s 0 - edgeW B r s 1 →
      edgeW B r s 2 ≠ 0 → edgeW B r s 3 ≠ 0 →
      (edgeW B r s 2 = 3 ∧ edgeW B r s 3 = 4) ∨ (edgeW B r s 2 = 4 ∧ edgeW B r s 3 = 3) := by
    intro r s hV h0 h1 h23 hn2 hn3
    have h1' : edgeW B r s 1 = 1 := by rw [h1, h0]; decide
    have h23' : edgeW B r s 2 + edgeW B r s 3 = 2 := by rw [h23, h0, h1']; decide
    have hV' : InVRem ![3 + 1, 1 + 1, edgeW B r s 2 + 1, edgeW B r s 3 + 1] := by
      convert hV using 1
      funext k; fin_cases k <;> simp [edgeV, h0, h1']
    exact inVRem_w0_eq_3_forces _ _ hn2 hn3 h23' hV'
  have prod_eq :
      (edgeW B a b 2 * edgeW B a b 3) * (edgeW B a c 2 * edgeW B a c 3) *
        (edgeW B b c 2 * edgeW B b c 3) =
      ((B 2 a b * B 2 b c * B 2 c a) * (B 3 a b * B 3 b c * B 3 c a)) *
      ((B 2 a c * B 2 c b * B 2 b a) * (B 3 a c * B 3 c b * B 3 b a)) := by
    have h2 := hT2.2.2.2.2.2
    have h3 := hT3.2.2.2.2.2
    calc (edgeW B a b 2 * edgeW B a b 3) * (edgeW B a c 2 * edgeW B a c 3) *
            (edgeW B b c 2 * edgeW B b c 3)
        = (edgeW B a b 2 * edgeW B a c 2 * edgeW B b c 2) *
          (edgeW B a b 3 * edgeW B a c 3 * edgeW B b c 3) := by ring
      _ = ((B 2 a b * B 2 b c * B 2 c a) * (B 2 a c * B 2 c b * B 2 b a)) *
          ((B 3 a b * B 3 b c * B 3 c a) * (B 3 a c * B 3 c b * B 3 b a)) := by rw [h2, h3]
      _ = ((B 2 a b * B 2 b c * B 2 c a) * (B 3 a b * B 3 b c * B 3 c a)) *
          ((B 2 a c * B 2 c b * B 2 b a) * (B 3 a c * B 3 c b * B 3 b a)) := by ring
  rcases hcases with ⟨ha0, ha1, ha2, hc0, hc1⟩ | ⟨ha0, ha1, ha2, hc0, hc1⟩ |
                     ⟨ha0, ha1, ha2, hc0, hc1⟩ | ⟨ha0, ha1, ha2, hc0, hc1⟩ |
                     ⟨ha0, ha1, ha2, hc01⟩ | ⟨h223, hc01⟩
  · -- Branch A: (4,4,4,3,3) -> P_2 + P_3 = (3,3,3,4,4)
    have h23 := s3_sum_33344_has_four_four hT2 hT3
      (by rw [hlab.2, hlab.1, ha0]; decide)
      (by rw [hlac.2, hlac.1, ha1]; decide)
      (by rw [hlbc.2, hlbc.1, ha2]; decide)
      (by rw [hlc1.2, hlc1.1, hc0]; decide)
      (by rw [hlc2.2, hlc2.1, hc1]; decide)
    have h1ab : edgeW B a b 1 = 4 := by rw [hlab.1, ha0]; decide
    have h1ac : edgeW B a c 1 = 4 := by rw [hlac.1, ha1]; decide
    have h1bc : edgeW B b c 1 = 4 := by rw [hlbc.1, ha2]; decide
    have mkA : ∀ r s : Fin 5, edgeW B r s 0 = 4 → edgeW B r s 1 = 4 →
        ((edgeW B r s 2 = 4 ∧ edgeW B r s 3 = 4) ∨
         (edgeW B r s 2 = 1 ∧ edgeW B r s 3 = 2) ∨
         (edgeW B r s 2 = 2 ∧ edgeW B r s 3 = 1)) →
        (edgeV B r s = ![0, 0, 0, 0] ∨ edgeV B r s = ![0, 0, 2, 3] ∨ edgeV B r s = ![0, 0, 3, 2]) := by
      intro r s h0 h1 h
      rcases h with ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact Or.inl (mk_vec r s 4 4 4 4 0 0 0 0 h0 h1 h2 h3 (by decide) (by decide) (by decide) (by decide))
      · exact Or.inr (Or.inl (mk_vec r s 4 4 1 2 0 0 2 3 h0 h1 h2 h3 (by decide) (by decide) (by decide) (by decide)))
      · exact Or.inr (Or.inr (mk_vec r s 4 4 2 1 0 0 3 2 h0 h1 h2 h3 (by decide) (by decide) (by decide) (by decide)))
    left
    refine ⟨?_, mkA a b ha0 h1ab h23.2.1, mkA a c ha1 h1ac h23.2.2.1, mkA b c ha2 h1bc h23.2.2.2⟩
    rcases h23.1 with ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact Or.inl (mk_vec a b 4 4 4 4 0 0 0 0 ha0 h1ab h2 h3 (by decide) (by decide) (by decide) (by decide))
    · exact Or.inr (Or.inl (mk_vec a c 4 4 4 4 0 0 0 0 ha1 h1ac h2 h3 (by decide) (by decide) (by decide) (by decide)))
    · exact Or.inr (Or.inr (mk_vec b c 4 4 4 4 0 0 0 0 ha2 h1bc h2 h3 (by decide) (by decide) (by decide) (by decide)))
  · -- Branch B1: (2,2,4,1,1) -> edge (b, c) = ![0,0,0,0], edges (a,b),(a,c) in {3430, 3403}
    have hab2 := edge_w0_2 a b hVab ha0 hlab.1 hlab.2 hT2.1 hT3.1
    have hac2 := edge_w0_2 a c hVac ha1 hlac.1 hlac.2 hT2.2.1 hT3.2.1
    have h23 := s3_sum_11322_rigidity hT2 hT3
      (by rw [hlab.2, hlab.1, ha0]; decide)
      (by rw [hlac.2, hlac.1, ha1]; decide)
      (by rw [hlbc.2, hlbc.1, ha2]; decide)
      (by rw [hlc1.2, hlc1.1, hc0]; decide)
      (by rw [hlc2.2, hlc2.1, hc1]; decide)
      (hab2.imp And.left And.left) (hac2.imp And.left And.left)
    have h1ab : edgeW B a b 1 = 3 := by rw [hlab.1, ha0]; decide
    have h1ac : edgeW B a c 1 = 3 := by rw [hlac.1, ha1]; decide
    have h1bc : edgeW B b c 1 = 4 := by rw [hlbc.1, ha2]; decide
    right; right; right
    refine ⟨mk_vec b c 4 4 4 4 0 0 0 0 ha2 h1bc h23.1 h23.2 (by decide) (by decide) (by decide) (by decide), ?_, ?_⟩
    · rcases hab2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact Or.inl (mk_vec a b 2 3 2 4 3 4 3 0 ha0 h1ab h2 h3 (by decide) (by decide) (by decide) (by decide))
      · exact Or.inr (mk_vec a b 2 3 4 2 3 4 0 3 ha0 h1ab h2 h3 (by decide) (by decide) (by decide) (by decide))
    · rcases hac2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact Or.inl (mk_vec a c 2 3 2 4 3 4 3 0 ha1 h1ac h2 h3 (by decide) (by decide) (by decide) (by decide))
      · exact Or.inr (mk_vec a c 2 3 4 2 3 4 0 3 ha1 h1ac h2 h3 (by decide) (by decide) (by decide) (by decide))
  · -- Branch B2: (2,4,2,1,1) -> edge (a, c) = ![0,0,0,0]
    have hab2 := edge_w0_2 a b hVab ha0 hlab.1 hlab.2 hT2.1 hT3.1
    have hbc2 := edge_w0_2 b c hVbc ha2 hlbc.1 hlbc.2 hT2.2.2.1 hT3.2.2.1
    have hT2' : IsS3Tuple (edgeW B a b 2) (edgeW B b c 2) (edgeW B a c 2)
        (B 2 a b * B 2 b c * B 2 c a) (B 2 a c * B 2 c b * B 2 b a) :=
      ⟨hT2.1, hT2.2.2.1, hT2.2.1, hT2.2.2.2.1, hT2.2.2.2.2.1, by linear_combination hT2.2.2.2.2.2⟩
    have hT3' : IsS3Tuple (edgeW B a b 3) (edgeW B b c 3) (edgeW B a c 3)
        (B 3 a b * B 3 b c * B 3 c a) (B 3 a c * B 3 c b * B 3 b a) :=
      ⟨hT3.1, hT3.2.2.1, hT3.2.1, hT3.2.2.2.1, hT3.2.2.2.2.1, by linear_combination hT3.2.2.2.2.2⟩
    have h23 := s3_sum_11322_rigidity hT2' hT3'
      (by rw [hlab.2, hlab.1, ha0]; decide)
      (by rw [hlbc.2, hlbc.1, ha2]; decide)
      (by rw [hlac.2, hlac.1, ha1]; decide)
      (by rw [hlc1.2, hlc1.1, hc0]; decide)
      (by rw [hlc2.2, hlc2.1, hc1]; decide)
      (hab2.imp And.left And.left) (hbc2.imp And.left And.left)
    have h1ab : edgeW B a b 1 = 3 := by rw [hlab.1, ha0]; decide
    have h1ac : edgeW B a c 1 = 4 := by rw [hlac.1, ha1]; decide
    have h1bc : edgeW B b c 1 = 3 := by rw [hlbc.1, ha2]; decide
    right; right; left
    refine ⟨mk_vec a c 4 4 4 4 0 0 0 0 ha1 h1ac h23.1 h23.2 (by decide) (by decide) (by decide) (by decide), ?_, ?_⟩
    · rcases hab2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact Or.inl (mk_vec a b 2 3 2 4 3 4 3 0 ha0 h1ab h2 h3 (by decide) (by decide) (by decide) (by decide))
      · exact Or.inr (mk_vec a b 2 3 4 2 3 4 0 3 ha0 h1ab h2 h3 (by decide) (by decide) (by decide) (by decide))
    · rcases hbc2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact Or.inl (mk_vec b c 2 3 2 4 3 4 3 0 ha2 h1bc h2 h3 (by decide) (by decide) (by decide) (by decide))
      · exact Or.inr (mk_vec b c 2 3 4 2 3 4 0 3 ha2 h1bc h2 h3 (by decide) (by decide) (by decide) (by decide))
  · -- Branch B3: (4,2,2,1,1) -> edge (a, b) = ![0,0,0,0]
    have hac2 := edge_w0_2 a c hVac ha1 hlac.1 hlac.2 hT2.2.1 hT3.2.1
    have hbc2 := edge_w0_2 b c hVbc ha2 hlbc.1 hlbc.2 hT2.2.2.1 hT3.2.2.1
    have hT2' : IsS3Tuple (edgeW B a c 2) (edgeW B b c 2) (edgeW B a b 2)
        (B 2 a b * B 2 b c * B 2 c a) (B 2 a c * B 2 c b * B 2 b a) :=
      ⟨hT2.2.1, hT2.2.2.1, hT2.1, hT2.2.2.2.1, hT2.2.2.2.2.1, by linear_combination hT2.2.2.2.2.2⟩
    have hT3' : IsS3Tuple (edgeW B a c 3) (edgeW B b c 3) (edgeW B a b 3)
        (B 3 a b * B 3 b c * B 3 c a) (B 3 a c * B 3 c b * B 3 b a) :=
      ⟨hT3.2.1, hT3.2.2.1, hT3.1, hT3.2.2.2.1, hT3.2.2.2.2.1, by linear_combination hT3.2.2.2.2.2⟩
    have h23 := s3_sum_11322_rigidity hT2' hT3'
      (by rw [hlac.2, hlac.1, ha1]; decide)
      (by rw [hlbc.2, hlbc.1, ha2]; decide)
      (by rw [hlab.2, hlab.1, ha0]; decide)
      (by rw [hlc1.2, hlc1.1, hc0]; decide)
      (by rw [hlc2.2, hlc2.1, hc1]; decide)
      (hac2.imp And.left And.left) (hbc2.imp And.left And.left)
    have h1ab : edgeW B a b 1 = 4 := by rw [hlab.1, ha0]; decide
    have h1ac : edgeW B a c 1 = 3 := by rw [hlac.1, ha1]; decide
    have h1bc : edgeW B b c 1 = 3 := by rw [hlbc.1, ha2]; decide
    right; left
    refine ⟨mk_vec a b 4 4 4 4 0 0 0 0 ha0 h1ab h23.1 h23.2 (by decide) (by decide) (by decide) (by decide), ?_, ?_⟩
    · rcases hac2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact Or.inl (mk_vec a c 2 3 2 4 3 4 3 0 ha1 h1ac h2 h3 (by decide) (by decide) (by decide) (by decide))
      · exact Or.inr (mk_vec a c 2 3 4 2 3 4 0 3 ha1 h1ac h2 h3 (by decide) (by decide) (by decide) (by decide))
    · rcases hbc2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact Or.inl (mk_vec b c 2 3 2 4 3 4 3 0 ha2 h1bc h2 h3 (by decide) (by decide) (by decide) (by decide))
      · exact Or.inr (mk_vec b c 2 3 4 2 3 4 0 3 ha2 h1bc h2 h3 (by decide) (by decide) (by decide) (by decide))
  · -- Impossible under InVRem: (2, 2, 2) has LHS product 3*3*3 = 2, RHS ∈ {1,3,4}
    exfalso
    have hab2 := edge_w0_2 a b hVab ha0 hlab.1 hlab.2 hT2.1 hT3.1
    have hac2 := edge_w0_2 a c hVac ha1 hlac.1 hlac.2 hT2.2.1 hT3.2.1
    have hbc2 := edge_w0_2 b c hVbc ha2 hlbc.1 hlbc.2 hT2.2.2.1 hT3.2.2.1
    have hp1 : edgeW B a b 2 * edgeW B a b 3 = 3 := by rcases hab2 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h2, h3] <;> decide
    have hp2 : edgeW B a c 2 * edgeW B a c 3 = 3 := by rcases hac2 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h2, h3] <;> decide
    have hp3 : edgeW B b c 2 * edgeW B b c 3 = 3 := by rcases hbc2 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h2, h3] <;> decide
    have hlhs : (edgeW B a b 2 * edgeW B a b 3) * (edgeW B a c 2 * edgeW B a c 3) *
        (edgeW B b c 2 * edgeW B b c 3) = 2 := by rw [hp1, hp2, hp3]; decide
    rcases hc01 with ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩
    · exact zmod5_prod_222_impossible _ _ _ _ hT2.2.2.2.1 hT3.2.2.2.1 hT2.2.2.2.2.1 hT3.2.2.2.2.1
        (by rw [hlc1.2, hlc1.1, hc0]; decide) (by rw [hlc2.2, hlc2.1, hc1]; decide)
        (prod_eq.symm.trans hlhs)
    · exact zmod5_prod_222_impossible _ _ _ _ hT2.2.2.2.2.1 hT3.2.2.2.2.1 hT2.2.2.2.1 hT3.2.2.2.1
        (by rw [hlc2.2, hlc2.1, hc1]; decide) (by rw [hlc1.2, hlc1.1, hc0]; decide)
        (by rw [mul_comm]; exact prod_eq.symm.trans hlhs)
  · -- Impossible under InVRem: (2, 2, 3) & perms have LHS product 3*3*2 = 3, RHS ∈ {1,2,4}
    exfalso
    have hlhs : (edgeW B a b 2 * edgeW B a b 3) * (edgeW B a c 2 * edgeW B a c 3) *
        (edgeW B b c 2 * edgeW B b c 3) = 3 := by
      rcases h223 with ⟨ha0, ha1, ha2⟩ | ⟨ha0, ha1, ha2⟩ | ⟨ha0, ha1, ha2⟩
      · have p1 := edge_w0_2 a b hVab ha0 hlab.1 hlab.2 hT2.1 hT3.1
        have p2 := edge_w0_2 a c hVac ha1 hlac.1 hlac.2 hT2.2.1 hT3.2.1
        have p3 := edge_w0_3 b c hVbc ha2 hlbc.1 hlbc.2 hT2.2.2.1 hT3.2.2.1
        have hp1 : edgeW B a b 2 * edgeW B a b 3 = 3 := by rcases p1 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h2, h3] <;> decide
        have hp2 : edgeW B a c 2 * edgeW B a c 3 = 3 := by rcases p2 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h2, h3] <;> decide
        have hp3 : edgeW B b c 2 * edgeW B b c 3 = 2 := by rcases p3 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h2, h3] <;> decide
        rw [hp1, hp2, hp3]; decide
      · have p1 := edge_w0_2 a b hVab ha0 hlab.1 hlab.2 hT2.1 hT3.1
        have p2 := edge_w0_3 a c hVac ha1 hlac.1 hlac.2 hT2.2.1 hT3.2.1
        have p3 := edge_w0_2 b c hVbc ha2 hlbc.1 hlbc.2 hT2.2.2.1 hT3.2.2.1
        have hp1 : edgeW B a b 2 * edgeW B a b 3 = 3 := by rcases p1 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h2, h3] <;> decide
        have hp2 : edgeW B a c 2 * edgeW B a c 3 = 2 := by rcases p2 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h2, h3] <;> decide
        have hp3 : edgeW B b c 2 * edgeW B b c 3 = 3 := by rcases p3 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h2, h3] <;> decide
        rw [hp1, hp2, hp3]; decide
      · have p1 := edge_w0_3 a b hVab ha0 hlab.1 hlab.2 hT2.1 hT3.1
        have p2 := edge_w0_2 a c hVac ha1 hlac.1 hlac.2 hT2.2.1 hT3.2.1
        have p3 := edge_w0_2 b c hVbc ha2 hlbc.1 hlbc.2 hT2.2.2.1 hT3.2.2.1
        have hp1 : edgeW B a b 2 * edgeW B a b 3 = 2 := by rcases p1 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h2, h3] <;> decide
        have hp2 : edgeW B a c 2 * edgeW B a c 3 = 3 := by rcases p2 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h2, h3] <;> decide
        have hp3 : edgeW B b c 2 * edgeW B b c 3 = 3 := by rcases p3 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h2, h3] <;> decide
        rw [hp1, hp2, hp3]; decide
    rcases hc01 with ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩
    · exact zmod5_prod_223_impossible _ _ _ _ hT2.2.2.2.1 hT3.2.2.2.1 hT2.2.2.2.2.1 hT3.2.2.2.2.1
        (by rw [hlc1.2, hlc1.1, hc0]; decide) (by rw [hlc2.2, hlc2.1, hc1]; decide)
        (prod_eq.symm.trans hlhs)
    · exact zmod5_prod_223_impossible _ _ _ _ hT2.2.2.2.2.1 hT3.2.2.2.2.1 hT2.2.2.2.1 hT3.2.2.2.1
        (by rw [hlc2.2, hlc2.1, hc1]; decide) (by rw [hlc1.2, hlc1.1, hc0]; decide)
        (by rw [mul_comm]; exact prod_eq.symm.trans hlhs)

/-- Reindex-invariant version: ANY `IsOrbit0244` edge forces at least one `![0,0,0,0]` edge
    in its complementary triangle `{a, b, c}` (when the complementary edges lie in `InVRem`). -/
theorem orbit_0244_any_complementary_has_zero_edge
    {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    {i j a b c : Fin 5}
    (hij : i ≠ j)
    (hia : i ≠ a) (hib : i ≠ b) (hic : i ≠ c)
    (hja : j ≠ a) (hjb : j ≠ b) (hjc : j ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hv : IsOrbit0244 (edgeV B i j))
    (hVab : InVRem (edgeV B a b))
    (hVac : InVRem (edgeV B a c))
    (hVbc : InVRem (edgeV B b c)) :
    edgeV B a b = ![0, 0, 0, 0] ∨
    edgeV B a c = ![0, 0, 0, 0] ∨
    edgeV B b c = ![0, 0, 0, 0] := by
  obtain ⟨π, hπ⟩ := exists_perm_of_isOrbit0244 hv
  have h := orbit_0244_complementary_dichotomy (hB.reindex π)
    hij hia hib hic hja hjb hjc hab hac hbc hπ
    ((InVRem.reindex_iff (edgeV B a b) π).mpr hVab)
    ((InVRem.reindex_iff (edgeV B a c) π).mpr hVac)
    ((InVRem.reindex_iff (edgeV B b c) π).mpr hVbc)
  rcases h with ⟨hz, _⟩ | (⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩)
  · rcases hz with h1 | h2 | h3
    · exact Or.inl ((isZero_reindex_iff (edgeV B a b) π).mp h1)
    · exact Or.inr (Or.inl ((isZero_reindex_iff (edgeV B a c) π).mp h2))
    · exact Or.inr (Or.inr ((isZero_reindex_iff (edgeV B b c) π).mp h3))
  · exact Or.inl ((isZero_reindex_iff (edgeV B a b) π).mp h1)
  · exact Or.inr (Or.inl ((isZero_reindex_iff (edgeV B a c) π).mp h2))
  · exact Or.inr (Or.inr ((isZero_reindex_iff (edgeV B b c) π).mp h3))

/-- Global disjoint-edge exclusion for `IsOrbit0244`: no two disjoint edges of `K_5` can
    both lie in `IsOrbit0244` (when the complementary triangle lies in `InVRem`). -/
theorem orbit_0244_no_disjoint_pair
    {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    {i j a b c : Fin 5}
    (hij : i ≠ j)
    (hia : i ≠ a) (hib : i ≠ b) (hic : i ≠ c)
    (hja : j ≠ a) (hjb : j ≠ b) (hjc : j ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hv : IsOrbit0244 (edgeV B i j))
    (hVab : InVRem (edgeV B a b))
    (hVac : InVRem (edgeV B a c))
    (hVbc : InVRem (edgeV B b c)) :
    ¬ IsOrbit0244 (edgeV B a b) := by
  obtain ⟨π, hπ⟩ := exists_perm_of_isOrbit0244 hv
  have h := orbit_0244_complementary_dichotomy (hB.reindex π)
    hij hia hib hic hja hjb hjc hab hac hbc hπ
    ((InVRem.reindex_iff (edgeV B a b) π).mpr hVab)
    ((InVRem.reindex_iff (edgeV B a c) π).mpr hVac)
    ((InVRem.reindex_iff (edgeV B b c) π).mpr hVbc)
  intro hab244
  have hab244' : IsOrbit0244 (edgeV (fun k => B (π k)) a b) :=
    (IsOrbit0244.reindex_iff (edgeV B a b) π).mpr hab244
  have not244_0000 : ¬ IsOrbit0244 ![0, 0, 0, 0] := by decide
  have not244_0023 : ¬ IsOrbit0244 ![0, 0, 2, 3] := by decide
  have not244_0032 : ¬ IsOrbit0244 ![0, 0, 3, 2] := by decide
  have not244_3430 : ¬ IsOrbit0244 ![3, 4, 3, 0] := by decide
  have not244_3403 : ¬ IsOrbit0244 ![3, 4, 0, 3] := by decide
  rcases h with ⟨_, hA1, _, _⟩ | (⟨h1, _, _⟩ | ⟨_, hB1, _⟩ | ⟨_, hB1, _⟩)
  · rcases hA1 with h1 | h1 | h1 <;> rw [h1] at hab244'
    · exact not244_0000 hab244'
    · exact not244_0023 hab244'
    · exact not244_0032 hab244'
  · rw [h1] at hab244'; exact not244_0000 hab244'
  · rcases hB1 with h1 | h1 <;> rw [h1] at hab244'
    · exact not244_3430 hab244'
    · exact not244_3403 hab244'
  · rcases hB1 with h1 | h1 <;> rw [h1] at hab244'
    · exact not244_3430 hab244'
    · exact not244_3403 hab244'

/-! ## Section 2: Exact `(0, 3, 3, 4)` Complementary-Triangle Zero-Edge Forcing & `O334`-Pairing Dichotomy -/

/-- Exact `(0, 3, 3, 4)` complementary-triangle dichotomy under `InVRem`: if
    `edgeV B i j = ![0, 3, 3, 4]` and the three complementary edges lie in `InVRem`, then
    - EITHER (Branch A) all three edges lie in `{![0,0,0,0], ![0,2,3,0], ![0,3,2,0]}` with at
      least one `![0,0,0,0]`,
    - OR (Branch B) exactly ONE edge is `![0,0,0,0]` and BOTH remaining edges lie in
      `{![3,0,3,4], ![3,3,0,4]}`. -/
theorem orbit_0334_complementary_dichotomy
    {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    {i j a b c : Fin 5}
    (hij : i ≠ j)
    (hia : i ≠ a) (hib : i ≠ b) (hic : i ≠ c)
    (hja : j ≠ a) (hjb : j ≠ b) (hjc : j ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hv : edgeV B i j = ![0, 3, 3, 4])
    (hVab : InVRem (edgeV B a b))
    (hVac : InVRem (edgeV B a c))
    (hVbc : InVRem (edgeV B b c)) :
    let e1 := edgeV B a b
    let e2 := edgeV B a c
    let e3 := edgeV B b c
    let inA (v : Fin 4 → ZMod 5) : Prop :=
      v = ![0, 0, 0, 0] ∨ v = ![0, 2, 3, 0] ∨ v = ![0, 3, 2, 0]
    let inB (v : Fin 4 → ZMod 5) : Prop :=
      v = ![3, 0, 3, 4] ∨ v = ![3, 3, 0, 4]
    ((e1 = ![0, 0, 0, 0] ∨ e2 = ![0, 0, 0, 0] ∨ e3 = ![0, 0, 0, 0]) ∧
      inA e1 ∧ inA e2 ∧ inA e3) ∨
    ((e1 = ![0, 0, 0, 0] ∧ inB e2 ∧ inB e3) ∨
     (e2 = ![0, 0, 0, 0] ∧ inB e1 ∧ inB e3) ∨
     (e3 = ![0, 0, 0, 0] ∧ inB e1 ∧ inB e2)) := by
  have hrel : ∀ (τ : Equiv.Perm (Fin 5)), τ i = i → τ j = j →
      3 * permProd B 1 τ + 3 * permProd B 2 τ + 4 * permProd B 3 τ = 0 := by
    intro τ hτi hτj
    have hdot := edgeV_dot_permProd_eq_zero hB hij τ hτi hτj
    rw [Fin.sum_univ_four] at hdot
    simp only [hv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_mul, zero_add] at hdot
    simpa [add_assoc] using hdot
  have hs_ab := swap_fixes hia hib hja hjb
  have hs_ac := swap_fixes hia hic hja hjc
  have hs_bc := swap_fixes hib hic hjb hjc
  have hc_pos := cycle3_fixes hia hib hic hja hjb hjc
  have hc_neg := cycle3_fixes hia hic hib hja hjc hjb
  have lin_swap : ∀ (r s : Fin 5) (hrs : r ≠ s) (hfix : Equiv.swap r s i = i ∧ Equiv.swap r s j = j),
      edgeW B r s 3 = 3 * edgeW B r s 0 + 2 ∧
      edgeW B r s 1 + edgeW B r s 2 = 1 - edgeW B r s 0 - edgeW B r s 3 := by
    intro r s hrs hfix
    have hsum := sum_permProd_swap hB hrs
    rw [Fin.sum_univ_four] at hsum
    have hr := hrel (Equiv.swap r s) hfix.1 hfix.2
    simp only [permProd_swap hB _ hrs] at hr
    constructor
    · have hsub : edgeW B r s 3 - 3 * edgeW B r s 0 = -3 := by
        linear_combination hr - 3 * hsum
      have hmod : ∀ x y : ZMod 5, y - 3 * x = -3 → y = 3 * x + 2 := by decide
      exact hmod _ _ hsub
    · linear_combination hsum
  have lin_c3 : ∀ (r s t : Fin 5) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
      (hfix : (Equiv.swap r s * Equiv.swap s t) i = i ∧ (Equiv.swap r s * Equiv.swap s t) j = j),
      B 3 r s * B 3 s t * B 3 t r = 3 * (B 0 r s * B 0 s t * B 0 t r) + 3 ∧
      (B 1 r s * B 1 s t * B 1 t r) + (B 2 r s * B 2 s t * B 2 t r) =
        4 - (B 0 r s * B 0 s t * B 0 t r) - (B 3 r s * B 3 s t * B 3 t r) := by
    intro r s t hrs hrt hst hfix
    have hsum := sum_permProd_cycle3 hB hrs hrt hst
    rw [Fin.sum_univ_four] at hsum
    have hr := hrel (Equiv.swap r s * Equiv.swap s t) hfix.1 hfix.2
    simp only [permProd_cycle3 hB _ hrs hrt hst] at hr
    constructor
    · have hsub : (B 3 r s * B 3 s t * B 3 t r) - 3 * (B 0 r s * B 0 s t * B 0 t r) = -12 := by
        linear_combination hr - 3 * hsum
      have hmod : ∀ x y : ZMod 5, y - 3 * x = -12 → y = 3 * x + 3 := by decide
      exact hmod _ _ hsub
    · linear_combination hsum
  have hlab := lin_swap a b hab hs_ab
  have hlac := lin_swap a c hac hs_ac
  have hlbc := lin_swap b c hbc hs_bc
  have hlc1 := lin_c3 a b c hab hac hbc hc_pos
  have hlc2 := lin_c3 a c b hac hab hbc.symm hc_neg
  have hT0 : IsS3Tuple (edgeW B a b 0) (edgeW B a c 0) (edgeW B b c 0)
      (B 0 a b * B 0 b c * B 0 c a) (B 0 a c * B 0 c b * B 0 b a) :=
    isS3Tuple_of_normalized hB 0 a b c
  have hT1 : IsS3Tuple (edgeW B a b 1) (edgeW B a c 1) (edgeW B b c 1)
      (B 1 a b * B 1 b c * B 1 c a) (B 1 a c * B 1 c b * B 1 b a) :=
    isS3Tuple_of_normalized hB 1 a b c
  have hT2 : IsS3Tuple (edgeW B a b 2) (edgeW B a c 2) (edgeW B b c 2)
      (B 2 a b * B 2 b c * B 2 c a) (B 2 a c * B 2 c b * B 2 b a) :=
    isS3Tuple_of_normalized hB 2 a b c
  have hT3 : IsS3Tuple (edgeW B a b 3) (edgeW B a c 3) (edgeW B b c 3)
      (B 3 a b * B 3 b c * B 3 c a) (B 3 a c * B 3 c b * B 3 b a) :=
    isS3Tuple_of_normalized hB 3 a b c
  have hc1_eq : B 0 a c * B 0 c b * B 0 b a =
      (edgeW B a b 0 * edgeW B a c 0 * edgeW B b c 0) * (B 0 a b * B 0 b c * B 0 c a) ^ 3 := by
    have hmul := hT0.2.2.2.2.2
    have hinv := zmod5_mul_cube (B 0 a b * B 0 b c * B 0 c a) hT0.2.2.2.1
    calc B 0 a c * B 0 c b * B 0 b a
        = (B 0 a c * B 0 c b * B 0 b a) * ((B 0 a b * B 0 b c * B 0 c a) * (B 0 a b * B 0 b c * B 0 c a) ^ 3) := by
            rw [hinv, mul_one]
      _ = ((B 0 a b * B 0 b c * B 0 c a) * (B 0 a c * B 0 c b * B 0 b a)) * (B 0 a b * B 0 b c * B 0 c a) ^ 3 := by ring
      _ = (edgeW B a b 0 * edgeW B a c 0 * edgeW B b c 0) * (B 0 a b * B 0 b c * B 0 c a) ^ 3 := by rw [← hmul]
  have hT3' : IsS3Tuple
      (3 * edgeW B a b 0 + 2) (3 * edgeW B a c 0 + 2) (3 * edgeW B b c 0 + 2)
      (3 * (B 0 a b * B 0 b c * B 0 c a) + 3)
      (3 * ((edgeW B a b 0 * edgeW B a c 0 * edgeW B b c 0) * (B 0 a b * B 0 b c * B 0 c a) ^ 3) + 3) := by
    rw [← hc1_eq, ← hlab.1, ← hlac.1, ← hlbc.1, ← hlc1.1, ← hlc2.1]
    exact hT3
  have hcases := s3_0244_p0_classify_kernel
    (edgeW B a b 0) (edgeW B a c 0) (edgeW B b c 0) (B 0 a b * B 0 b c * B 0 c a)
    hT0.1 hT0.2.1 hT0.2.2.1 hT0.2.2.2.1 hT3'
  rw [← hc1_eq] at hcases
  have mk_vec : ∀ (r s : Fin 5) (w0 w1 w2 w3 v0 v1 v2 v3 : ZMod 5),
      edgeW B r s 0 = w0 → edgeW B r s 1 = w1 → edgeW B r s 2 = w2 → edgeW B r s 3 = w3 →
      w0 + 1 = v0 → w1 + 1 = v1 → w2 + 1 = v2 → w3 + 1 = v3 →
      edgeV B r s = ![v0, v1, v2, v3] := by
    intro r s w0 w1 w2 w3 v0 v1 v2 v3 h0 h1 h2 h3 hv0 hv1 hv2 hv3
    funext k; fin_cases k <;> simp [edgeV, h0, h1, h2, h3, hv0, hv1, hv2, hv3]
  have swap13_inVRem : ∀ (w0 w1 w2 w3 : ZMod 5),
      InVRem ![w0 + 1, w1 + 1, w2 + 1, w3 + 1] →
      InVRem ![w0 + 1, w3 + 1, w2 + 1, w1 + 1] := by
    intro w0 w1 w2 w3 hV
    have hπ := (InVRem.reindex_iff ![w0 + 1, w1 + 1, w2 + 1, w3 + 1] (Equiv.swap (1 : Fin 4) 3)).mpr hV
    convert hπ using 1
    funext k; fin_cases k <;> rfl
  have edge_w0_2 : ∀ (r s : Fin 5),
      InVRem (edgeV B r s) →
      edgeW B r s 0 = 2 →
      edgeW B r s 3 = 3 * edgeW B r s 0 + 2 →
      edgeW B r s 1 + edgeW B r s 2 = 1 - edgeW B r s 0 - edgeW B r s 3 →
      edgeW B r s 1 ≠ 0 → edgeW B r s 2 ≠ 0 →
      (edgeW B r s 1 = 2 ∧ edgeW B r s 2 = 4) ∨ (edgeW B r s 1 = 4 ∧ edgeW B r s 2 = 2) := by
    intro r s hV h0 h3 h12 hn1 hn2
    have h3' : edgeW B r s 3 = 3 := by rw [h3, h0]; decide
    have h12' : edgeW B r s 1 + edgeW B r s 2 = 1 := by rw [h12, h0, h3']; decide
    have hV1 : InVRem ![2 + 1, edgeW B r s 1 + 1, edgeW B r s 2 + 1, 3 + 1] := by
      convert hV using 1
      funext k; fin_cases k <;> simp [edgeV, h0, h3']
    have hV2 := swap13_inVRem 2 (edgeW B r s 1) (edgeW B r s 2) 3 hV1
    rcases inVRem_w0_eq_2_forces (edgeW B r s 2) (edgeW B r s 1) hn2 hn1 (by rw [add_comm]; exact h12') hV2 with
      ⟨h2, h1⟩ | ⟨h2, h1⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
  have edge_w0_3 : ∀ (r s : Fin 5),
      InVRem (edgeV B r s) →
      edgeW B r s 0 = 3 →
      edgeW B r s 3 = 3 * edgeW B r s 0 + 2 →
      edgeW B r s 1 + edgeW B r s 2 = 1 - edgeW B r s 0 - edgeW B r s 3 →
      edgeW B r s 1 ≠ 0 → edgeW B r s 2 ≠ 0 →
      (edgeW B r s 1 = 3 ∧ edgeW B r s 2 = 4) ∨ (edgeW B r s 1 = 4 ∧ edgeW B r s 2 = 3) := by
    intro r s hV h0 h3 h12 hn1 hn2
    have h3' : edgeW B r s 3 = 1 := by rw [h3, h0]; decide
    have h12' : edgeW B r s 1 + edgeW B r s 2 = 2 := by rw [h12, h0, h3']; decide
    have hV1 : InVRem ![3 + 1, edgeW B r s 1 + 1, edgeW B r s 2 + 1, 1 + 1] := by
      convert hV using 1
      funext k; fin_cases k <;> simp [edgeV, h0, h3']
    have hV2 := swap13_inVRem 3 (edgeW B r s 1) (edgeW B r s 2) 1 hV1
    rcases inVRem_w0_eq_3_forces (edgeW B r s 2) (edgeW B r s 1) hn2 hn1 (by rw [add_comm]; exact h12') hV2 with
      ⟨h2, h1⟩ | ⟨h2, h1⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
  have prod_eq :
      (edgeW B a b 1 * edgeW B a b 2) * (edgeW B a c 1 * edgeW B a c 2) *
        (edgeW B b c 1 * edgeW B b c 2) =
      ((B 1 a b * B 1 b c * B 1 c a) * (B 2 a b * B 2 b c * B 2 c a)) *
      ((B 1 a c * B 1 c b * B 1 b a) * (B 2 a c * B 2 c b * B 2 b a)) := by
    have h1 := hT1.2.2.2.2.2
    have h2 := hT2.2.2.2.2.2
    calc (edgeW B a b 1 * edgeW B a b 2) * (edgeW B a c 1 * edgeW B a c 2) *
            (edgeW B b c 1 * edgeW B b c 2)
        = (edgeW B a b 1 * edgeW B a c 1 * edgeW B b c 1) *
          (edgeW B a b 2 * edgeW B a c 2 * edgeW B b c 2) := by ring
      _ = ((B 1 a b * B 1 b c * B 1 c a) * (B 1 a c * B 1 c b * B 1 b a)) *
          ((B 2 a b * B 2 b c * B 2 c a) * (B 2 a c * B 2 c b * B 2 b a)) := by rw [h1, h2]
      _ = ((B 1 a b * B 1 b c * B 1 c a) * (B 2 a b * B 2 b c * B 2 c a)) *
          ((B 1 a c * B 1 c b * B 1 b a) * (B 2 a c * B 2 c b * B 2 b a)) := by ring
  have mkA : ∀ (r s : Fin 5), edgeW B r s 0 = 4 → edgeW B r s 3 = 4 →
      ((edgeW B r s 1 = 4 ∧ edgeW B r s 2 = 4) ∨
       (edgeW B r s 1 = 1 ∧ edgeW B r s 2 = 2) ∨
       (edgeW B r s 1 = 2 ∧ edgeW B r s 2 = 1)) →
      edgeV B r s = ![0, 0, 0, 0] ∨ edgeV B r s = ![0, 2, 3, 0] ∨ edgeV B r s = ![0, 3, 2, 0] := by
    intro r s h0 h3 h12
    rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (mk_vec r s 4 4 4 4 0 0 0 0 h0 h1 h2 h3 (by decide) (by decide) (by decide) (by decide))
    · exact Or.inr (Or.inl (mk_vec r s 4 1 2 4 0 2 3 0 h0 h1 h2 h3 (by decide) (by decide) (by decide) (by decide)))
    · exact Or.inr (Or.inr (mk_vec r s 4 2 1 4 0 3 2 0 h0 h1 h2 h3 (by decide) (by decide) (by decide) (by decide)))
  have mkB : ∀ (r s : Fin 5), edgeW B r s 0 = 2 → edgeW B r s 3 = 3 →
      ((edgeW B r s 1 = 2 ∧ edgeW B r s 2 = 4) ∨ (edgeW B r s 1 = 4 ∧ edgeW B r s 2 = 2)) →
      edgeV B r s = ![3, 0, 3, 4] ∨ edgeV B r s = ![3, 3, 0, 4] := by
    intro r s h0 h3 h12
    rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (mk_vec r s 2 2 4 3 3 3 0 4 h0 h1 h2 h3 (by decide) (by decide) (by decide) (by decide))
    · exact Or.inl (mk_vec r s 2 4 2 3 3 0 3 4 h0 h1 h2 h3 (by decide) (by decide) (by decide) (by decide))
  rcases hcases with ⟨ha0, ha1, ha2, hc0, hc1⟩ | ⟨ha0, ha1, ha2, hc0, hc1⟩ |
                     ⟨ha0, ha1, ha2, hc0, hc1⟩ | ⟨ha0, ha1, ha2, hc0, hc1⟩ |
                     ⟨ha0, ha1, ha2, hc01⟩ | ⟨h223, hc01⟩
  · -- Branch A: (4,4,4,3,3) -> P_1 + P_2 = (3,3,3,4,4)
    have hw3_0 : edgeW B a b 3 = 4 := by rw [hlab.1, ha0]; decide
    have hw3_1 : edgeW B a c 3 = 4 := by rw [hlac.1, ha1]; decide
    have hw3_2 : edgeW B b c 3 = 4 := by rw [hlbc.1, ha2]; decide
    have h12 := s3_sum_33344_has_four_four hT1 hT2
      (by rw [hlab.2, hw3_0, ha0]; decide)
      (by rw [hlac.2, hw3_1, ha1]; decide)
      (by rw [hlbc.2, hw3_2, ha2]; decide)
      (by rw [hlc1.2, hlc1.1, hc0]; decide)
      (by rw [hlc2.2, hlc2.1, hc1]; decide)
    left
    refine ⟨?_, mkA a b ha0 hw3_0 h12.2.1, mkA a c ha1 hw3_1 h12.2.2.1, mkA b c ha2 hw3_2 h12.2.2.2⟩
    rcases h12.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (mk_vec a b 4 4 4 4 0 0 0 0 ha0 h1 h2 hw3_0 (by decide) (by decide) (by decide) (by decide))
    · exact Or.inr (Or.inl (mk_vec a c 4 4 4 4 0 0 0 0 ha1 h1 h2 hw3_1 (by decide) (by decide) (by decide) (by decide)))
    · exact Or.inr (Or.inr (mk_vec b c 4 4 4 4 0 0 0 0 ha2 h1 h2 hw3_2 (by decide) (by decide) (by decide) (by decide)))
  · -- Branch B1: (2,2,4,1,1) -> e3 = 0, e1 & e2 in B
    have hab2 := edge_w0_2 a b hVab ha0 hlab.1 hlab.2 hT1.1 hT2.1
    have hac2 := edge_w0_2 a c hVac ha1 hlac.1 hlac.2 hT1.2.1 hT2.2.1
    have hw3_0 : edgeW B a b 3 = 3 := by rw [hlab.1, ha0]; decide
    have hw3_1 : edgeW B a c 3 = 3 := by rw [hlac.1, ha1]; decide
    have hw3_2 : edgeW B b c 3 = 4 := by rw [hlbc.1, ha2]; decide
    have h12 := s3_sum_11322_rigidity hT1 hT2
      (by rw [hlab.2, hw3_0, ha0]; decide)
      (by rw [hlac.2, hw3_1, ha1]; decide)
      (by rw [hlbc.2, hw3_2, ha2]; decide)
      (by rw [hlc1.2, hlc1.1, hc0]; decide)
      (by rw [hlc2.2, hlc2.1, hc1]; decide)
      (hab2.imp And.left And.left) (hac2.imp And.left And.left)
    right; right; right
    exact ⟨mk_vec b c 4 4 4 4 0 0 0 0 ha2 h12.1 h12.2 hw3_2 (by decide) (by decide) (by decide) (by decide),
      mkB a b ha0 hw3_0 hab2, mkB a c ha1 hw3_1 hac2⟩
  · -- Branch B2: (2,4,2,1,1) -> e2 = 0, e1 & e3 in B
    have hab2 := edge_w0_2 a b hVab ha0 hlab.1 hlab.2 hT1.1 hT2.1
    have hbc2 := edge_w0_2 b c hVbc ha2 hlbc.1 hlbc.2 hT1.2.2.1 hT2.2.2.1
    have hw3_0 : edgeW B a b 3 = 3 := by rw [hlab.1, ha0]; decide
    have hw3_1 : edgeW B a c 3 = 4 := by rw [hlac.1, ha1]; decide
    have hw3_2 : edgeW B b c 3 = 3 := by rw [hlbc.1, ha2]; decide
    have hT1' : IsS3Tuple (edgeW B a b 1) (edgeW B b c 1) (edgeW B a c 1)
        (B 1 a b * B 1 b c * B 1 c a) (B 1 a c * B 1 c b * B 1 b a) :=
      ⟨hT1.1, hT1.2.2.1, hT1.2.1, hT1.2.2.2.1, hT1.2.2.2.2.1, by linear_combination hT1.2.2.2.2.2⟩
    have hT2' : IsS3Tuple (edgeW B a b 2) (edgeW B b c 2) (edgeW B a c 2)
        (B 2 a b * B 2 b c * B 2 c a) (B 2 a c * B 2 c b * B 2 b a) :=
      ⟨hT2.1, hT2.2.2.1, hT2.2.1, hT2.2.2.2.1, hT2.2.2.2.2.1, by linear_combination hT2.2.2.2.2.2⟩
    have h12 := s3_sum_11322_rigidity hT1' hT2'
      (by rw [hlab.2, hw3_0, ha0]; decide)
      (by rw [hlbc.2, hw3_2, ha2]; decide)
      (by rw [hlac.2, hw3_1, ha1]; decide)
      (by rw [hlc1.2, hlc1.1, hc0]; decide)
      (by rw [hlc2.2, hlc2.1, hc1]; decide)
      (hab2.imp And.left And.left) (hbc2.imp And.left And.left)
    right; right; left
    exact ⟨mk_vec a c 4 4 4 4 0 0 0 0 ha1 h12.1 h12.2 hw3_1 (by decide) (by decide) (by decide) (by decide),
      mkB a b ha0 hw3_0 hab2, mkB b c ha2 hw3_2 hbc2⟩
  · -- Branch B3: (4,2,2,1,1) -> e1 = 0, e2 & e3 in B
    have hac2 := edge_w0_2 a c hVac ha1 hlac.1 hlac.2 hT1.2.1 hT2.2.1
    have hbc2 := edge_w0_2 b c hVbc ha2 hlbc.1 hlbc.2 hT1.2.2.1 hT2.2.2.1
    have hw3_0 : edgeW B a b 3 = 4 := by rw [hlab.1, ha0]; decide
    have hw3_1 : edgeW B a c 3 = 3 := by rw [hlac.1, ha1]; decide
    have hw3_2 : edgeW B b c 3 = 3 := by rw [hlbc.1, ha2]; decide
    have hT1' : IsS3Tuple (edgeW B a c 1) (edgeW B b c 1) (edgeW B a b 1)
        (B 1 a b * B 1 b c * B 1 c a) (B 1 a c * B 1 c b * B 1 b a) :=
      ⟨hT1.2.1, hT1.2.2.1, hT1.1, hT1.2.2.2.1, hT1.2.2.2.2.1, by linear_combination hT1.2.2.2.2.2⟩
    have hT2' : IsS3Tuple (edgeW B a c 2) (edgeW B b c 2) (edgeW B a b 2)
        (B 2 a b * B 2 b c * B 2 c a) (B 2 a c * B 2 c b * B 2 b a) :=
      ⟨hT2.2.1, hT2.2.2.1, hT2.1, hT2.2.2.2.1, hT2.2.2.2.2.1, by linear_combination hT2.2.2.2.2.2⟩
    have h12 := s3_sum_11322_rigidity hT1' hT2'
      (by rw [hlac.2, hw3_1, ha1]; decide)
      (by rw [hlbc.2, hw3_2, ha2]; decide)
      (by rw [hlab.2, hw3_0, ha0]; decide)
      (by rw [hlc1.2, hlc1.1, hc0]; decide)
      (by rw [hlc2.2, hlc2.1, hc1]; decide)
      (hac2.imp And.left And.left) (hbc2.imp And.left And.left)
    right; left
    exact ⟨mk_vec a b 4 4 4 4 0 0 0 0 ha0 h12.1 h12.2 hw3_0 (by decide) (by decide) (by decide) (by decide),
      mkB a c ha1 hw3_1 hac2, mkB b c ha2 hw3_2 hbc2⟩
  · -- Impossible under InVRem: (2, 2, 2)
    exfalso
    have hab2 := edge_w0_2 a b hVab ha0 hlab.1 hlab.2 hT1.1 hT2.1
    have hac2 := edge_w0_2 a c hVac ha1 hlac.1 hlac.2 hT1.2.1 hT2.2.1
    have hbc2 := edge_w0_2 b c hVbc ha2 hlbc.1 hlbc.2 hT1.2.2.1 hT2.2.2.1
    have hp1 : edgeW B a b 1 * edgeW B a b 2 = 3 := by rcases hab2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> decide
    have hp2 : edgeW B a c 1 * edgeW B a c 2 = 3 := by rcases hac2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> decide
    have hp3 : edgeW B b c 1 * edgeW B b c 2 = 3 := by rcases hbc2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> decide
    have hlhs : (edgeW B a b 1 * edgeW B a b 2) * (edgeW B a c 1 * edgeW B a c 2) *
        (edgeW B b c 1 * edgeW B b c 2) = 2 := by rw [hp1, hp2, hp3]; decide
    rcases hc01 with ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩
    · exact zmod5_prod_222_impossible _ _ _ _ hT1.2.2.2.1 hT2.2.2.2.1 hT1.2.2.2.2.1 hT2.2.2.2.2.1
        (by rw [hlc1.2, hlc1.1, hc0]; decide) (by rw [hlc2.2, hlc2.1, hc1]; decide)
        (prod_eq.symm.trans hlhs)
    · exact zmod5_prod_222_impossible _ _ _ _ hT1.2.2.2.2.1 hT2.2.2.2.2.1 hT1.2.2.2.1 hT2.2.2.2.1
        (by rw [hlc2.2, hlc2.1, hc1]; decide) (by rw [hlc1.2, hlc1.1, hc0]; decide)
        (by rw [mul_comm]; exact prod_eq.symm.trans hlhs)
  · -- Impossible under InVRem: (2, 2, 3) & perms
    exfalso
    have hlhs : (edgeW B a b 1 * edgeW B a b 2) * (edgeW B a c 1 * edgeW B a c 2) *
        (edgeW B b c 1 * edgeW B b c 2) = 3 := by
      rcases h223 with ⟨ha0, ha1, ha2⟩ | ⟨ha0, ha1, ha2⟩ | ⟨ha0, ha1, ha2⟩
      · have p1 := edge_w0_2 a b hVab ha0 hlab.1 hlab.2 hT1.1 hT2.1
        have p2 := edge_w0_2 a c hVac ha1 hlac.1 hlac.2 hT1.2.1 hT2.2.1
        have p3 := edge_w0_3 b c hVbc ha2 hlbc.1 hlbc.2 hT1.2.2.1 hT2.2.2.1
        have hp1 : edgeW B a b 1 * edgeW B a b 2 = 3 := by rcases p1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> decide
        have hp2 : edgeW B a c 1 * edgeW B a c 2 = 3 := by rcases p2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> decide
        have hp3 : edgeW B b c 1 * edgeW B b c 2 = 2 := by rcases p3 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> decide
        rw [hp1, hp2, hp3]; decide
      · have p1 := edge_w0_2 a b hVab ha0 hlab.1 hlab.2 hT1.1 hT2.1
        have p2 := edge_w0_3 a c hVac ha1 hlac.1 hlac.2 hT1.2.1 hT2.2.1
        have p3 := edge_w0_2 b c hVbc ha2 hlbc.1 hlbc.2 hT1.2.2.1 hT2.2.2.1
        have hp1 : edgeW B a b 1 * edgeW B a b 2 = 3 := by rcases p1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> decide
        have hp2 : edgeW B a c 1 * edgeW B a c 2 = 2 := by rcases p2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> decide
        have hp3 : edgeW B b c 1 * edgeW B b c 2 = 3 := by rcases p3 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> decide
        rw [hp1, hp2, hp3]; decide
      · have p1 := edge_w0_3 a b hVab ha0 hlab.1 hlab.2 hT1.1 hT2.1
        have p2 := edge_w0_2 a c hVac ha1 hlac.1 hlac.2 hT1.2.1 hT2.2.1
        have p3 := edge_w0_2 b c hVbc ha2 hlbc.1 hlbc.2 hT1.2.2.1 hT2.2.2.1
        have hp1 : edgeW B a b 1 * edgeW B a b 2 = 2 := by rcases p1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> decide
        have hp2 : edgeW B a c 1 * edgeW B a c 2 = 3 := by rcases p2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> decide
        have hp3 : edgeW B b c 1 * edgeW B b c 2 = 3 := by rcases p3 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> decide
        rw [hp1, hp2, hp3]; decide
    rcases hc01 with ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩
    · exact zmod5_prod_223_impossible _ _ _ _ hT1.2.2.2.1 hT2.2.2.2.1 hT1.2.2.2.2.1 hT2.2.2.2.2.1
        (by rw [hlc1.2, hlc1.1, hc0]; decide) (by rw [hlc2.2, hlc2.1, hc1]; decide)
        (prod_eq.symm.trans hlhs)
    · exact zmod5_prod_223_impossible _ _ _ _ hT1.2.2.2.2.1 hT2.2.2.2.2.1 hT1.2.2.2.1 hT2.2.2.2.1
        (by rw [hlc2.2, hlc2.1, hc1]; decide) (by rw [hlc1.2, hlc1.1, hc0]; decide)
        (by rw [mul_comm]; exact prod_eq.symm.trans hlhs)

/-- Reindex-invariant corollary: ANY `IsOrbit0334` edge forces at least one `![0,0,0,0]` edge
    on its complementary triangle `{a, b, c}` (under `InVRem`). -/
theorem orbit_0334_any_complementary_has_zero_edge
    {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    {i j a b c : Fin 5}
    (hij : i ≠ j)
    (hia : i ≠ a) (hib : i ≠ b) (hic : i ≠ c)
    (hja : j ≠ a) (hjb : j ≠ b) (hjc : j ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hv : IsOrbit0334 (edgeV B i j))
    (hVab : InVRem (edgeV B a b))
    (hVac : InVRem (edgeV B a c))
    (hVbc : InVRem (edgeV B b c)) :
    edgeV B a b = ![0, 0, 0, 0] ∨
    edgeV B a c = ![0, 0, 0, 0] ∨
    edgeV B b c = ![0, 0, 0, 0] := by
  obtain ⟨π, hπ⟩ := exists_perm_of_isOrbit0334 hv
  have hd := orbit_0334_complementary_dichotomy (hB.reindex π)
    hij hia hib hic hja hjb hjc hab hac hbc hπ
    ((InVRem.reindex_iff (edgeV B a b) π).mpr hVab)
    ((InVRem.reindex_iff (edgeV B a c) π).mpr hVac)
    ((InVRem.reindex_iff (edgeV B b c) π).mpr hVbc)
  rcases hd with ⟨hz, _⟩ | (⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩)
  · rcases hz with h1 | h2 | h3
    · exact Or.inl ((isZero_reindex_iff (edgeV B a b) π).mp h1)
    · exact Or.inr (Or.inl ((isZero_reindex_iff (edgeV B a c) π).mp h2))
    · exact Or.inr (Or.inr ((isZero_reindex_iff (edgeV B b c) π).mp h3))
  · exact Or.inl ((isZero_reindex_iff (edgeV B a b) π).mp h1)
  · exact Or.inr (Or.inl ((isZero_reindex_iff (edgeV B a c) π).mp h2))
  · exact Or.inr (Or.inr ((isZero_reindex_iff (edgeV B b c) π).mp h3))

/-- Reindex-invariant corollary: for ANY `IsOrbit0334` edge, its complementary triangle can NEVER
    mix an `IsOrbit0334` edge with an `IsOrbit0023` edge (under `InVRem`). -/
theorem orbit_0334_any_complementary_no_mixed_0023_0334
    {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    {i j a b c : Fin 5}
    (hij : i ≠ j)
    (hia : i ≠ a) (hib : i ≠ b) (hic : i ≠ c)
    (hja : j ≠ a) (hjb : j ≠ b) (hjc : j ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hv : IsOrbit0334 (edgeV B i j))
    (hVab : InVRem (edgeV B a b))
    (hVac : InVRem (edgeV B a c))
    (hVbc : InVRem (edgeV B b c))
    (h1 : IsOrbit0334 (edgeV B a b)) (h2 : IsOrbit0023 (edgeV B a c)) :
    False := by
  obtain ⟨π, hπ⟩ := exists_perm_of_isOrbit0334 hv
  have hd := orbit_0334_complementary_dichotomy (hB.reindex π)
    hij hia hib hic hja hjb hjc hab hac hbc hπ
    ((InVRem.reindex_iff (edgeV B a b) π).mpr hVab)
    ((InVRem.reindex_iff (edgeV B a c) π).mpr hVac)
    ((InVRem.reindex_iff (edgeV B b c) π).mpr hVbc)
  have h1' : IsOrbit0334 (edgeV (fun m => B (π m)) a b) :=
    (IsOrbit0334.reindex_iff (edgeV B a b) π).mpr h1
  have h2' : IsOrbit0023 (edgeV (fun m => B (π m)) a c) :=
    (IsOrbit0023.reindex_iff (edgeV B a c) π).mpr h2
  have no334_0000 : ¬ IsOrbit0334 ![0, 0, 0, 0] := by decide
  have no334_0230 : ¬ IsOrbit0334 ![0, 2, 3, 0] := by decide
  have no334_0320 : ¬ IsOrbit0334 ![0, 3, 2, 0] := by decide
  have no0023_0000 : ¬ IsOrbit0023 ![0, 0, 0, 0] := by decide
  have no0023_3034 : ¬ IsOrbit0023 ![3, 0, 3, 4] := by decide
  have no0023_3304 : ¬ IsOrbit0023 ![3, 3, 0, 4] := by decide
  rcases hd with ⟨_, hA1, _, _⟩ | (⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨_, _, hB2⟩)
  · rcases hA1 with h | h | h <;> rw [h] at h1'
    · exact no334_0000 h1'
    · exact no334_0230 h1'
    · exact no334_0320 h1'
  · rw [h0] at h1'; exact no334_0000 h1'
  · rw [h0] at h2'; exact no0023_0000 h2'
  · rcases hB2 with h | h <;> rw [h] at h2'
    · exact no0023_3034 h2'
    · exact no0023_3304 h2'

/-! ## Section 3: Exact `(2, 2, 3, 3)` Complementary-Triangle Dichotomy & Global `K_5` Non-Isolation -/

/-- Exact classification of half-pairs `P_0 + P_1 = (3, 3, 3, 2, 2)` over `S_3`:
    one edge is `(4, 4)` and the other two edges share the SAME pair from `{(1, 2), (2, 1)}`. -/
private lemma half_pair_2233_kernel :
    ∀ a0 a1 a2 c0 : ZMod 5,
      a0 ≠ 0 → a1 ≠ 0 → a2 ≠ 0 → c0 ≠ 0 →
      IsS3Tuple (3 - a0) (3 - a1) (3 - a2) (2 - c0) (2 - (a0 * a1 * a2) * c0 ^ 3) →
      (a0 = 4 ∧ ((a1 = 1 ∧ a2 = 1) ∨ (a1 = 2 ∧ a2 = 2))) ∨
      (a1 = 4 ∧ ((a0 = 1 ∧ a2 = 1) ∨ (a0 = 2 ∧ a2 = 2))) ∨
      (a2 = 4 ∧ ((a0 = 1 ∧ a1 = 1) ∨ (a0 = 2 ∧ a1 = 2))) := by
  decide

theorem half_pair_2233_classify {a0 a1 a2 c0 c1 b0 b1 b2 d0 d1 : ZMod 5}
    (ha : IsS3Tuple a0 a1 a2 c0 c1) (hb : IsS3Tuple b0 b1 b2 d0 d1)
    (h0 : a0 + b0 = 3) (h1 : a1 + b1 = 3) (h2 : a2 + b2 = 3)
    (hc0 : c0 + d0 = 2) (hc1 : c1 + d1 = 2) :
    (a0 = 4 ∧ b0 = 4 ∧ ((a1 = 1 ∧ b1 = 2 ∧ a2 = 1 ∧ b2 = 2) ∨ (a1 = 2 ∧ b1 = 1 ∧ a2 = 2 ∧ b2 = 1))) ∨
    (a1 = 4 ∧ b1 = 4 ∧ ((a0 = 1 ∧ b0 = 2 ∧ a2 = 1 ∧ b2 = 2) ∨ (a0 = 2 ∧ b0 = 1 ∧ a2 = 2 ∧ b2 = 1))) ∨
    (a2 = 4 ∧ b2 = 4 ∧ ((a0 = 1 ∧ b0 = 2 ∧ a1 = 1 ∧ b1 = 2) ∨ (a0 = 2 ∧ b0 = 1 ∧ a1 = 2 ∧ b1 = 1))) := by
  have hc1_eq : c1 = (a0 * a1 * a2) * c0 ^ 3 := by
    have hmul := ha.2.2.2.2.2
    have hinv := zmod5_mul_cube c0 ha.2.2.2.1
    calc c1 = c1 * (c0 * c0 ^ 3) := by rw [hinv, mul_one]
      _ = (c0 * c1) * c0 ^ 3 := by ring
      _ = (a0 * a1 * a2) * c0 ^ 3 := by rw [← hmul]
  have hb0 : b0 = 3 - a0 := eq_sub_of_add_eq' h0
  have hb1 : b1 = 3 - a1 := eq_sub_of_add_eq' h1
  have hb2 : b2 = 3 - a2 := eq_sub_of_add_eq' h2
  have hd0 : d0 = 2 - c0 := eq_sub_of_add_eq' hc0
  have hd1 : d1 = 2 - c1 := eq_sub_of_add_eq' hc1
  subst hb0 hb1 hb2 hd0 hd1 hc1_eq
  rcases half_pair_2233_kernel a0 a1 a2 c0 ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 hb with
    ⟨h, h12⟩ | ⟨h, h12⟩ | ⟨h, h12⟩
  · left; refine ⟨h, by rw [h]; decide, ?_⟩
    rcases h12 with ⟨x, y⟩ | ⟨x, y⟩
    · left; exact ⟨x, by rw [x]; decide, y, by rw [y]; decide⟩
    · right; exact ⟨x, by rw [x]; decide, y, by rw [y]; decide⟩
  · right; left; refine ⟨h, by rw [h]; decide, ?_⟩
    rcases h12 with ⟨x, y⟩ | ⟨x, y⟩
    · left; exact ⟨x, by rw [x]; decide, y, by rw [y]; decide⟩
    · right; exact ⟨x, by rw [x]; decide, y, by rw [y]; decide⟩
  · right; right; refine ⟨h, by rw [h]; decide, ?_⟩
    rcases h12 with ⟨x, y⟩ | ⟨x, y⟩
    · left; exact ⟨x, by rw [x]; decide, y, by rw [y]; decide⟩
    · right; exact ⟨x, by rw [x]; decide, y, by rw [y]; decide⟩

theorem orbit_2233_complementary_dichotomy
    {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    {i j a b c : Fin 5}
    (hij : i ≠ j)
    (hia : i ≠ a) (hib : i ≠ b) (hic : i ≠ c)
    (hja : j ≠ a) (hjb : j ≠ b) (hjc : j ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hv : edgeV B i j = ![2, 2, 3, 3]) :
    let e1 := edgeV B a b
    let e2 := edgeV B a c
    let e3 := edgeV B b c
    let law1 (z x y : Fin 4 → ZMod 5) : Prop :=
      z = ![0, 0, 0, 0] ∧ x = y ∧ IsMixed2233 x
    let law2 (v x y : Fin 4 → ZMod 5) : Prop :=
      IsMixed2233 v ∧ IsOrbit0023 x ∧ IsOrbit0023 y ∧ (∀ k, x k + y k = v k)
    (law1 e1 e2 e3 ∨ law1 e2 e1 e3 ∨ law1 e3 e1 e2) ∨
    (law2 e1 e2 e3 ∨ law2 e2 e1 e3 ∨ law2 e3 e1 e2) := by
  have hrel : ∀ (τ : Equiv.Perm (Fin 5)), τ i = i → τ j = j →
      2 * (permProd B 0 τ + permProd B 1 τ) + 3 * (permProd B 2 τ + permProd B 3 τ) = 0 := by
    intro τ hτi hτj
    have hdot := edgeV_dot_permProd_eq_zero hB hij τ hτi hτj
    rw [Fin.sum_univ_four] at hdot
    simp only [hv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hdot
    linear_combination hdot
  have half_swap : ∀ (r s : Fin 5) (hrs : r ≠ s) (hfix : Equiv.swap r s i = i ∧ Equiv.swap r s j = j),
      edgeW B r s 0 + edgeW B r s 1 = 3 ∧ edgeW B r s 2 + edgeW B r s 3 = 3 := by
    intro r s hrs hfix
    have hsum := sum_permProd_swap hB hrs
    rw [Fin.sum_univ_four] at hsum
    have hr := hrel (Equiv.swap r s) hfix.1 hfix.2
    simp only [permProd_swap hB _ hrs] at hr
    constructor
    · linear_combination 3 * hsum - hr
    · have hsub : edgeW B r s 2 + edgeW B r s 3 = -2 := by linear_combination hr - 2 * hsum
      rw [hsub]; decide
  have half_c3 : ∀ (r s t : Fin 5) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
      (hfix : (Equiv.swap r s * Equiv.swap s t) i = i ∧ (Equiv.swap r s * Equiv.swap s t) j = j),
      (B 0 r s * B 0 s t * B 0 t r) + (B 1 r s * B 1 s t * B 1 t r) = 2 ∧
      (B 2 r s * B 2 s t * B 2 t r) + (B 3 r s * B 3 s t * B 3 t r) = 2 := by
    intro r s t hrs hrt hst hfix
    have hsum := sum_permProd_cycle3 hB hrs hrt hst
    rw [Fin.sum_univ_four] at hsum
    have hr := hrel (Equiv.swap r s * Equiv.swap s t) hfix.1 hfix.2
    simp only [permProd_cycle3 hB _ hrs hrt hst] at hr
    constructor
    · have hsub : (B 0 r s * B 0 s t * B 0 t r) + (B 1 r s * B 1 s t * B 1 t r) = 12 := by
        linear_combination 3 * hsum - hr
      rw [hsub]; decide
    · have hsub : (B 2 r s * B 2 s t * B 2 t r) + (B 3 r s * B 3 s t * B 3 t r) = -8 := by
        linear_combination hr - 2 * hsum
      rw [hsub]; decide
  have hab_s := half_swap a b hab (swap_fixes hia hib hja hjb)
  have hac_s := half_swap a c hac (swap_fixes hia hic hja hjc)
  have hbc_s := half_swap b c hbc (swap_fixes hib hic hjb hjc)
  have hc1_s := half_c3 a b c hab hac hbc (cycle3_fixes hia hib hic hja hjb hjc)
  have hc2_s := half_c3 a c b hac hab hbc.symm (cycle3_fixes hia hic hib hja hjc hjb)
  have h01 := half_pair_2233_classify
    (isS3Tuple_of_normalized hB 0 a b c) (isS3Tuple_of_normalized hB 1 a b c)
    hab_s.1 hac_s.1 hbc_s.1 hc1_s.1 hc2_s.1
  have h23 := half_pair_2233_classify
    (isS3Tuple_of_normalized hB 2 a b c) (isS3Tuple_of_normalized hB 3 a b c)
    hab_s.2 hac_s.2 hbc_s.2 hc1_s.2 hc2_s.2
  have mk_vec : ∀ (r s : Fin 5) (w0 w1 w2 w3 : ZMod 5),
      edgeW B r s 0 = w0 → edgeW B r s 1 = w1 → edgeW B r s 2 = w2 → edgeW B r s 3 = w3 →
      edgeV B r s = ![w0 + 1, w1 + 1, w2 + 1, w3 + 1] := by
    intro r s w0 w1 w2 w3 h0 h1 h2 h3
    funext k; fin_cases k <;> simp [edgeV, h0, h1, h2, h3]
  -- 3 x 3 case split on which edge gets (4,4) in h01 and h23
  rcases h01 with ⟨ha0, hb0, h01r⟩ | ⟨ha1, hb1, h01r⟩ | ⟨ha2, hb2, h01r⟩ <;>
  rcases h23 with ⟨hc0, hd0, h23r⟩ | ⟨hc1, hd1, h23r⟩ | ⟨hc2, hd2, h23r⟩
  · -- (e1, e1) -> Law 1 with z = e1
    left; left
    rcases h01r with ⟨p1,q1,p2,q2⟩ | ⟨p1,q1,p2,q2⟩ <;>
    rcases h23r with ⟨r1,s1,r2,s2⟩ | ⟨r1,s1,r2,s2⟩ <;>
    refine ⟨by rw [mk_vec a b 4 4 4 4 ha0 hb0 hc0 hd0]; decide,
            by rw [mk_vec a c _ _ _ _ p1 q1 r1 s1, mk_vec b c _ _ _ _ p2 q2 r2 s2],
            by rw [mk_vec a c _ _ _ _ p1 q1 r1 s1]; decide⟩
  · -- (e1, e2) -> Law 2 with v = e3, x = e1, y = e2
    right; right; right
    rcases h01r with ⟨p1,q1,p2,q2⟩ | ⟨p1,q1,p2,q2⟩ <;>
    rcases h23r with ⟨r0,s0,r2,s2⟩ | ⟨r0,s0,r2,s2⟩ <;>
    refine ⟨by rw [mk_vec b c _ _ _ _ p2 q2 r2 s2]; decide,
            by rw [mk_vec a b _ _ _ _ ha0 hb0 r0 s0]; decide,
            by rw [mk_vec a c _ _ _ _ p1 q1 hc1 hd1]; decide,
            by intro k; rw [mk_vec a b _ _ _ _ ha0 hb0 r0 s0, mk_vec a c _ _ _ _ p1 q1 hc1 hd1, mk_vec b c _ _ _ _ p2 q2 r2 s2]; fin_cases k <;> decide⟩
  · -- (e1, e3) -> Law 2 with v = e2, x = e1, y = e3
    right; right; left
    rcases h01r with ⟨p1,q1,p2,q2⟩ | ⟨p1,q1,p2,q2⟩ <;>
    rcases h23r with ⟨r0,s0,r1,s1⟩ | ⟨r0,s0,r1,s1⟩ <;>
    refine ⟨by rw [mk_vec a c _ _ _ _ p1 q1 r1 s1]; decide,
            by rw [mk_vec a b _ _ _ _ ha0 hb0 r0 s0]; decide,
            by rw [mk_vec b c _ _ _ _ p2 q2 hc2 hd2]; decide,
            by intro k; rw [mk_vec a b _ _ _ _ ha0 hb0 r0 s0, mk_vec b c _ _ _ _ p2 q2 hc2 hd2, mk_vec a c _ _ _ _ p1 q1 r1 s1]; fin_cases k <;> decide⟩
  · -- (e2, e1) -> Law 2 with v = e3, x = e1, y = e2
    right; right; right
    rcases h01r with ⟨p0,q0,p2,q2⟩ | ⟨p0,q0,p2,q2⟩ <;>
    rcases h23r with ⟨r1,s1,r2,s2⟩ | ⟨r1,s1,r2,s2⟩ <;>
    refine ⟨by rw [mk_vec b c _ _ _ _ p2 q2 r2 s2]; decide,
            by rw [mk_vec a b _ _ _ _ p0 q0 hc0 hd0]; decide,
            by rw [mk_vec a c _ _ _ _ ha1 hb1 r1 s1]; decide,
            by intro k; rw [mk_vec a b _ _ _ _ p0 q0 hc0 hd0, mk_vec a c _ _ _ _ ha1 hb1 r1 s1, mk_vec b c _ _ _ _ p2 q2 r2 s2]; fin_cases k <;> decide⟩
  · -- (e2, e2) -> Law 1 with z = e2
    left; right; left
    rcases h01r with ⟨p0,q0,p2,q2⟩ | ⟨p0,q0,p2,q2⟩ <;>
    rcases h23r with ⟨r0,s0,r2,s2⟩ | ⟨r0,s0,r2,s2⟩ <;>
    refine ⟨by rw [mk_vec a c 4 4 4 4 ha1 hb1 hc1 hd1]; decide,
            by rw [mk_vec a b _ _ _ _ p0 q0 r0 s0, mk_vec b c _ _ _ _ p2 q2 r2 s2],
            by rw [mk_vec a b _ _ _ _ p0 q0 r0 s0]; decide⟩
  · -- (e2, e3) -> Law 2 with v = e1, x = e2, y = e3
    right; left
    rcases h01r with ⟨p0,q0,p2,q2⟩ | ⟨p0,q0,p2,q2⟩ <;>
    rcases h23r with ⟨r0,s0,r1,s1⟩ | ⟨r0,s0,r1,s1⟩ <;>
    refine ⟨by rw [mk_vec a b _ _ _ _ p0 q0 r0 s0]; decide,
            by rw [mk_vec a c _ _ _ _ ha1 hb1 r1 s1]; decide,
            by rw [mk_vec b c _ _ _ _ p2 q2 hc2 hd2]; decide,
            by intro k; rw [mk_vec a c _ _ _ _ ha1 hb1 r1 s1, mk_vec b c _ _ _ _ p2 q2 hc2 hd2, mk_vec a b _ _ _ _ p0 q0 r0 s0]; fin_cases k <;> decide⟩
  · -- (e3, e1) -> Law 2 with v = e2, x = e1, y = e3
    right; right; left
    rcases h01r with ⟨p0,q0,p1,q1⟩ | ⟨p0,q0,p1,q1⟩ <;>
    rcases h23r with ⟨r1,s1,r2,s2⟩ | ⟨r1,s1,r2,s2⟩ <;>
    refine ⟨by rw [mk_vec a c _ _ _ _ p1 q1 r1 s1]; decide,
            by rw [mk_vec a b _ _ _ _ p0 q0 hc0 hd0]; decide,
            by rw [mk_vec b c _ _ _ _ ha2 hb2 r2 s2]; decide,
            by intro k; rw [mk_vec a b _ _ _ _ p0 q0 hc0 hd0, mk_vec b c _ _ _ _ ha2 hb2 r2 s2, mk_vec a c _ _ _ _ p1 q1 r1 s1]; fin_cases k <;> decide⟩
  · -- (e3, e2) -> Law 2 with v = e1, x = e2, y = e3
    right; left
    rcases h01r with ⟨p0,q0,p1,q1⟩ | ⟨p0,q0,p1,q1⟩ <;>
    rcases h23r with ⟨r0,s0,r2,s2⟩ | ⟨r0,s0,r2,s2⟩ <;>
    refine ⟨by rw [mk_vec a b _ _ _ _ p0 q0 r0 s0]; decide,
            by rw [mk_vec a c _ _ _ _ p1 q1 hc1 hd1]; decide,
            by rw [mk_vec b c _ _ _ _ ha2 hb2 r2 s2]; decide,
            by intro k; rw [mk_vec a c _ _ _ _ p1 q1 hc1 hd1, mk_vec b c _ _ _ _ ha2 hb2 r2 s2, mk_vec a b _ _ _ _ p0 q0 r0 s0]; fin_cases k <;> decide⟩
  · -- (e3, e3) -> Law 1 with z = e3
    left; right; right
    rcases h01r with ⟨p0,q0,p1,q1⟩ | ⟨p0,q0,p1,q1⟩ <;>
    rcases h23r with ⟨r0,s0,r1,s1⟩ | ⟨r0,s0,r1,s1⟩ <;>
    refine ⟨by rw [mk_vec b c 4 4 4 4 ha2 hb2 hc2 hd2]; decide,
            by rw [mk_vec a b _ _ _ _ p0 q0 r0 s0, mk_vec a c _ _ _ _ p1 q1 r1 s1],
            by rw [mk_vec a b _ _ _ _ p0 q0 r0 s0]; decide⟩

lemma IsMixed2233.toOrbit2233 {v : Fin 4 → ZMod 5} (hv : IsMixed2233 v) : IsOrbit2233 v := by
  rcases hv with h | h | h | h <;> rw [h] <;> decide

/-- Reindex-invariant corollary: for ANY `IsOrbit2233` edge, its complementary triangle `{a, b, c}`
    ALWAYS contains at least one `IsOrbit2233` edge. -/
theorem orbit_2233_any_complementary_has_2233
    {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    {i j a b c : Fin 5}
    (hij : i ≠ j)
    (hia : i ≠ a) (hib : i ≠ b) (hic : i ≠ c)
    (hja : j ≠ a) (hjb : j ≠ b) (hjc : j ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hv : IsOrbit2233 (edgeV B i j)) :
    IsOrbit2233 (edgeV B a b) ∨ IsOrbit2233 (edgeV B a c) ∨ IsOrbit2233 (edgeV B b c) := by
  obtain ⟨π, hπ⟩ := exists_perm_of_isOrbit2233 hv
  have hd := orbit_2233_complementary_dichotomy (hB.reindex π)
    hij hia hib hic hja hjb hjc hab hac hbc hπ
  have hre : IsOrbit2233 (edgeV (fun m => B (π m)) a b) ∨
             IsOrbit2233 (edgeV (fun m => B (π m)) a c) ∨
             IsOrbit2233 (edgeV (fun m => B (π m)) b c) := by
    rcases hd with (⟨_, _, hm⟩ | ⟨_, _, hm⟩ | ⟨_, _, hm⟩) |
                   (⟨hm, _, _, _⟩ | ⟨hm, _, _, _⟩ | ⟨hm, _, _, _⟩)
    · exact Or.inr (Or.inl hm.toOrbit2233)
    · exact Or.inl hm.toOrbit2233
    · exact Or.inl hm.toOrbit2233
    · exact Or.inl hm.toOrbit2233
    · exact Or.inr (Or.inl hm.toOrbit2233)
    · exact Or.inr (Or.inr hm.toOrbit2233)
  rcases hre with h1 | h2 | h3
  · exact Or.inl ((IsOrbit2233.reindex_iff (edgeV B a b) π).mp h1)
  · exact Or.inr (Or.inl ((IsOrbit2233.reindex_iff (edgeV B a c) π).mp h2))
  · exact Or.inr (Or.inr ((IsOrbit2233.reindex_iff (edgeV B b c) π).mp h3))

private lemma fin5_exists_complement (i j : Fin 5) (hij : i ≠ j) :
    ∃ a b c : Fin 5,
      i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ j ≠ a ∧ j ≠ b ∧ j ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  revert i j hij; decide

/-- Global `K_5` non-isolation theorem: if a normalized `ZMod 5` family has ANY `IsOrbit2233`
    edge `{i, j}`, then there exists a DISJOINT edge `{a, b}` in `IsOrbit2233`. -/
theorem orbit_2233_non_isolated_on_K5
    {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    {i j : Fin 5} (hij : i ≠ j) (hv : IsOrbit2233 (edgeV B i j)) :
    ∃ a b : Fin 5, a ≠ b ∧ i ≠ a ∧ i ≠ b ∧ j ≠ a ∧ j ≠ b ∧ IsOrbit2233 (edgeV B a b) := by
  obtain ⟨a, b, c, hia, hib, hic, hja, hjb, hjc, hab, hac, hbc⟩ := fin5_exists_complement i j hij
  have h := orbit_2233_any_complementary_has_2233 hB hij hia hib hic hja hjb hjc hab hac hbc hv
  rcases h with h1 | h2 | h3
  · exact ⟨a, b, hab, hia, hib, hja, hjb, h1⟩
  · exact ⟨a, c, hac, hia, hic, hja, hjc, h2⟩
  · exact ⟨b, c, hbc, hib, hic, hjb, hjc, h3⟩

/-! ## Section 4: Two Sharpness BREAK Witnesses -/

/-- BREAK 1: `![0,0,0,0], ![0,0,2,3], ![0,0,2,3]` IS realized by a valid `S_3` pair
    `P_2 + P_3 = (3,3,3,4,4)`, proving the ≥ 1 zero-edge bound for `IsOrbit0244` is sharp
    (2 nonzero complementary edges survive `S_3`). -/
theorem break_0244_two_nonzeros_realized :
    ∃ (a0 a1 a2 c0 c1 b0 b1 b2 d0 d1 : ZMod 5),
      IsS3Tuple a0 a1 a2 c0 c1 ∧ IsS3Tuple b0 b1 b2 d0 d1 ∧
      a0 + b0 = 3 ∧ a1 + b1 = 3 ∧ a2 + b2 = 3 ∧ c0 + d0 = 4 ∧ c1 + d1 = 4 ∧
      (![0, 0, a0 + 1, b0 + 1] : Fin 4 → ZMod 5) = ![0, 0, 0, 0] ∧
      (![0, 0, a1 + 1, b1 + 1] : Fin 4 → ZMod 5) = ![0, 0, 2, 3] ∧
      (![0, 0, a2 + 1, b2 + 1] : Fin 4 → ZMod 5) = ![0, 0, 3, 2] := by
  refine ⟨4, 1, 2, 1, 3, 4, 2, 1, 3, 1, ?_⟩
  decide

/-- BREAK 2: Law 2 of `IsOrbit2233` (`![0,0,2,3] + ![2,3,0,0] = ![2,3,2,3]`) IS realized by
    valid `S_3` half-pairs `P_0 + P_1 = P_2 + P_3 = (3,3,3,2,2)`. -/
theorem break_2233_law2_sum_realized :
    ∃ (a0 a1 a2 c0 c1 b0 b1 b2 d0 d1 p0 p1 p2 u0 u1 q0 q1 q2 v0 v1 : ZMod 5),
      IsS3Tuple a0 a1 a2 c0 c1 ∧ IsS3Tuple b0 b1 b2 d0 d1 ∧
      IsS3Tuple p0 p1 p2 u0 u1 ∧ IsS3Tuple q0 q1 q2 v0 v1 ∧
      a0 + b0 = 3 ∧ a1 + b1 = 3 ∧ a2 + b2 = 3 ∧ c0 + d0 = 2 ∧ c1 + d1 = 2 ∧
      p0 + q0 = 3 ∧ p1 + q1 = 3 ∧ p2 + q2 = 3 ∧ u0 + v0 = 2 ∧ u1 + v1 = 2 ∧
      (![a0 + 1, b0 + 1, p0 + 1, q0 + 1] : Fin 4 → ZMod 5) = ![0, 0, 2, 3] ∧
      (![a1 + 1, b1 + 1, p1 + 1, q1 + 1] : Fin 4 → ZMod 5) = ![2, 3, 0, 0] ∧
      (![a2 + 1, b2 + 1, p2 + 1, q2 + 1] : Fin 4 → ZMod 5) = ![2, 3, 2, 3] := by
  refine ⟨4, 1, 1, 3, 3, 4, 2, 2, 4, 4, 1, 4, 1, 3, 3, 2, 4, 2, 4, 4, ?_⟩
  decide

end KBL.PermDetZMod5TriangleLaws

#print axioms KBL.PermDetZMod5TriangleLaws.zmod5_quad_res_obstruction
#print axioms KBL.PermDetZMod5TriangleLaws.orbit_0244_any_complementary_has_zero_edge
#print axioms KBL.PermDetZMod5TriangleLaws.orbit_0334_complementary_dichotomy
#print axioms KBL.PermDetZMod5TriangleLaws.orbit_0334_any_complementary_has_zero_edge
#print axioms KBL.PermDetZMod5TriangleLaws.orbit_0334_any_complementary_no_mixed_0023_0334
#print axioms KBL.PermDetZMod5TriangleLaws.orbit_2233_complementary_dichotomy
#print axioms KBL.PermDetZMod5TriangleLaws.orbit_2233_non_isolated_on_K5
#print axioms KBL.PermDetZMod5TriangleLaws.break_0244_two_nonzeros_realized
#print axioms KBL.PermDetZMod5TriangleLaws.break_2233_law2_sum_realized
