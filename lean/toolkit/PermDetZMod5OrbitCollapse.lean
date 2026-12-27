import Mathlib

/-!
# PermDetZMod5OrbitCollapse — Exact `(0,3,3,4)` Rigidity, `(0,2,4,4)`–`(0,3,3,4)` Mutual Exclusion,
  Unique Complementary Collapse of `(0,2,4,4)`, `(0,0,2,3)` Equality Law, and `(2,2,3,3)`
  Double-Triangle 3-Cycle Pinning for `74a155dd9008`

## Verbose IM Frame (DMP / PDL)
- **COUNT:** 1 coordinate-permutation invariance theorem (`IsNormalizedZMod5.reindex`);
  1 exact `(0,3,3,4)` 4-survivor rigidity theorem (`orbit_0334_complementary_rigidity`) killing
  8 of 12 `(P_0, P_3)` solutions and forbidding both `IsOrbit0244` and `IsOrbit2233` on every
  complementary edge; 1 mutual-exclusion theorem (`no_disjoint_0334_0244`, `no_disjoint_0244_0334`)
  proving no two disjoint edges of `K_5` can lie in `IsOrbit0244` and `IsOrbit0334`; 1 total
  complementary collapse theorem for `IsOrbit0244` (`orbit_0244_complementary_collapse`),
  eliminating 3 of the 4 surviving cases from brick `2nm` and uniquely pinning
  `P_0 = (4,4,4,3,3)`, `P_1 = (4,4,4,2,2)`, and every complementary edge into
  `{![0,0,0,0], ![0,0,2,3], ![0,0,3,2]}`; 1 exact `(0,0,2,3)` complementary equality and
  disjoint-support law (`orbit_0023_complementary_eq`, `orbit_0023_complementary_edge_eq`,
  `orth_0023_in_0023_disjoint_support`); 1 unique complementary 3-cycle pinning theorem for
  `(2,2,3,3)` (`orbit_2233_complementary_pinning`); and 2 sharpness BREAK witnesses.
- **WHY-LINKS:**
  - Directly extends toolkit bricks `2nf` (`PermDetHadamardObs.lean`), `2nk`
    (`PermDetRankThreeObs.lean`), `2nl` (`PermDetZMod5DiagObs.lean`), and `2nm`
    (`PermDetZMod5OrbitStruct.lean`) for the live open 30p certified-cut piece `74a155dd9008`
    (piece 1 of 3 of `4b71a43678c7`, `R_{F_5}(perm_5) >= 5` full-support half, question
    `4fa5e4a46e08`).
  - For `edgeV B i j = ![0, 3, 3, 4]`: `3 (P_1 + P_2) + 4 P_3 = 0` gives `P_1 + P_2 = 2 P_3`
    and `P_0 + 3 P_3 = -sign`, the exact coordinate-permuted twin of `(0, 2, 4, 4)` from `2nm`.
    Hence `IsOrbit0334` forbids `IsOrbit0244` and `IsOrbit2233` on every complementary edge.
  - Because `IsOrbit0334` forbids `IsOrbit0244` on disjoint edges, `IsOrbit0244` cannot have
    any complementary edge in `IsOrbit0334` either. Every complementary edge of `![0, 2, 4, 4]`
    with `(v_0, v_1) = (3, 4)` lies in `IsOrbit0334`, killing 3 of the 4 `2nm` survivors and
    leaving ONE unique `(P_0, P_1)` solution: `(4,4,4,3,3)` and `(4,4,4,2,2)`, with all three
    complementary edges in `{![0,0,0,0], ![0,0,2,3], ![0,0,3,2]}`.
  - For `edgeV B i j = ![0, 0, 2, 3]`: `2 P_2 + 3 P_3 = 0` over `ZMod 5` forces `P_2 = P_3`
    on all of `S_3(Fin 5 \ {i, j})`, so any complementary `IsOrbit0023` edge has disjoint
    support `![2, 3, 0, 0]` or `![3, 2, 0, 0]`.
  - For `edgeV B i j = ![2, 2, 3, 3]` and complementary `edgeV B a b = ![2, 3, 2, 3]`:
    the 6-solution 2-term `S_3` rigidity uniquely pins both 3-cycles on `{a, b, c}` to
    `![3, 4, 3, 4]` with only 4 allowed edge pairs.
- **TICKS:** Purely algebraic ring/field derivations + small `decide` kernels over at most 4
  scalar `ZMod 5` variables (≤ 625 cases) using Fermat inverse `x ^ 3`; zero `sorry`, no
  `native_decide`, standard axioms only.
- **BREAK:**
  1. `break_0244_unique_P23_exists`: `(1,1,4,3,3) + (2,2,4,1,1) = (3,3,3,4,4)` is a valid `S_3`
     pair over `ZMod 5`, proving the unique collapsed `IsOrbit0244` case survives `S_3` alone
     and requires `S_4`/`S_5` to close.
  2. `break_0334_self_orth_exists`: `![0,3,3,4]` and `![3,0,3,4]` are both in `IsOrbit0334`
     and orthogonal over `ZMod 5`, proving `IsOrbit0334` is self-orthogonal on disjoint edges
     (unlike `IsOrbit0244`).

Created with AI assistance (pnp/2026-12-27-0943).
-/

namespace KBL.PermDetZMod5OrbitCollapse

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

open Equiv Finset

set_option synthInstance.maxSize 1024

/-- Eta expansion for `Fin 4 → ZMod 5`. -/
lemma fin4_eta (v : Fin 4 → ZMod 5) : v = ![v 0, v 1, v 2, v 3] := by
  funext k; fin_cases k <;> rfl

/-- Fermat's little theorem inverse over `ZMod 5`: `x ≠ 0 → x * x ^ 3 = 1`. -/
private lemma zmod5_mul_cube (x : ZMod 5) (hx : x ≠ 0) : x * x ^ 3 = 1 := by
  revert x hx; decide

/-- Normalized 4-term full-support `Fin 5` family over `ZMod 5` with unit diagonal
    and negated sign sum `-sign(σ)` (matching bricks `2nl` and `2nm`). -/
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

/-- The remaining 43-vector subspace `V_rem ⊂ V ⊂ e^⊥` after brick `2nl`. -/
abbrev InVRem (v : Fin 4 → ZMod 5) : Prop :=
  (∑ k, v k) = 0 ∧ (∀ k, v k ≠ 1) ∧
  ¬ ((Finset.univ.filter (fun k => v k = 2)).card = 3 ∧
     (Finset.univ.filter (fun k => v k = 4)).card = 1) ∧
  ¬ ((Finset.univ.filter (fun k => v k = 3)).card = 1 ∧
     (Finset.univ.filter (fun k => v k = 4)).card = 3)

/-- Predicate for the `(2, 2, 3, 3)` orbit in `(ZMod 5)^4`. -/
abbrev IsOrbit2233 (v : Fin 4 → ZMod 5) : Prop :=
  (Finset.univ.filter (fun k => v k = 2)).card = 2 ∧
  (Finset.univ.filter (fun k => v k = 3)).card = 2

/-- Predicate for the `(0, 0, 2, 3)` orbit in `(ZMod 5)^4`. -/
abbrev IsOrbit0023 (v : Fin 4 → ZMod 5) : Prop :=
  (Finset.univ.filter (fun k => v k = 0)).card = 2 ∧
  (Finset.univ.filter (fun k => v k = 2)).card = 1 ∧
  (Finset.univ.filter (fun k => v k = 3)).card = 1

/-- Predicate for the `(0, 2, 4, 4)` orbit in `(ZMod 5)^4`. -/
abbrev IsOrbit0244 (v : Fin 4 → ZMod 5) : Prop :=
  (Finset.univ.filter (fun k => v k = 0)).card = 1 ∧
  (Finset.univ.filter (fun k => v k = 2)).card = 1 ∧
  (Finset.univ.filter (fun k => v k = 4)).card = 2

/-- Predicate for the `(0, 3, 3, 4)` orbit in `(ZMod 5)^4`. -/
abbrev IsOrbit0334 (v : Fin 4 → ZMod 5) : Prop :=
  (Finset.univ.filter (fun k => v k = 0)).card = 1 ∧
  (Finset.univ.filter (fun k => v k = 3)).card = 2 ∧
  (Finset.univ.filter (fun k => v k = 4)).card = 1

/-- An `S_3` product 5-tuple `(t01, t02, t12, c1, c2)` over `(ZMod 5)^×`. -/
abbrev IsS3Tuple (t01 t02 t12 c1 c2 : ZMod 5) : Prop :=
  t01 ≠ 0 ∧ t02 ≠ 0 ∧ t12 ≠ 0 ∧ c1 ≠ 0 ∧ c2 ≠ 0 ∧ t01 * t02 * t12 = c1 * c2

/-- Two `S_3` product 5-tuples summing to `2 * sign` (`3` on swaps, `2` on 3-cycles). -/
abbrev IsTwoTermS3Pair (t01 t02 t12 c1 c2 u01 u02 u12 d1 d2 : ZMod 5) : Prop :=
  IsS3Tuple t01 t02 t12 c1 c2 ∧
  IsS3Tuple u01 u02 u12 d1 d2 ∧
  t01 + u01 = 3 ∧ t02 + u02 = 3 ∧ t12 + u12 = 3 ∧ c1 + d1 = 2 ∧ c2 + d2 = 2

/-! ## Section 0: Reindexing Invariance and `S_3` Bridge -/

/-- Reindexing the 4 terms of a normalized `ZMod 5` family by `π : Perm (Fin 4)` preserves
    `IsNormalizedZMod5`. -/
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

lemma InVRem.reindex {v : Fin 4 → ZMod 5} (hv : InVRem v) (π : Equiv.Perm (Fin 4)) :
    InVRem (fun k => v (π k)) := by
  rcases hv with ⟨hsum, hne1, h2224, h3444⟩
  refine ⟨?_, fun k => hne1 (π k), ?_, ?_⟩
  · rw [Equiv.sum_comp π v]; exact hsum
  · simpa [card_filter_comp_perm] using h2224
  · simpa [card_filter_comp_perm] using h3444

lemma IsOrbit0244.reindex_iff (v : Fin 4 → ZMod 5) (π : Equiv.Perm (Fin 4)) :
    IsOrbit0244 (fun k => v (π k)) ↔ IsOrbit0244 v := by
  simp [IsOrbit0244, card_filter_comp_perm]

lemma IsOrbit0334.reindex_iff (v : Fin 4 → ZMod 5) (π : Equiv.Perm (Fin 4)) :
    IsOrbit0334 (fun k => v (π k)) ↔ IsOrbit0334 v := by
  simp [IsOrbit0334, card_filter_comp_perm]

lemma IsOrbit2233.reindex_iff (v : Fin 4 → ZMod 5) (π : Equiv.Perm (Fin 4)) :
    IsOrbit2233 (fun k => v (π k)) ↔ IsOrbit2233 v := by
  simp [IsOrbit2233, card_filter_comp_perm]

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

lemma permProd_swap_mul_fixing {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    (k : Fin 4) {i j : Fin 5} (hij : i ≠ j) {τ : Equiv.Perm (Fin 5)}
    (hτi : τ i = i) (hτj : τ j = j) :
    permProd B k (Equiv.swap i j * τ) = edgeW B i j k * permProd B k τ := by
  unfold permProd edgeW
  have hpair : ∀ x : Fin 5, x ∉ ({i, j} : Finset (Fin 5)) →
      B k x ((Equiv.swap i j * τ) x) = B k x (τ x) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    have hτx_i : τ x ≠ i := fun h => hx.1 (τ.injective (h.trans hτi.symm))
    have hτx_j : τ x ≠ j := fun h => hx.2 (τ.injective (h.trans hτj.symm))
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hτx_i hτx_j]
  have hsplit : ∀ f : Fin 5 → ZMod 5,
      (∏ x : Fin 5, f x) = (∏ x ∈ ({i, j} : Finset (Fin 5)), f x) *
        (∏ x ∈ ({i, j} : Finset (Fin 5))ᶜ, f x) := fun f =>
    (Finset.prod_mul_prod_compl ({i, j} : Finset (Fin 5)) f).symm
  rw [hsplit (fun x => B k x ((Equiv.swap i j * τ) x)),
      hsplit (fun x => B k x (τ x))]
  have hcompl :
      (∏ x ∈ ({i, j} : Finset (Fin 5))ᶜ, B k x ((Equiv.swap i j * τ) x)) =
      (∏ x ∈ ({i, j} : Finset (Fin 5))ᶜ, B k x (τ x)) := by
    refine Finset.prod_congr rfl (fun x hx => ?_)
    exact hpair x (Finset.mem_compl.mp hx)
  rw [hcompl, Finset.prod_pair hij, Finset.prod_pair hij]
  simp only [Equiv.Perm.mul_apply, hτi, hτj, Equiv.swap_apply_left, Equiv.swap_apply_right,
             hB.diag, mul_one, one_mul]

/-- Orthogonality of `edgeV B i j` to `permProd B · τ` for any `τ` fixing `i` and `j`. -/
theorem edgeV_dot_perm_fixing {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    {i j : Fin 5} (hij : i ≠ j) {τ : Equiv.Perm (Fin 5)}
    (hτi : τ i = i) (hτj : τ j = j) :
    ∑ k : Fin 4, edgeV B i j k * permProd B k τ = 0 := by
  have h1 : ∑ k : Fin 4, edgeW B i j k * permProd B k τ =
      ∑ k : Fin 4, permProd B k (Equiv.swap i j * τ) := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    exact (permProd_swap_mul_fixing hB k hij hτi hτj).symm
  have h2 : ∑ k : Fin 4, permProd B k (Equiv.swap i j * τ) =
      (((Equiv.Perm.sign τ : ℤ)) : ZMod 5) := by
    change ∑ k : Fin 4, ∏ x : Fin 5, B k x ((Equiv.swap i j * τ) x) = _
    rw [hB.sum_eq, map_mul, Equiv.Perm.sign_swap hij]
    simp
  have h3 : ∑ k : Fin 4, permProd B k τ = -(((Equiv.Perm.sign τ : ℤ)) : ZMod 5) :=
    hB.sum_eq τ
  calc ∑ k : Fin 4, edgeV B i j k * permProd B k τ
      = ∑ k : Fin 4, (edgeW B i j k * permProd B k τ + permProd B k τ) := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          unfold edgeV; ring
    _ = (∑ k : Fin 4, edgeW B i j k * permProd B k τ) + (∑ k : Fin 4, permProd B k τ) :=
          Finset.sum_add_distrib
    _ = (((Equiv.Perm.sign τ : ℤ)) : ZMod 5) + -(((Equiv.Perm.sign τ : ℤ)) : ZMod 5) := by
          rw [h1, h2, h3]
    _ = 0 := add_neg_cancel _

/-- Helper: `edgeV B i j = ![0, 2, 4, 4]` linear equations on any `τ` fixing `i, j`. -/
lemma orbit_0244_linear_eqs {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    {i j : Fin 5} (hij : i ≠ j) (hv : edgeV B i j = ![0, 2, 4, 4])
    {τ : Equiv.Perm (Fin 5)} (hτi : τ i = i) (hτj : τ j = j) :
    permProd B 0 τ + 3 * permProd B 1 τ = -(((Equiv.Perm.sign τ : ℤ)) : ZMod 5) ∧
    permProd B 2 τ + permProd B 3 τ = 2 * permProd B 1 τ := by
  have hsum : permProd B 0 τ + permProd B 1 τ + permProd B 2 τ + permProd B 3 τ =
      -(((Equiv.Perm.sign τ : ℤ)) : ZMod 5) := by
    have h := hB.sum_eq τ
    simpa [permProd, Fin.sum_univ_four, add_assoc] using h
  have horth : 2 * permProd B 1 τ + 4 * permProd B 2 τ + 4 * permProd B 3 τ = 0 := by
    have h := edgeV_dot_perm_fixing hB hij hτi hτj
    rw [hv] at h
    simpa [Fin.sum_univ_four, add_assoc] using h
  have h5 : (5 : ZMod 5) = 0 := by decide
  have h23 : permProd B 2 τ + permProd B 3 τ = 2 * permProd B 1 τ := by
    linear_combination -horth + (permProd B 2 τ + permProd B 3 τ) * h5
  refine ⟨?_, h23⟩
  linear_combination hsum - h23

/-- Helper: `edgeV B i j = ![0, 3, 3, 4]` linear equations on any `τ` fixing `i, j`. -/
lemma orbit_0334_linear_eqs {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    {i j : Fin 5} (hij : i ≠ j) (hv : edgeV B i j = ![0, 3, 3, 4])
    {τ : Equiv.Perm (Fin 5)} (hτi : τ i = i) (hτj : τ j = j) :
    permProd B 0 τ + 3 * permProd B 3 τ = -(((Equiv.Perm.sign τ : ℤ)) : ZMod 5) ∧
    permProd B 1 τ + permProd B 2 τ = 2 * permProd B 3 τ := by
  have hsum : permProd B 0 τ + permProd B 1 τ + permProd B 2 τ + permProd B 3 τ =
      -(((Equiv.Perm.sign τ : ℤ)) : ZMod 5) := by
    have h := hB.sum_eq τ
    simpa [permProd, Fin.sum_univ_four, add_assoc] using h
  have horth : 3 * permProd B 1 τ + 3 * permProd B 2 τ + 4 * permProd B 3 τ = 0 := by
    have h := edgeV_dot_perm_fixing hB hij hτi hτj
    rw [hv] at h
    simpa [Fin.sum_univ_four, add_assoc] using h
  have h5 : (5 : ZMod 5) = 0 := by decide
  have h12 : permProd B 1 τ + permProd B 2 τ = 2 * permProd B 3 τ := by
    linear_combination 2 * horth - (permProd B 1 τ + permProd B 2 τ + 2 * permProd B 3 τ) * h5
  refine ⟨?_, h12⟩
  linear_combination hsum - h12

/-! ## Section 1: Shared 4-Survivor Kernel and Exact `(0, 3, 3, 4)` Rigidity -/

/-- Exact 12-solution classification of `P_a + 3 P_b = -sign` on `S_3` (4 scalar variables
    via Fermat inverse `c1 ^ 3`). -/
private lemma lin_13_twelve_cases_kernel :
    ∀ a01 a02 a12 c1 : ZMod 5,
      let c2 : ZMod 5 := a01 * a02 * a12 * c1 ^ 3
      IsS3Tuple a01 a02 a12 c1 c2 →
      IsS3Tuple (2 * (1 - a01)) (2 * (1 - a02)) (2 * (1 - a12)) (2 * (4 - c1)) (2 * (4 - c2)) →
      (a01 = 2 ∧ a02 = 2 ∧ a12 = 2 ∧ c1 = 1 ∧ c2 = 3) ∨
      (a01 = 2 ∧ a02 = 2 ∧ a12 = 2 ∧ c1 = 3 ∧ c2 = 1) ∨
      (a01 = 2 ∧ a02 = 2 ∧ a12 = 3 ∧ c1 = 1 ∧ c2 = 2) ∨
      (a01 = 2 ∧ a02 = 2 ∧ a12 = 3 ∧ c1 = 2 ∧ c2 = 1) ∨
      (a01 = 2 ∧ a02 = 3 ∧ a12 = 2 ∧ c1 = 1 ∧ c2 = 2) ∨
      (a01 = 2 ∧ a02 = 3 ∧ a12 = 2 ∧ c1 = 2 ∧ c2 = 1) ∨
      (a01 = 3 ∧ a02 = 2 ∧ a12 = 2 ∧ c1 = 1 ∧ c2 = 2) ∨
      (a01 = 3 ∧ a02 = 2 ∧ a12 = 2 ∧ c1 = 2 ∧ c2 = 1) ∨
      (a01 = 2 ∧ a02 = 2 ∧ a12 = 4 ∧ c1 = 1 ∧ c2 = 1) ∨
      (a01 = 2 ∧ a02 = 4 ∧ a12 = 2 ∧ c1 = 1 ∧ c2 = 1) ∨
      (a01 = 4 ∧ a02 = 2 ∧ a12 = 2 ∧ c1 = 1 ∧ c2 = 1) ∨
      (a01 = 4 ∧ a02 = 4 ∧ a12 = 4 ∧ c1 = 3 ∧ c2 = 3) := by
  decide

/-- Decidable predicate: `(a01,a02,a12,c1,c2)` extends to a complementary `S_3` pair
    `(P_c, P_d)` with `P_c + P_d = 2 P_b` and all 3 edges in `V_rem`. -/
private abbrev HasLin13Ext (a01 a02 a12 c1 c2 : ZMod 5) : Prop :=
  ∃ u01 u02 u12 d1 : ZMod 5,
    IsS3Tuple u01 u02 u12 d1 (u01 * u02 * u12 * d1 ^ 3) ∧
    IsS3Tuple (4 * (1 - a01) - u01) (4 * (1 - a02) - u02) (4 * (1 - a12) - u12)
      (4 * (4 - c1) - d1) (4 * (4 - c2) - u01 * u02 * u12 * d1 ^ 3) ∧
    InVRem ![a01 + 1, 2 * (1 - a01) + 1, u01 + 1, 4 * (1 - a01) - u01 + 1] ∧
    InVRem ![a02 + 1, 2 * (1 - a02) + 1, u02 + 1, 4 * (1 - a02) - u02 + 1] ∧
    InVRem ![a12 + 1, 2 * (1 - a12) + 1, u12 + 1, 4 * (1 - a12) - u12 + 1]

/-- The 8 cases with `c1 ≠ c2` admit NO complementary `S_3` extension in `V_rem`. -/
private lemma lin_13_no_ext_pointwise (a01 a02 a12 c1 c2 : ZMod 5)
    (h : ∀ u01 u02 u12 d1 : ZMod 5,
      ¬ (IsS3Tuple u01 u02 u12 d1 (u01 * u02 * u12 * d1 ^ 3) ∧
         IsS3Tuple (4 * (1 - a01) - u01) (4 * (1 - a02) - u02) (4 * (1 - a12) - u12)
           (4 * (4 - c1) - d1) (4 * (4 - c2) - u01 * u02 * u12 * d1 ^ 3) ∧
         InVRem ![a01 + 1, 2 * (1 - a01) + 1, u01 + 1, 4 * (1 - a01) - u01 + 1] ∧
         InVRem ![a02 + 1, 2 * (1 - a02) + 1, u02 + 1, 4 * (1 - a02) - u02 + 1] ∧
         InVRem ![a12 + 1, 2 * (1 - a12) + 1, u12 + 1, 4 * (1 - a12) - u12 + 1])) :
    ¬ HasLin13Ext a01 a02 a12 c1 c2 := by
  rintro ⟨u01, u02, u12, d1, hvalid⟩
  exact h u01 u02 u12 d1 hvalid

private lemma lin_13_kill_eight_kernel :
    ¬ HasLin13Ext 2 2 2 1 3 ∧ ¬ HasLin13Ext 2 2 2 3 1 ∧
    ¬ HasLin13Ext 2 2 3 1 2 ∧ ¬ HasLin13Ext 2 2 3 2 1 ∧
    ¬ HasLin13Ext 2 3 2 1 2 ∧ ¬ HasLin13Ext 2 3 2 2 1 ∧
    ¬ HasLin13Ext 3 2 2 1 2 ∧ ¬ HasLin13Ext 3 2 2 2 1 := by
  refine ⟨lin_13_no_ext_pointwise _ _ _ _ _ (by decide),
          lin_13_no_ext_pointwise _ _ _ _ _ (by decide),
          lin_13_no_ext_pointwise _ _ _ _ _ (by decide),
          lin_13_no_ext_pointwise _ _ _ _ _ (by decide),
          lin_13_no_ext_pointwise _ _ _ _ _ (by decide),
          lin_13_no_ext_pointwise _ _ _ _ _ (by decide),
          lin_13_no_ext_pointwise _ _ _ _ _ (by decide),
          lin_13_no_ext_pointwise _ _ _ _ _ (by decide)⟩

/-- Unified 4-survivor theorem for any `(P_a, P_b, P_c, P_d)` with `P_a + 3 P_b = -sign`,
    `P_c + P_d = 2 P_b`, and all 3 edges in `V_rem`. -/
theorem lin_13_four_survivors
    {a01 a02 a12 c1 c2 b01 b02 b12 e1 e2 u01 u02 u12 d1 d2 w01 w02 w12 f1 f2 : ZMod 5}
    (ha : IsS3Tuple a01 a02 a12 c1 c2)
    (hb : IsS3Tuple b01 b02 b12 e1 e2)
    (hu : IsS3Tuple u01 u02 u12 d1 d2)
    (hw : IsS3Tuple w01 w02 w12 f1 f2)
    (hab01 : a01 + 3 * b01 = 1) (hab02 : a02 + 3 * b02 = 1) (hab12 : a12 + 3 * b12 = 1)
    (habc1 : c1 + 3 * e1 = 4) (habc2 : c2 + 3 * e2 = 4)
    (huw01 : u01 + w01 = 2 * b01) (huw02 : u02 + w02 = 2 * b02) (huw12 : u12 + w12 = 2 * b12)
    (huwc1 : d1 + f1 = 2 * e1) (huwc2 : d2 + f2 = 2 * e2)
    (hv01 : InVRem ![a01 + 1, b01 + 1, u01 + 1, w01 + 1])
    (hv02 : InVRem ![a02 + 1, b02 + 1, u02 + 1, w02 + 1])
    (hv12 : InVRem ![a12 + 1, b12 + 1, u12 + 1, w12 + 1]) :
    (a01 = 2 ∧ a02 = 2 ∧ a12 = 4 ∧ c1 = 1 ∧ c2 = 1) ∨
    (a01 = 2 ∧ a02 = 4 ∧ a12 = 2 ∧ c1 = 1 ∧ c2 = 1) ∨
    (a01 = 4 ∧ a02 = 2 ∧ a12 = 2 ∧ c1 = 1 ∧ c2 = 1) ∨
    (a01 = 4 ∧ a02 = 4 ∧ a12 = 4 ∧ c1 = 3 ∧ c2 = 3) := by
  have h23 : (2 : ZMod 5) * 3 = 1 := by decide
  have hc2_eq : c2 = a01 * a02 * a12 * c1 ^ 3 := by
    have hmul := zmod5_mul_cube c1 ha.2.2.2.1
    calc c2 = (c1 * c1 ^ 3) * c2 := by rw [hmul, one_mul]
      _ = (c1 * c2) * c1 ^ 3 := by ring
      _ = a01 * a02 * a12 * c1 ^ 3 := by rw [← ha.2.2.2.2.2]
  have hd2_eq : d2 = u01 * u02 * u12 * d1 ^ 3 := by
    have hmul := zmod5_mul_cube d1 hu.2.2.2.1
    calc d2 = (d1 * d1 ^ 3) * d2 := by rw [hmul, one_mul]
      _ = (d1 * d2) * d1 ^ 3 := by ring
      _ = u01 * u02 * u12 * d1 ^ 3 := by rw [← hu.2.2.2.2.2]
  have hb01_eq : b01 = 2 * (1 - a01) := by
    calc b01 = (2 * 3) * b01 := by rw [h23, one_mul]
      _ = 2 * (3 * b01) := by ring
      _ = 2 * (1 - a01) := by congr 1; linear_combination hab01
  have hb02_eq : b02 = 2 * (1 - a02) := by
    calc b02 = (2 * 3) * b02 := by rw [h23, one_mul]
      _ = 2 * (3 * b02) := by ring
      _ = 2 * (1 - a02) := by congr 1; linear_combination hab02
  have hb12_eq : b12 = 2 * (1 - a12) := by
    calc b12 = (2 * 3) * b12 := by rw [h23, one_mul]
      _ = 2 * (3 * b12) := by ring
      _ = 2 * (1 - a12) := by congr 1; linear_combination hab12
  have he1_eq : e1 = 2 * (4 - c1) := by
    calc e1 = (2 * 3) * e1 := by rw [h23, one_mul]
      _ = 2 * (3 * e1) := by ring
      _ = 2 * (4 - c1) := by congr 1; linear_combination habc1
  have he2_eq : e2 = 2 * (4 - c2) := by
    calc e2 = (2 * 3) * e2 := by rw [h23, one_mul]
      _ = 2 * (3 * e2) := by ring
      _ = 2 * (4 - c2) := by congr 1; linear_combination habc2
  have hw01_eq : w01 = 4 * (1 - a01) - u01 := by rw [hb01_eq] at huw01; linear_combination huw01
  have hw02_eq : w02 = 4 * (1 - a02) - u02 := by rw [hb02_eq] at huw02; linear_combination huw02
  have hw12_eq : w12 = 4 * (1 - a12) - u12 := by rw [hb12_eq] at huw12; linear_combination huw12
  have hf1_eq : f1 = 4 * (4 - c1) - d1 := by rw [he1_eq] at huwc1; linear_combination huwc1
  have hf2_eq : f2 = 4 * (4 - c2) - d2 := by rw [he2_eq] at huwc2; linear_combination huwc2
  subst hb01_eq hb02_eq hb12_eq he1_eq he2_eq hw01_eq hw02_eq hw12_eq hf1_eq hf2_eq hd2_eq
  have h12 := lin_13_twelve_cases_kernel a01 a02 a12 c1 (by rwa [← hc2_eq]) (by rwa [← hc2_eq])
  rw [← hc2_eq] at h12
  have hkill := lin_13_kill_eight_kernel
  have hext : HasLin13Ext a01 a02 a12 c1 c2 := ⟨u01, u02, u12, d1, hu, hw, hv01, hv02, hv12⟩
  rcases h12 with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
                  ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
                  ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
                  ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
                  ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
                  ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact absurd hext hkill.1
  · exact absurd hext hkill.2.1
  · exact absurd hext hkill.2.2.1
  · exact absurd hext hkill.2.2.2.1
  · exact absurd hext hkill.2.2.2.2.1
  · exact absurd hext hkill.2.2.2.2.2.1
  · exact absurd hext hkill.2.2.2.2.2.2.1
  · exact absurd hext hkill.2.2.2.2.2.2.2
  · left; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · right; left; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · right; right; left; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · right; right; right; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private lemma vrem_pair_03_00_or_34_excludes_kernel :
    ∀ v0 v1 v2 v3 : ZMod 5,
      let v : Fin 4 → ZMod 5 := ![v0, v1, v2, v3]
      InVRem v →
      ((v0 = 0 ∧ v3 = 0) ∨ (v0 = 3 ∧ v3 = 4)) →
      ¬ IsOrbit0244 v ∧ ¬ IsOrbit2233 v := by
  decide

/-- Any `v ∈ V_rem` with `(v 0, v 3) ∈ {(0, 0), (3, 4)}` cannot lie in `IsOrbit0244`
    or `IsOrbit2233`. -/
theorem vrem_pair_03_00_or_34_excludes_0244_and_2233 (v : Fin 4 → ZMod 5) (hv : InVRem v)
    (hp : (v 0 = 0 ∧ v 3 = 0) ∨ (v 0 = 3 ∧ v 3 = 4)) :
    ¬ IsOrbit0244 v ∧ ¬ IsOrbit2233 v := by
  rw [fin4_eta v] at hv ⊢
  exact vrem_pair_03_00_or_34_excludes_kernel (v 0) (v 1) (v 2) (v 3) hv hp

/-- Exact `(0, 3, 3, 4)` complementary-triangle rigidity for `IsNormalizedZMod5`:
    if `edgeV B i j = ![0, 3, 3, 4]`, then on the complementary triangle `{a, b, c}`:
    - NO complementary edge lies in `IsOrbit0244` or `IsOrbit2233`, and
    - at least one complementary edge has `(v_0, v_3) = (0, 0)`. -/
theorem orbit_0334_complementary_rigidity
    {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    {i j a b c : Fin 5}
    (hij : i ≠ j)
    (hia : i ≠ a) (hib : i ≠ b) (hic : i ≠ c)
    (hja : j ≠ a) (hjb : j ≠ b) (hjc : j ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hvij : edgeV B i j = ![0, 3, 3, 4])
    (hvab : InVRem (edgeV B a b))
    (hvac : InVRem (edgeV B a c))
    (hvbc : InVRem (edgeV B b c)) :
    (¬ IsOrbit0244 (edgeV B a b) ∧ ¬ IsOrbit2233 (edgeV B a b)) ∧
    (¬ IsOrbit0244 (edgeV B a c) ∧ ¬ IsOrbit2233 (edgeV B a c)) ∧
    (¬ IsOrbit0244 (edgeV B b c) ∧ ¬ IsOrbit2233 (edgeV B b c)) ∧
    ((edgeV B a b 0 = 0 ∧ edgeV B a b 3 = 0) ∨
     (edgeV B a c 0 = 0 ∧ edgeV B a c 3 = 0) ∨
     (edgeV B b c 0 = 0 ∧ edgeV B b c 3 = 0)) := by
  have hfix_sw : ∀ {r s : Fin 5}, i ≠ r → i ≠ s → j ≠ r → j ≠ s →
      Equiv.swap r s i = i ∧ Equiv.swap r s j = j := fun hir his hjr hjs =>
    ⟨Equiv.swap_apply_of_ne_of_ne hir his, Equiv.swap_apply_of_ne_of_ne hjr hjs⟩
  have hfix_c3 : ∀ {r s t : Fin 5}, i ≠ r → i ≠ s → i ≠ t → j ≠ r → j ≠ s → j ≠ t →
      (Equiv.swap r s * Equiv.swap s t) i = i ∧ (Equiv.swap r s * Equiv.swap s t) j = j := by
    intro r s t hir his hit hjr hjs hjt
    constructor <;> simp [Equiv.Perm.mul_apply, *]
  have hsw_ab := hfix_sw hia hib hja hjb
  have hsw_ac := hfix_sw hia hic hja hjc
  have hsw_bc := hfix_sw hib hic hjb hjc
  have hc_abc := hfix_c3 hia hib hic hja hjb hjc
  have hc_acb := hfix_c3 hia hic hib hja hjc hjb
  have hlin_ab := orbit_0334_linear_eqs hB hij hvij hsw_ab.1 hsw_ab.2
  have hlin_ac := orbit_0334_linear_eqs hB hij hvij hsw_ac.1 hsw_ac.2
  have hlin_bc := orbit_0334_linear_eqs hB hij hvij hsw_bc.1 hsw_bc.2
  have hlin_c1 := orbit_0334_linear_eqs hB hij hvij hc_abc.1 hc_abc.2
  have hlin_c2 := orbit_0334_linear_eqs hB hij hvij hc_acb.1 hc_acb.2
  simp only [permProd_swap hB _ hab, permProd_swap hB _ hac, permProd_swap hB _ hbc,
             permProd_cycle3 hB _ hab hac hbc, permProd_cycle3 hB _ hac hab hbc.symm,
             Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hac, Equiv.Perm.sign_swap hbc, Equiv.Perm.sign_swap hbc.symm,
             map_mul] at hlin_ab hlin_ac hlin_bc hlin_c1 hlin_c2
  have hnegpos : (-1 : ZMod 5) = 4 := by decide
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_neg,
             mul_neg, neg_one_mul, hnegpos] at hlin_ab hlin_ac hlin_bc hlin_c1 hlin_c2
  have hre : ∀ r s : Fin 5, InVRem (edgeV B r s) →
      InVRem ![B 0 r s * B 0 s r + 1, B 3 r s * B 3 s r + 1,
               B 1 r s * B 1 s r + 1, B 2 r s * B 2 s r + 1] := by
    intro r s hv
    let π : Equiv.Perm (Fin 4) := Equiv.swap (1 : Fin 4) 3 * Equiv.swap (2 : Fin 4) 3
    have hπ : (fun k => edgeV B r s (π k)) =
        ![B 0 r s * B 0 s r + 1, B 3 r s * B 3 s r + 1,
          B 1 r s * B 1 s r + 1, B 2 r s * B 2 s r + 1] := by
      funext k
      fin_cases k <;> simp [π, edgeV, edgeW, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    rw [← hπ]
    exact hv.reindex π
  have h4 := lin_13_four_survivors
    (isS3Tuple_of_normalized hB 0 a b c)
    (isS3Tuple_of_normalized hB 3 a b c)
    (isS3Tuple_of_normalized hB 1 a b c)
    (isS3Tuple_of_normalized hB 2 a b c)
    hlin_ab.1 hlin_ac.1 hlin_bc.1 hlin_c1.1 hlin_c2.1
    hlin_ab.2 hlin_ac.2 hlin_bc.2 hlin_c1.2 hlin_c2.2
    (hre a b hvab) (hre a c hvac) (hre b c hvbc)
  have hpair : ∀ {r s : Fin 5} (hrs : r ≠ s) (heq : edgeW B r s 0 + 3 * edgeW B r s 3 = 1),
      (edgeW B r s 0 = 2 → edgeV B r s 0 = 3 ∧ edgeV B r s 3 = 4) ∧
      (edgeW B r s 0 = 4 → edgeV B r s 0 = 0 ∧ edgeV B r s 3 = 0) := by
    intro r s _ heq
    have h23 : (2 : ZMod 5) * 3 = 1 := by decide
    have hw3 : edgeW B r s 3 = 2 * (1 - edgeW B r s 0) := by
      calc edgeW B r s 3 = (2 * 3) * edgeW B r s 3 := by rw [h23, one_mul]
        _ = 2 * (3 * edgeW B r s 3) := by ring
        _ = 2 * (1 - edgeW B r s 0) := by congr 1; linear_combination heq
    constructor
    · intro h0
      unfold edgeV
      rw [hw3, h0]; constructor <;> decide
    · intro h0
      unfold edgeV
      rw [hw3, h0]; constructor <;> decide
  have hp_ab := hpair hab hlin_ab.1
  have hp_ac := hpair hac hlin_ac.1
  have hp_bc := hpair hbc hlin_bc.1
  rcases h4 with ⟨h01, h02, h12, _, _⟩ | ⟨h01, h02, h12, _, _⟩ |
                 ⟨h01, h02, h12, _, _⟩ | ⟨h01, h02, h12, _, _⟩
  · exact ⟨vrem_pair_03_00_or_34_excludes_0244_and_2233 _ hvab (Or.inr (hp_ab.1 h01)),
           vrem_pair_03_00_or_34_excludes_0244_and_2233 _ hvac (Or.inr (hp_ac.1 h02)),
           vrem_pair_03_00_or_34_excludes_0244_and_2233 _ hvbc (Or.inl (hp_bc.2 h12)),
           Or.inr (Or.inr (hp_bc.2 h12))⟩
  · exact ⟨vrem_pair_03_00_or_34_excludes_0244_and_2233 _ hvab (Or.inr (hp_ab.1 h01)),
           vrem_pair_03_00_or_34_excludes_0244_and_2233 _ hvac (Or.inl (hp_ac.2 h02)),
           vrem_pair_03_00_or_34_excludes_0244_and_2233 _ hvbc (Or.inr (hp_bc.1 h12)),
           Or.inr (Or.inl (hp_ac.2 h02))⟩
  · exact ⟨vrem_pair_03_00_or_34_excludes_0244_and_2233 _ hvab (Or.inl (hp_ab.2 h01)),
           vrem_pair_03_00_or_34_excludes_0244_and_2233 _ hvac (Or.inr (hp_ac.1 h02)),
           vrem_pair_03_00_or_34_excludes_0244_and_2233 _ hvbc (Or.inr (hp_bc.1 h12)),
           Or.inl (hp_ab.2 h01)⟩
  · exact ⟨vrem_pair_03_00_or_34_excludes_0244_and_2233 _ hvab (Or.inl (hp_ab.2 h01)),
           vrem_pair_03_00_or_34_excludes_0244_and_2233 _ hvac (Or.inl (hp_ac.2 h02)),
           vrem_pair_03_00_or_34_excludes_0244_and_2233 _ hvbc (Or.inl (hp_bc.2 h12)),
           Or.inl (hp_ab.2 h01)⟩

/-! ## Section 2: Mutual Exclusion of `IsOrbit0244` and `IsOrbit0334` on Disjoint Edges -/

private lemma exists_perm_eq_0334_kernel :
    ∀ v0 v1 v2 v3 : ZMod 5,
      let v : Fin 4 → ZMod 5 := ![v0, v1, v2, v3]
      IsOrbit0334 v →
      ∃ π : Equiv.Perm (Fin 4), (fun k => v (π k)) = ![0, 3, 3, 4] := by
  decide

lemma exists_perm_eq_0334 (v : Fin 4 → ZMod 5) (hv : IsOrbit0334 v) :
    ∃ π : Equiv.Perm (Fin 4), (fun k => v (π k)) = ![0, 3, 3, 4] := by
  rw [fin4_eta v] at hv ⊢
  exact exists_perm_eq_0334_kernel (v 0) (v 1) (v 2) (v 3) hv

/-- Mutual exclusion: in any `IsNormalizedZMod5 B` whose complementary edges lie in `V_rem`,
    no two disjoint edges `{i, j}` and `{a, b}` can have `IsOrbit0334 (edgeV B i j)` and
    `IsOrbit0244 (edgeV B a b)`. -/
theorem no_disjoint_0334_0244
    {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    {i j a b c : Fin 5}
    (hij : i ≠ j)
    (hia : i ≠ a) (hib : i ≠ b) (hic : i ≠ c)
    (hja : j ≠ a) (hjb : j ≠ b) (hjc : j ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hvab : InVRem (edgeV B a b))
    (hvac : InVRem (edgeV B a c))
    (hvbc : InVRem (edgeV B b c))
    (h0334 : IsOrbit0334 (edgeV B i j)) :
    ¬ IsOrbit0244 (edgeV B a b) := by
  rcases exists_perm_eq_0334 (edgeV B i j) h0334 with ⟨π, hπ⟩
  let B' : Fin 4 → Fin 5 → Fin 5 → ZMod 5 := fun k => B (π k)
  have hB' : IsNormalizedZMod5 B' := hB.reindex π
  have hrig := orbit_0334_complementary_rigidity hB' hij hia hib hic hja hjb hjc hab hac hbc
    hπ (hvab.reindex π) (hvac.reindex π) (hvbc.reindex π)
  intro h0244
  exact hrig.1.1 ((IsOrbit0244.reindex_iff (edgeV B a b) π).mpr h0244)

/-- Symmetric form: if `IsOrbit0244 (edgeV B i j)`, no disjoint edge `{a, b}` can lie in
    `IsOrbit0334`. -/
theorem no_disjoint_0244_0334
    {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    {i j a b c : Fin 5}
    (hij : i ≠ j)
    (hia : i ≠ a) (hib : i ≠ b) (hic : i ≠ c)
    (hja : j ≠ a) (hjb : j ≠ b) (hjc : j ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hvij : InVRem (edgeV B i j))
    (hvic : InVRem (edgeV B i c))
    (hvjc : InVRem (edgeV B j c))
    (h0244 : IsOrbit0244 (edgeV B i j)) :
    ¬ IsOrbit0334 (edgeV B a b) := by
  intro h0334
  exact no_disjoint_0334_0244 hB hab hia.symm hja.symm hac hib.symm hjb.symm hbc hij hic hjc
    hvij hvic hvjc h0334 h0244

/-! ## Section 3: Total Complementary Collapse of `IsOrbit0244` (4 Survivors → 1 Unique Case) -/

private lemma vrem_orth_0244_pair_34_is_0334_kernel :
    ∀ v0 v1 v2 v3 : ZMod 5,
      let v : Fin 4 → ZMod 5 := ![v0, v1, v2, v3]
      InVRem v →
      2 * v1 + 4 * v2 + 4 * v3 = 0 →
      v0 = 3 → v1 = 4 →
      IsOrbit0334 v := by
  decide

/-- Any `v ∈ V_rem` orthogonal to `![0, 2, 4, 4]` with `(v 0, v 1) = (3, 4)` must lie in
    `IsOrbit0334`. -/
theorem vrem_orth_0244_pair_34_is_0334 (v : Fin 4 → ZMod 5) (hv : InVRem v)
    (horth : 2 * v 1 + 4 * v 2 + 4 * v 3 = 0) (h0 : v 0 = 3) (h1 : v 1 = 4) :
    IsOrbit0334 v := by
  rw [fin4_eta v] at hv ⊢
  exact vrem_orth_0244_pair_34_is_0334_kernel (v 0) (v 1) (v 2) (v 3) hv horth h0 h1

private lemma vrem_pair_00_classification_kernel :
    ∀ v0 v1 v2 v3 : ZMod 5,
      let v : Fin 4 → ZMod 5 := ![v0, v1, v2, v3]
      InVRem v →
      v0 = 0 → v1 = 0 →
      v = ![0, 0, 0, 0] ∨ v = ![0, 0, 2, 3] ∨ v = ![0, 0, 3, 2] := by
  decide

/-- Any `v ∈ V_rem` with `v 0 = 0 ∧ v 1 = 0` is one of `![0,0,0,0]`, `![0,0,2,3]`,
    `![0,0,3,2]`. -/
theorem vrem_pair_00_classification (v : Fin 4 → ZMod 5) (hv : InVRem v)
    (h0 : v 0 = 0) (h1 : v 1 = 0) :
    v = ![0, 0, 0, 0] ∨ v = ![0, 0, 2, 3] ∨ v = ![0, 0, 3, 2] := by
  rw [fin4_eta v] at hv ⊢
  exact vrem_pair_00_classification_kernel (v 0) (v 1) (v 2) (v 3) hv h0 h1

/-- Total complementary collapse of `IsOrbit0244`: if `edgeV B i j = ![0, 2, 4, 4]`
    (with all edges in `V_rem`), then 3 of the 4 `2nm` survivors are eliminated by
    `no_disjoint_0244_0334`, uniquely pinning:
    - every complementary edge `{a, b}`, `{a, c}`, `{b, c}` into
      `{![0,0,0,0], ![0,0,2,3], ![0,0,3,2]}`,
    - `P_0 = (4, 4, 4, 3, 3)` and `P_1 = (4, 4, 4, 2, 2)` on `S_3({a, b, c})`. -/
theorem orbit_0244_complementary_collapse
    {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    {i j a b c : Fin 5}
    (hij : i ≠ j)
    (hia : i ≠ a) (hib : i ≠ b) (hic : i ≠ c)
    (hja : j ≠ a) (hjb : j ≠ b) (hjc : j ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hvij : edgeV B i j = ![0, 2, 4, 4])
    (hrem : ∀ r s : Fin 5, r ≠ s → InVRem (edgeV B r s)) :
    (edgeV B a b = ![0, 0, 0, 0] ∨ edgeV B a b = ![0, 0, 2, 3] ∨ edgeV B a b = ![0, 0, 3, 2]) ∧
    (edgeV B a c = ![0, 0, 0, 0] ∨ edgeV B a c = ![0, 0, 2, 3] ∨ edgeV B a c = ![0, 0, 3, 2]) ∧
    (edgeV B b c = ![0, 0, 0, 0] ∨ edgeV B b c = ![0, 0, 2, 3] ∨ edgeV B b c = ![0, 0, 3, 2]) ∧
    (B 0 a b * B 0 b c * B 0 c a = 3 ∧ B 0 a c * B 0 c b * B 0 b a = 3 ∧
     B 1 a b * B 1 b c * B 1 c a = 2 ∧ B 1 a c * B 1 c b * B 1 b a = 2) := by
  have h0244_ij : IsOrbit0244 (edgeV B i j) := by rw [hvij]; decide
  have h5 : (5 : ZMod 5) = 0 := by decide
  have hfix_sw : ∀ {r s : Fin 5}, i ≠ r → i ≠ s → j ≠ r → j ≠ s →
      Equiv.swap r s i = i ∧ Equiv.swap r s j = j := fun hir his hjr hjs =>
    ⟨Equiv.swap_apply_of_ne_of_ne hir his, Equiv.swap_apply_of_ne_of_ne hjr hjs⟩
  have hfix_c3 : ∀ {r s t : Fin 5}, i ≠ r → i ≠ s → i ≠ t → j ≠ r → j ≠ s → j ≠ t →
      (Equiv.swap r s * Equiv.swap s t) i = i ∧ (Equiv.swap r s * Equiv.swap s t) j = j := by
    intro r s t hir his hit hjr hjs hjt
    constructor <;> simp [Equiv.Perm.mul_apply, *]
  have hsw_ab := hfix_sw hia hib hja hjb
  have hsw_ac := hfix_sw hia hic hja hjc
  have hsw_bc := hfix_sw hib hic hjb hjc
  have hc_abc := hfix_c3 hia hib hic hja hjb hjc
  have hc_acb := hfix_c3 hia hic hib hja hjc hjb
  have hlin_ab := orbit_0244_linear_eqs hB hij hvij hsw_ab.1 hsw_ab.2
  have hlin_ac := orbit_0244_linear_eqs hB hij hvij hsw_ac.1 hsw_ac.2
  have hlin_bc := orbit_0244_linear_eqs hB hij hvij hsw_bc.1 hsw_bc.2
  have hlin_c1 := orbit_0244_linear_eqs hB hij hvij hc_abc.1 hc_abc.2
  have hlin_c2 := orbit_0244_linear_eqs hB hij hvij hc_acb.1 hc_acb.2
  simp only [permProd_swap hB _ hab, permProd_swap hB _ hac, permProd_swap hB _ hbc,
             permProd_cycle3 hB _ hab hac hbc, permProd_cycle3 hB _ hac hab hbc.symm,
             Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hac, Equiv.Perm.sign_swap hbc, Equiv.Perm.sign_swap hbc.symm,
             map_mul] at hlin_ab hlin_ac hlin_bc hlin_c1 hlin_c2
  have hnegpos : (-1 : ZMod 5) = 4 := by decide
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_neg,
             mul_neg, neg_one_mul, hnegpos] at hlin_ab hlin_ac hlin_bc hlin_c1 hlin_c2
  have hmk_rem : ∀ r s : Fin 5, r ≠ s →
      InVRem ![B 0 r s * B 0 s r + 1, B 1 r s * B 1 s r + 1,
               B 2 r s * B 2 s r + 1, B 3 r s * B 3 s r + 1] := by
    intro r s hrs
    have heq : ![B 0 r s * B 0 s r + 1, B 1 r s * B 1 s r + 1,
                 B 2 r s * B 2 s r + 1, B 3 r s * B 3 s r + 1] = edgeV B r s := by
      funext k; fin_cases k <;> rfl
    rw [heq]
    exact hrem r s hrs
  have h4 := lin_13_four_survivors
    (isS3Tuple_of_normalized hB 0 a b c)
    (isS3Tuple_of_normalized hB 1 a b c)
    (isS3Tuple_of_normalized hB 2 a b c)
    (isS3Tuple_of_normalized hB 3 a b c)
    hlin_ab.1 hlin_ac.1 hlin_bc.1 hlin_c1.1 hlin_c2.1
    hlin_ab.2 hlin_ac.2 hlin_bc.2 hlin_c1.2 hlin_c2.2
    (hmk_rem a b hab) (hmk_rem a c hac) (hmk_rem b c hbc)
  have hno2 : ∀ {r s t : Fin 5},
      i ≠ r → i ≠ s → i ≠ t → j ≠ r → j ≠ s → j ≠ t →
      r ≠ s → r ≠ t → s ≠ t →
      edgeW B r s 0 + 3 * edgeW B r s 1 = 1 →
      edgeW B r s 2 + edgeW B r s 3 = 2 * edgeW B r s 1 →
      edgeW B r s 0 ≠ 2 := by
    intro r s t hir his hit hjr hjs hjt hrs hrt hst h1 h2 hw0
    have h23 : (2 : ZMod 5) * 3 = 1 := by decide
    have hw1 : edgeW B r s 1 = 3 := by
      have h : 3 * edgeW B r s 1 = 4 := by linear_combination h1 - hw0 - h5
      calc edgeW B r s 1 = (2 * 3) * edgeW B r s 1 := by rw [h23, one_mul]
        _ = 2 * (3 * edgeW B r s 1) := by ring
        _ = 2 * 4 := by rw [h]
        _ = 3 := by decide
    have hv0 : edgeV B r s 0 = 3 := by unfold edgeV; rw [hw0]; decide
    have hv1 : edgeV B r s 1 = 4 := by unfold edgeV; rw [hw1]; decide
    have horth : 2 * edgeV B r s 1 + 4 * edgeV B r s 2 + 4 * edgeV B r s 3 = 0 := by
      unfold edgeV
      linear_combination 4 * h2 + 2 * (edgeW B r s 1 + 1) * h5
    have h0334 : IsOrbit0334 (edgeV B r s) :=
      vrem_orth_0244_pair_34_is_0334 (edgeV B r s) (hrem r s hrs) horth hv0 hv1
    exact no_disjoint_0244_0334 hB hij hir his hit hjr hjs hjt hrs hrt hst
      (hrem i j hij) (hrem i t hit) (hrem j t hjt) h0244_ij h0334
  rcases h4 with ⟨h01, _, _, _, _⟩ | ⟨h01, _, _, _, _⟩ |
                 ⟨_, h02, _, _, _⟩ | ⟨h01, h02, h12, hc1, hc2⟩
  · exact absurd h01 (hno2 hia hib hic hja hjb hjc hab hac hbc hlin_ab.1 hlin_ab.2)
  · exact absurd h01 (hno2 hia hib hic hja hjb hjc hab hac hbc hlin_ab.1 hlin_ab.2)
  · exact absurd h02 (hno2 hia hic hib hja hjc hjb hac hab hbc.symm hlin_ac.1 hlin_ac.2)
  · have h23 : (2 : ZMod 5) * 3 = 1 := by decide
    have hpair00 : ∀ {r s : Fin 5} (hrs : r ≠ s),
        edgeW B r s 0 + 3 * edgeW B r s 1 = 1 → edgeW B r s 0 = 4 →
        edgeV B r s = ![0, 0, 0, 0] ∨ edgeV B r s = ![0, 0, 2, 3] ∨ edgeV B r s = ![0, 0, 3, 2] := by
      intro r s hrs heq h0
      have hw1 : edgeW B r s 1 = 4 := by
        have h : 3 * edgeW B r s 1 = 2 := by linear_combination heq - h0 - h5
        calc edgeW B r s 1 = (2 * 3) * edgeW B r s 1 := by rw [h23, one_mul]
          _ = 2 * (3 * edgeW B r s 1) := by ring
          _ = 2 * 2 := by rw [h]
          _ = 4 := by decide
      refine vrem_pair_00_classification (edgeV B r s) (hrem r s hrs) ?_ ?_
      · unfold edgeV; rw [h0]; decide
      · unfold edgeV; rw [hw1]; decide
    have he1 : B 1 a b * B 1 b c * B 1 c a = 2 := by
      have h : 3 * (B 1 a b * B 1 b c * B 1 c a) = 1 := by linear_combination hlin_c1.1 - hc1
      calc B 1 a b * B 1 b c * B 1 c a
          = (2 * 3) * (B 1 a b * B 1 b c * B 1 c a) := by rw [h23, one_mul]
        _ = 2 * (3 * (B 1 a b * B 1 b c * B 1 c a)) := by ring
        _ = 2 * 1 := by rw [h]
        _ = 2 := by decide
    have he2 : B 1 a c * B 1 c b * B 1 b a = 2 := by
      have h : 3 * (B 1 a c * B 1 c b * B 1 b a) = 1 := by linear_combination hlin_c2.1 - hc2
      calc B 1 a c * B 1 c b * B 1 b a
          = (2 * 3) * (B 1 a c * B 1 c b * B 1 b a) := by rw [h23, one_mul]
        _ = 2 * (3 * (B 1 a c * B 1 c b * B 1 b a)) := by ring
        _ = 2 * 1 := by rw [h]
        _ = 2 := by decide
    exact ⟨hpair00 hab hlin_ab.1 h01, hpair00 hac hlin_ac.1 h02, hpair00 hbc hlin_bc.1 h12,
           hc1, hc2, he1, he2⟩

/-! ## Section 4: Exact `IsOrbit0023` Complementary Equality & Disjoint-Support Law -/

/-- If `edgeV B i j = ![0, 0, 2, 3]`, then for EVERY `τ` fixing `i` and `j`:
    `permProd B 2 τ = permProd B 3 τ` and `P_0(τ) + P_1(τ) + 2 P_2(τ) = -sign(τ)`. -/
theorem orbit_0023_complementary_eq
    {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    {i j : Fin 5} (hij : i ≠ j) (hv : edgeV B i j = ![0, 0, 2, 3])
    {τ : Equiv.Perm (Fin 5)} (hτi : τ i = i) (hτj : τ j = j) :
    permProd B 2 τ = permProd B 3 τ ∧
    permProd B 0 τ + permProd B 1 τ + 2 * permProd B 2 τ =
      -(((Equiv.Perm.sign τ : ℤ)) : ZMod 5) := by
  have horth : 2 * permProd B 2 τ + 3 * permProd B 3 τ = 0 := by
    have h := edgeV_dot_perm_fixing hB hij hτi hτj
    rw [hv] at h
    simpa [Fin.sum_univ_four, add_assoc] using h
  have h5 : (5 : ZMod 5) = 0 := by decide
  have heq : permProd B 2 τ = permProd B 3 τ := by
    linear_combination 3 * horth - (permProd B 2 τ + 2 * permProd B 3 τ) * h5
  refine ⟨heq, ?_⟩
  have hsum : permProd B 0 τ + permProd B 1 τ + permProd B 2 τ + permProd B 3 τ =
      -(((Equiv.Perm.sign τ : ℤ)) : ZMod 5) := by
    have h := hB.sum_eq τ
    simpa [permProd, Fin.sum_univ_four, add_assoc] using h
  rw [← heq] at hsum
  linear_combination hsum

/-- Corollary: every edge `{r, s}` disjoint from an edge with `edgeV B i j = ![0, 0, 2, 3]`
    satisfies `edgeV B r s 2 = edgeV B r s 3`. -/
theorem orbit_0023_complementary_edge_eq
    {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    {i j r s : Fin 5} (hij : i ≠ j) (hrs : r ≠ s)
    (hir : i ≠ r) (his : i ≠ s) (hjr : j ≠ r) (hjs : j ≠ s)
    (hv : edgeV B i j = ![0, 0, 2, 3]) :
    edgeV B r s 2 = edgeV B r s 3 := by
  have h := (orbit_0023_complementary_eq hB hij hv
    (Equiv.swap_apply_of_ne_of_ne hir his) (Equiv.swap_apply_of_ne_of_ne hjr hjs)).1
  rw [permProd_swap hB 2 hrs, permProd_swap hB 3 hrs] at h
  unfold edgeV
  rw [h]

private lemma orth_0023_in_0023_disjoint_support_kernel :
    ∀ v0 v1 v2 v3 : ZMod 5,
      let v : Fin 4 → ZMod 5 := ![v0, v1, v2, v3]
      IsOrbit0023 v → v2 = v3 →
      v = ![2, 3, 0, 0] ∨ v = ![3, 2, 0, 0] := by
  decide

/-- Disjoint-support law for `IsOrbit0023`: any `IsOrbit0023` vector with `v 2 = v 3`
    must be `![2, 3, 0, 0]` or `![3, 2, 0, 0]`. -/
theorem orth_0023_in_0023_disjoint_support (v : Fin 4 → ZMod 5)
    (h0023 : IsOrbit0023 v) (heq : v 2 = v 3) :
    v = ![2, 3, 0, 0] ∨ v = ![3, 2, 0, 0] := by
  rw [fin4_eta v] at h0023 ⊢
  exact orth_0023_in_0023_disjoint_support_kernel (v 0) (v 1) (v 2) (v 3) h0023 heq

/-! ## Section 5: `IsOrbit2233` Unique Complementary 3-Cycle Pinning -/

private lemma two_term_S3_pin_kernel :
    ∀ t02 t12 c1 : ZMod 5,
      let c2 : ZMod 5 := t02 * t12 * c1 ^ 3
      IsS3Tuple 1 t02 t12 c1 c2 →
      IsS3Tuple 2 (3 - t02) (3 - t12) (2 - c1) (2 - c2) →
      c1 = 3 ∧ c2 = 3 ∧
      ((t02 = 1 ∧ t12 = 4) ∨ (t02 = 4 ∧ t12 = 1)) := by
  decide

/-- When `(t01, u01) = (1, 2)` in a 2-term `S_3` pair summing to `2 * sign`, both 3-cycles
    are uniquely pinned (`c1 = c2 = 3`, `d1 = d2 = 4`) and the remaining two edges are one of
    exactly 2 pairs. -/
theorem two_term_S3_pin_of_first_edge
    (t02 t12 c1 c2 u02 u12 d1 d2 : ZMod 5)
    (h : IsTwoTermS3Pair 1 t02 t12 c1 c2 2 u02 u12 d1 d2) :
    c1 = 3 ∧ c2 = 3 ∧ d1 = 4 ∧ d2 = 4 ∧
    ((t02 = 1 ∧ u02 = 2 ∧ t12 = 4 ∧ u12 = 4) ∨
     (t02 = 4 ∧ u02 = 4 ∧ t12 = 1 ∧ u12 = 2)) := by
  rcases h with ⟨ht, hu, _, h02, h12, hd1, hd2⟩
  have hu02 : u02 = 3 - t02 := by linear_combination h02
  have hu12 : u12 = 3 - t12 := by linear_combination h12
  have hd1_eq : d1 = 2 - c1 := by linear_combination hd1
  have hd2_eq : d2 = 2 - c2 := by linear_combination hd2
  have hc2_eq : c2 = t02 * t12 * c1 ^ 3 := by
    have hmul := zmod5_mul_cube c1 ht.2.2.2.1
    calc c2 = (c1 * c1 ^ 3) * c2 := by rw [hmul, one_mul]
      _ = (c1 * c2) * c1 ^ 3 := by ring
      _ = (1 * t02 * t12) * c1 ^ 3 := by rw [← ht.2.2.2.2.2]
      _ = t02 * t12 * c1 ^ 3 := by ring
  subst hu02 hu12 hd1_eq hd2_eq
  have hker := two_term_S3_pin_kernel t02 t12 c1 (by rwa [← hc2_eq]) (by rwa [← hc2_eq])
  rw [← hc2_eq] at hker
  rcases hker with ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · refine ⟨rfl, rfl, by decide, by decide, Or.inl ⟨rfl, by decide, rfl, by decide⟩⟩
  · refine ⟨rfl, rfl, by decide, by decide, Or.inr ⟨rfl, by decide, rfl, by decide⟩⟩

/-- Helper: `edgeV B i j = ![2, 2, 3, 3]` gives `P_0 + P_1 = 2 * sign` and
    `P_2 + P_3 = 2 * sign` on any `τ` fixing `i, j`. -/
lemma orbit_2233_pair_sums {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    {i j : Fin 5} (hij : i ≠ j) (hv : edgeV B i j = ![2, 2, 3, 3])
    {τ : Equiv.Perm (Fin 5)} (hτi : τ i = i) (hτj : τ j = j) :
    permProd B 0 τ + permProd B 1 τ = 2 * (((Equiv.Perm.sign τ : ℤ)) : ZMod 5) ∧
    permProd B 2 τ + permProd B 3 τ = 2 * (((Equiv.Perm.sign τ : ℤ)) : ZMod 5) := by
  have hsum : permProd B 0 τ + permProd B 1 τ + permProd B 2 τ + permProd B 3 τ =
      -(((Equiv.Perm.sign τ : ℤ)) : ZMod 5) := by
    have h := hB.sum_eq τ
    simpa [permProd, Fin.sum_univ_four, add_assoc] using h
  have horth : 2 * permProd B 0 τ + 2 * permProd B 1 τ +
      3 * permProd B 2 τ + 3 * permProd B 3 τ = 0 := by
    have h := edgeV_dot_perm_fixing hB hij hτi hτj
    rw [hv] at h
    simpa [Fin.sum_univ_four, add_assoc] using h
  have h5 : (5 : ZMod 5) = 0 := by decide
  have h23 : permProd B 2 τ + permProd B 3 τ = 2 * (((Equiv.Perm.sign τ : ℤ)) : ZMod 5) := by
    linear_combination horth - 2 * hsum
  have h01 : permProd B 0 τ + permProd B 1 τ = 2 * (((Equiv.Perm.sign τ : ℤ)) : ZMod 5) := by
    linear_combination hsum - h23 - (((Equiv.Perm.sign τ : ℤ)) : ZMod 5) * h5
  exact ⟨h01, h23⟩

/-- Complementary 3-cycle pinning for `IsOrbit2233`: if `edgeV B i j = ![2, 2, 3, 3]` and
    complementary edge `edgeV B a b = ![2, 3, 2, 3]`, then on `{a, b, c}` BOTH 3-cycles are
    uniquely pinned to `![3, 4, 3, 4]` and `(edgeV B a c, edgeV B b c)` lies in 4 exact pairs. -/
theorem orbit_2233_complementary_pinning
    {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    {i j a b c : Fin 5}
    (hij : i ≠ j)
    (hia : i ≠ a) (hib : i ≠ b) (hic : i ≠ c)
    (hja : j ≠ a) (hjb : j ≠ b) (hjc : j ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hvij : edgeV B i j = ![2, 2, 3, 3])
    (hvab : edgeV B a b = ![2, 3, 2, 3]) :
    (∀ k : Fin 4, permProd B k (Equiv.swap a b * Equiv.swap b c) = (![3, 4, 3, 4] : Fin 4 → ZMod 5) k) ∧
    (∀ k : Fin 4, permProd B k (Equiv.swap a c * Equiv.swap c b) = (![3, 4, 3, 4] : Fin 4 → ZMod 5) k) ∧
    ((edgeV B a c = ![2, 3, 2, 3] ∧ edgeV B b c = ![0, 0, 0, 0]) ∨
     (edgeV B a c = ![2, 3, 0, 0] ∧ edgeV B b c = ![0, 0, 2, 3]) ∨
     (edgeV B a c = ![0, 0, 2, 3] ∧ edgeV B b c = ![2, 3, 0, 0]) ∨
     (edgeV B a c = ![0, 0, 0, 0] ∧ edgeV B b c = ![2, 3, 2, 3])) := by
  have hfix_sw : ∀ {r s : Fin 5}, i ≠ r → i ≠ s → j ≠ r → j ≠ s →
      Equiv.swap r s i = i ∧ Equiv.swap r s j = j := fun hir his hjr hjs =>
    ⟨Equiv.swap_apply_of_ne_of_ne hir his, Equiv.swap_apply_of_ne_of_ne hjr hjs⟩
  have hfix_c3 : ∀ {r s t : Fin 5}, i ≠ r → i ≠ s → i ≠ t → j ≠ r → j ≠ s → j ≠ t →
      (Equiv.swap r s * Equiv.swap s t) i = i ∧ (Equiv.swap r s * Equiv.swap s t) j = j := by
    intro r s t hir his hit hjr hjs hjt
    constructor <;> simp [Equiv.Perm.mul_apply, *]
  have hsw_ab := hfix_sw hia hib hja hjb
  have hsw_ac := hfix_sw hia hic hja hjc
  have hsw_bc := hfix_sw hib hic hjb hjc
  have hc_abc := hfix_c3 hia hib hic hja hjb hjc
  have hc_acb := hfix_c3 hia hic hib hja hjc hjb
  have hs_ab := orbit_2233_pair_sums hB hij hvij hsw_ab.1 hsw_ab.2
  have hs_ac := orbit_2233_pair_sums hB hij hvij hsw_ac.1 hsw_ac.2
  have hs_bc := orbit_2233_pair_sums hB hij hvij hsw_bc.1 hsw_bc.2
  have hs_c1 := orbit_2233_pair_sums hB hij hvij hc_abc.1 hc_abc.2
  have hs_c2 := orbit_2233_pair_sums hB hij hvij hc_acb.1 hc_acb.2
  simp only [permProd_swap hB _ hab, permProd_swap hB _ hac, permProd_swap hB _ hbc,
             permProd_cycle3 hB _ hab hac hbc, permProd_cycle3 hB _ hac hab hbc.symm,
             Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hac, Equiv.Perm.sign_swap hbc, Equiv.Perm.sign_swap hbc.symm,
             map_mul] at hs_ab hs_ac hs_bc hs_c1 hs_c2
  have h2neg : (2 : ZMod 5) * (-1) = 3 := by decide
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
             mul_neg, neg_neg, mul_one, h2neg] at hs_ab hs_ac hs_bc hs_c1 hs_c2
  have hw_ab0 : edgeW B a b 0 = 1 := by
    have h := congrFun hvab 0; simp [edgeV] at h; linear_combination h
  have hw_ab1 : edgeW B a b 1 = 2 := by
    have h := congrFun hvab 1; simp [edgeV] at h; linear_combination h
  have hw_ab2 : edgeW B a b 2 = 1 := by
    have h := congrFun hvab 2; simp [edgeV] at h; linear_combination h
  have hw_ab3 : edgeW B a b 3 = 2 := by
    have h := congrFun hvab 3; simp [edgeV] at h; linear_combination h
  have hp01 : IsTwoTermS3Pair 1 (edgeW B a c 0) (edgeW B b c 0)
      (B 0 a b * B 0 b c * B 0 c a) (B 0 a c * B 0 c b * B 0 b a)
      2 (edgeW B a c 1) (edgeW B b c 1)
      (B 1 a b * B 1 b c * B 1 c a) (B 1 a c * B 1 c b * B 1 b a) := by
    refine ⟨?_, ?_, by decide, hs_ac.1, hs_bc.1, hs_c1.1, hs_c2.1⟩
    · have h0 := isS3Tuple_of_normalized hB 0 a b c
      change IsS3Tuple (edgeW B a b 0) (edgeW B a c 0) (edgeW B b c 0) _ _ at h0
      rwa [hw_ab0] at h0
    · have h1 := isS3Tuple_of_normalized hB 1 a b c
      change IsS3Tuple (edgeW B a b 1) (edgeW B a c 1) (edgeW B b c 1) _ _ at h1
      rwa [hw_ab1] at h1
  have hp23 : IsTwoTermS3Pair 1 (edgeW B a c 2) (edgeW B b c 2)
      (B 2 a b * B 2 b c * B 2 c a) (B 2 a c * B 2 c b * B 2 b a)
      2 (edgeW B a c 3) (edgeW B b c 3)
      (B 3 a b * B 3 b c * B 3 c a) (B 3 a c * B 3 c b * B 3 b a) := by
    refine ⟨?_, ?_, by decide, hs_ac.2, hs_bc.2, hs_c1.2, hs_c2.2⟩
    · have h2 := isS3Tuple_of_normalized hB 2 a b c
      change IsS3Tuple (edgeW B a b 2) (edgeW B a c 2) (edgeW B b c 2) _ _ at h2
      rwa [hw_ab2] at h2
    · have h3 := isS3Tuple_of_normalized hB 3 a b c
      change IsS3Tuple (edgeW B a b 3) (edgeW B a c 3) (edgeW B b c 3) _ _ at h3
      rwa [hw_ab3] at h3
  obtain ⟨hc0_1, hc0_2, hc1_1, hc1_2, he01⟩ := two_term_S3_pin_of_first_edge _ _ _ _ _ _ _ _ hp01
  obtain ⟨hc2_1, hc2_2, hc3_1, hc3_2, he23⟩ := two_term_S3_pin_of_first_edge _ _ _ _ _ _ _ _ hp23
  refine ⟨?_, ?_, ?_⟩
  · intro k; rw [permProd_cycle3 hB k hab hac hbc]
    fin_cases k <;> simp [hc0_1, hc1_1, hc2_1, hc3_1]
  · intro k; rw [permProd_cycle3 hB k hac hab hbc.symm]
    fin_cases k <;> simp [hc0_2, hc1_2, hc2_2, hc3_2]
  · have hmk : ∀ (r s : Fin 5) (a0 a1 a2 a3 b0 b1 b2 b3 : ZMod 5),
        edgeW B r s 0 = a0 → edgeW B r s 1 = a1 → edgeW B r s 2 = a2 → edgeW B r s 3 = a3 →
        a0 + 1 = b0 → a1 + 1 = b1 → a2 + 1 = b2 → a3 + 1 = b3 →
        edgeV B r s = ![b0, b1, b2, b3] := by
      intro r s a0 a1 a2 a3 b0 b1 b2 b3 h0 h1 h2 h3 g0 g1 g2 g3
      funext k; fin_cases k <;> simp [edgeV, h0, h1, h2, h3, g0, g1, g2, g3]
    rcases he01 with ⟨ha0, ha1, hb0, hb1⟩ | ⟨ha0, ha1, hb0, hb1⟩ <;>
    rcases he23 with ⟨ha2, ha3, hb2, hb3⟩ | ⟨ha2, ha3, hb2, hb3⟩
    · left
      exact ⟨hmk a c 1 2 1 2 2 3 2 3 ha0 ha1 ha2 ha3 (by decide) (by decide) (by decide) (by decide),
             hmk b c 4 4 4 4 0 0 0 0 hb0 hb1 hb2 hb3 (by decide) (by decide) (by decide) (by decide)⟩
    · right; left
      exact ⟨hmk a c 1 2 4 4 2 3 0 0 ha0 ha1 ha2 ha3 (by decide) (by decide) (by decide) (by decide),
             hmk b c 4 4 1 2 0 0 2 3 hb0 hb1 hb2 hb3 (by decide) (by decide) (by decide) (by decide)⟩
    · right; right; left
      exact ⟨hmk a c 4 4 1 2 0 0 2 3 ha0 ha1 ha2 ha3 (by decide) (by decide) (by decide) (by decide),
             hmk b c 1 2 4 4 2 3 0 0 hb0 hb1 hb2 hb3 (by decide) (by decide) (by decide) (by decide)⟩
    · right; right; right
      exact ⟨hmk a c 4 4 4 4 0 0 0 0 ha0 ha1 ha2 ha3 (by decide) (by decide) (by decide) (by decide),
             hmk b c 1 2 1 2 2 3 2 3 hb0 hb1 hb2 hb3 (by decide) (by decide) (by decide) (by decide)⟩

/-! ## Section 6: Sharpness BREAK Witnesses -/

/-- BREAK 1: Explicit `S_3` pair `(1,1,4,3,3) + (2,2,4,1,1) = (3,3,3,4,4)` over `ZMod 5`,
    proving the unique collapsed `IsOrbit0244` case still survives `S_3` alone. -/
theorem break_0244_unique_P23_exists :
    IsS3Tuple 1 1 4 3 3 ∧ IsS3Tuple 2 2 4 1 1 ∧
    (1 : ZMod 5) + 2 = 3 ∧ (4 : ZMod 5) + 4 = 3 ∧ (3 : ZMod 5) + 1 = 4 := by
  decide

/-- BREAK 2: `![0, 3, 3, 4]` and `![3, 0, 3, 4]` both lie in `IsOrbit0334` and are
    orthogonal over `ZMod 5`, proving `IsOrbit0334` is self-orthogonal on disjoint edges
    (unlike `IsOrbit0244`). -/
theorem break_0334_self_orth_exists :
    let u : Fin 4 → ZMod 5 := ![0, 3, 3, 4]
    let v : Fin 4 → ZMod 5 := ![3, 0, 3, 4]
    IsOrbit0334 u ∧ IsOrbit0334 v ∧ (∑ k : Fin 4, u k * v k) = 0 := by
  decide

end KBL.PermDetZMod5OrbitCollapse
