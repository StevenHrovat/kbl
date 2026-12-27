import Mathlib

/-!
# PermDetZMod5NonPure — Full Refutation of the Non-Pure Orbit Regimes and
  Complete Closure of the Normalized `ZMod 5` Case for Row `74a155dd9008`

Row that needs it: `74a155dd9008` (open step after bricks `2nn`, `2np`, `2ns`).

## Verbose IM Frame (DMP / PDL)
- **COUNT:**
  - 1 self-contained `2nl`/`2nm`/`2nn`/`2no`/`2np` core foundation (`IsNormalizedZMod5`,
    `edgeW`, `edgeV`, `permProd`, `InVRem`, `IsOrbit0023`, `IsOrbit0244`, `IsOrbit0334`,
    `IsOrbit2233`, `PureRegime`, symmetries `reindexB`/`permVertsB`/`starGauge`,
    `edgeV_inVRem`, `vrem_orbit_classification`);
  - 1 unified reflected `K_4` pinned-triangle certificate (`checkPinned`, `checkPinned_sound`,
    `pinned_K4_sound`) with 11 small pure-kernel `decide` certificates (each ≤ 2235 checks,
    zero `native_decide`);
  - 1 complete `IsOrbit2233` refutation (`no_edge_2233`);
  - 1 five-zero-edge `K_4` refutation (`no_five_zero_K4`, strengthening `2nl`'s `no_all_neg_one_S4`);
  - 1 unified `(0,2,4,4)` / `(0,4,3,3)` complementary-triangle dichotomy
    (`lin_13_triangle_dichotomy`), Branch-B refutation (`no_branchB`), pure algebraic
    all-zero `(3,2,2,2)` forcing lemma (`all_zero_3222_forces_v0_eq_4`), and Branch-A
    refutation (`no_branchA`), yielding `no_edge_0244` and `no_edge_0334`;
  - 1 self-contained `2ns` pure-regime refutation (`pureRegime_false`) and main G1 theorem
    `normalized_false : IsNormalizedZMod5 B → False` (closing the normalized case of row
    `74a155dd9008`);
  - 2 sharpness BREAK witnesses (`break_K4_disjoint_2233_realized`,
    `break_K4_0334B_pinned_realized`).
- **WHY-LINKS:**
  - Directly closes the remaining non-pure orbit regimes (`IsOrbit2233`, `IsOrbit0244`,
    `IsOrbit0334`) for row `74a155dd9008` after bricks `2nl` (`PermDetZMod5DiagObs.lean`),
    `2nm` (`PermDetZMod5OrbitStruct.lean`), `2nn` (`PermDetZMod5OrbitCollapse.lean`),
    `2no` (`PermDetZMod5TriangleLaws.lean`), `2np` (`PermDetZMod5PureRegime.lean`), and
    `2ns` (`PermDetZMod5ZeroK4.lean`).
  - **Step 1 (`no_edge_2233`):** Any `IsOrbit2233` edge `{i, j}` reindexes to `![2,2,3,3]`
    and (by `2no`/`2nn`) pins its complementary triangle `{a, b, c}` to `edgeV a b = ![2,3,2,3]`,
    both 3-cycles `![3,4,3,4]`, and `(edgeV a c, edgeV b c)` in 4 exact pairs. In star gauge
    at `a`, the 3-cycles uniquely determine `B b c` and `B c b`, and the reflected `K_4`
    certificate rules out all 4 cases (`work ≤ 736` each).
  - **Step 2 (`no_five_zero_K4`):** `2nl`'s `no_neg_one_S4_pair` (16 × 16 pairs) uses only
    five zero edges of a `K_4` (two zero triangles sharing an edge), never the 6th edge.
  - **Step 3 (`no_branchB`):** Canonicalizing `IsOrbit0244` as `![0,2,4,4]` and `IsOrbit0334`
    as `![0,4,3,3]` gives BOTH orbits the identical linear equations `P_0 + 3 P_1 = -sign`
    and `P_2 + P_3 = 2 P_1` on `S_3({a, b, c})`, yielding two complementary-triangle branches:
    Branch A (`P_0 = (4,4,4,3,3), P_1 = (4,4,4,2,2)`) and Branch B (`P_0 = (2,2,4,1,1),
    P_1 = (3,3,4,1,1)` with one zero edge `{b, c}` and two edges in `{![3,4,0,3], ![3,4,3,0]}`).
    With `IsOrbit2233` excluded, the reflected `K_4` certificate on `{a, b, c, x}` proves
    every surviving extension `x` forces `edgeV b x = edgeV c x = 0`. Applying this to BOTH
    `x = i` and `x = j` produces five zero edges on `{b, c, i, j}`, contradicting `no_five_zero_K4`.
    Hence NO edge disjoint from an `IsOrbit0244 ∨ IsOrbit0334` edge can have any coordinate `4`.
  - **Step 4 (`no_branchA` → `no_edge_0244`, `no_edge_0334`):** In Branch A, all 3 edges of
    `{a, b, c}` lie in `{![0,0,0,0], ![0,0,2,3], ![0,0,3,2]}` with ≥ 1 zero edge. The 3
    canonical non-all-zero cases are killed directly by `checkPinned` (`work ≤ 2235` each).
    In the all-zero case (`c12 = c21 = ![3,2,2,2]`), a pure 10-line star-gauge linear-algebra
    calculation proves `edgeV B u x 0 = 4` for every `u ∈ {a, b, c}` and `x ∈ {i, j}`; thus
    `{a, i}` lies in `IsOrbit0244 ∨ IsOrbit0334` while its disjoint edge `{b, j}` has a
    coordinate `4`, contradicting Step 3!
  - **Step 5 (`normalized_false`):** Every edge lies in `InVRem` (`2nl`), and none lies in
    `IsOrbit2233`, `IsOrbit0244`, or `IsOrbit0334`, forcing `PureRegime B`, which contradicts
    `pureRegime_false` (`2ns`).
- **TICKS:** Pure algebraic `ZMod 5` ring/star-gauge reductions, small ≤ 625-case `ZMod 5`
  `decide` kernels, a 16×16 `rfl` kernel (`no_neg_one_S4_pair`), 11 reflected `Nat`-list
  `checkPinned` `decide` kernels (work 48–2235), and `2ns`'s 4 pure-cherry `checkCase`
  `decide` kernels; zero `sorry`, no `native_decide`, standard axioms only.
- **BREAK:**
  1. `break_K4_disjoint_2233_realized`: explicit `S_4`-normalized `4 × 4` family over `ZMod 5`
     with all edges in `InVRem` and two disjoint `IsOrbit2233` edges `![2,2,3,3]` and
     `![2,3,2,3]`, refuting the false candidate that `S_4` alone excludes disjoint `2233`
     edges (proving the `K_5` 3-cycle pinning in `no_edge_2233` is sharp).
  2. `break_K4_0334B_pinned_realized`: explicit `S_4`-normalized `4 × 4` family over `ZMod 5`
     with no `IsOrbit2233` edges extending a `0334`-Branch-B pinned triangle (`v01 = ![3,0,3,4]`,
     `v02 = ![3,3,0,4]`, `v12 = ![0,0,0,0]`, `c12 = ![1,3,4,1]`, `c21 = ![1,4,3,1]`), refuting
     the false candidate that a single 4th vertex kills Branch B (proving both vertices `i, j`
     and `no_five_zero_K4` are sharp).
- **GG (Parts & Relations):**
  - *Parts:* (P1) `IsNormalizedZMod5` symmetries, star gauge & `InVRem` orbit partition;
    (P2) unified reflected `K_4` pinned-triangle certificate (`checkPinned`, `pinned_K4_sound`);
    (P3) `no_edge_2233`; (P4) `no_five_zero_K4`; (P5) `lin_13_triangle_dichotomy` + `no_branchB`
    + `all_zero_3222_forces_v0_eq_4` + `no_branchA` → `no_edge_0244`, `no_edge_0334`;
    (P6) `2ns` `pureRegime_false` + `normalized_false` (G1); (P7) BREAK witnesses.
  - *Relations:* `P1 + P2 ⊢ P3`; `P1 ⊢ P4`; `P1 + P2 + P3 + P4 ⊢ no_branchB`;
    `P1 + P2 + P3 + no_branchB ⊢ no_branchA`; `no_branchB + no_branchA ⊢ no_edge_0244, no_edge_0334`;
    `P1 + P3 + P5 + pureRegime_false ⊢ normalized_false`; `P7` certifies sharpness of `P3` and `P5`.

Created with AI assistance (hunt/2026-12-27-1646).
-/

namespace KBL.PermDetZMod5NonPure

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

open Equiv Finset

set_option synthInstance.maxSize 1024

lemma fin4_eta (v : Fin 4 → ZMod 5) : v = ![v 0, v 1, v 2, v 3] := by
  funext k; fin_cases k <;> rfl

private lemma zmod5_mul_cube : ∀ x : ZMod 5, x ≠ 0 → x * x ^ 3 = 1 := by decide

private lemma zmod5_inv_eq_cube (x : ZMod 5) : x⁻¹ = x * x * x := by
  by_cases h0 : x = 0
  · subst h0; simp
  · have h1 : x * (x * x * x) = 1 := by revert x h0; decide
    exact (eq_inv_of_mul_eq_one_right h1).symm

/-! ## Section 1: Core Definitions, Symmetries, Star Gauge, Cycles, and `InVRem` -/

structure IsNormalizedZMod5 (B : Fin 4 → Fin 5 → Fin 5 → ZMod 5) : Prop where
  diag : ∀ k i, B k i i = 1
  nonzero : ∀ k i j, B k i j ≠ 0
  sum_eq : ∀ σ : Equiv.Perm (Fin 5),
    (∑ k : Fin 4, ∏ i : Fin 5, B k i (σ i)) = -(((Equiv.Perm.sign σ : ℤ)) : ZMod 5)

def edgeW (B : Fin 4 → Fin 5 → Fin 5 → ZMod 5) (i j : Fin 5) (k : Fin 4) : ZMod 5 :=
  B k i j * B k j i

def edgeV (B : Fin 4 → Fin 5 → Fin 5 → ZMod 5) (i j : Fin 5) (k : Fin 4) : ZMod 5 :=
  edgeW B i j k + 1

def permProd (B : Fin 4 → Fin 5 → Fin 5 → ZMod 5) (k : Fin 4) (σ : Equiv.Perm (Fin 5)) : ZMod 5 :=
  ∏ i : Fin 5, B k i (σ i)

abbrev InVRem (v : Fin 4 → ZMod 5) : Prop :=
  (∑ k, v k) = 0 ∧ (∀ k, v k ≠ 1) ∧
  ¬ ((Finset.univ.filter (fun k => v k = 2)).card = 3 ∧
     (Finset.univ.filter (fun k => v k = 4)).card = 1) ∧
  ¬ ((Finset.univ.filter (fun k => v k = 3)).card = 1 ∧
     (Finset.univ.filter (fun k => v k = 4)).card = 3)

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

abbrev IsOrbit2233 (v : Fin 4 → ZMod 5) : Prop :=
  (Finset.univ.filter (fun k => v k = 2)).card = 2 ∧
  (Finset.univ.filter (fun k => v k = 3)).card = 2

def PureRegime (B : Fin 4 → Fin 5 → Fin 5 → ZMod 5) : Prop :=
  ∀ i j : Fin 5, i ≠ j → edgeV B i j = 0 ∨ IsOrbit0023 (edgeV B i j)

def zeroEdgesAvoiding (B : Fin 4 → Fin 5 → Fin 5 → ZMod 5) (v : Fin 5) : ℕ :=
  ((Finset.univ : Finset (Fin 5 × Fin 5)).filter
    (fun p => p.1 < p.2 ∧ p.1 ≠ v ∧ p.2 ≠ v ∧ edgeV B p.1 p.2 = 0)).card

abbrev IsS3Tuple (t01 t02 t12 c1 c2 : ZMod 5) : Prop :=
  t01 ≠ 0 ∧ t02 ≠ 0 ∧ t12 ≠ 0 ∧ c1 ≠ 0 ∧ c2 ≠ 0 ∧ t01 * t02 * t12 = c1 * c2

abbrev IsTwoTermS3Pair (t01 t02 t12 c1 c2 u01 u02 u12 d1 d2 : ZMod 5) : Prop :=
  IsS3Tuple t01 t02 t12 c1 c2 ∧
  IsS3Tuple u01 u02 u12 d1 d2 ∧
  t01 + u01 = 3 ∧ t02 + u02 = 3 ∧ t12 + u12 = 3 ∧ c1 + d1 = 2 ∧ c2 + d2 = 2

abbrev IsMixed2233 (v : Fin 4 → ZMod 5) : Prop :=
  v = ![2, 3, 2, 3] ∨ v = ![2, 3, 3, 2] ∨ v = ![3, 2, 2, 3] ∨ v = ![3, 2, 3, 2]

lemma edgeW_comm (B : Fin 4 → Fin 5 → Fin 5 → ZMod 5) (i j : Fin 5) :
    edgeW B i j = edgeW B j i := by
  funext k; exact mul_comm _ _

lemma edgeV_comm (B : Fin 4 → Fin 5 → Fin 5 → ZMod 5) (i j : Fin 5) :
    edgeV B i j = edgeV B j i := by
  funext k; unfold edgeV; rw [edgeW_comm]

lemma edgeW_ne_zero {B} (hB : IsNormalizedZMod5 B) (i j : Fin 5) (k : Fin 4) :
    edgeW B i j k ≠ 0 :=
  mul_ne_zero (hB.nonzero k i j) (hB.nonzero k j i)

lemma edgeV_ne_one {B} (hB : IsNormalizedZMod5 B) (i j : Fin 5) (k : Fin 4) :
    edgeV B i j k ≠ 1 := by
  intro h
  have : edgeW B i j k = 0 := by
    have h' : edgeW B i j k + 1 = 0 + 1 := by simpa [edgeV] using h
    exact add_right_cancel h'
  exact edgeW_ne_zero hB i j k this

/-! ### Symmetries: `Fin 4` reindexing, `Fin 5` vertex permutation, and star gauge -/

def reindexB (B : Fin 4 → Fin 5 → Fin 5 → ZMod 5) (π : Equiv.Perm (Fin 4)) :
    Fin 4 → Fin 5 → Fin 5 → ZMod 5 :=
  fun k => B (π k)

lemma IsNormalizedZMod5.reindex {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5}
    (hB : IsNormalizedZMod5 B) (π : Equiv.Perm (Fin 4)) :
    IsNormalizedZMod5 (reindexB B π) where
  diag k i := hB.diag (π k) i
  nonzero k i j := hB.nonzero (π k) i j
  sum_eq σ := by
    dsimp only [reindexB]
    rw [Equiv.sum_comp π (fun k => ∏ i : Fin 5, B k i (σ i))]
    exact hB.sum_eq σ

lemma card_filter_comp_perm (v : Fin 4 → ZMod 5) (π : Equiv.Perm (Fin 4)) (a : ZMod 5) :
    (Finset.univ.filter (fun k : Fin 4 => v (π k) = a)).card =
    (Finset.univ.filter (fun k : Fin 4 => v k = a)).card := by
  refine Finset.card_bij (fun k _ => π k) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk
  · intro _ _ _ _ h; exact π.injective h
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨π.symm k, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]; exact hk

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

lemma PureRegime.reindex {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5}
    (hP : PureRegime B) (π : Equiv.Perm (Fin 4)) : PureRegime (reindexB B π) := by
  intro i j hij
  rcases hP i j hij with h | h
  · left; funext k; exact congrFun h (π k)
  · right; exact (IsOrbit0023.reindex_iff (edgeV B i j) π).mpr h

def permVertsB (B : Fin 4 → Fin 5 → Fin 5 → ZMod 5) (τ : Equiv.Perm (Fin 5)) :
    Fin 4 → Fin 5 → Fin 5 → ZMod 5 :=
  fun k i j => B k (τ i) (τ j)

lemma IsNormalizedZMod5.permVerts {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5}
    (hB : IsNormalizedZMod5 B) (τ : Equiv.Perm (Fin 5)) :
    IsNormalizedZMod5 (permVertsB B τ) where
  diag k i := hB.diag k (τ i)
  nonzero k i j := hB.nonzero k (τ i) (τ j)
  sum_eq σ := by
    dsimp only [permVertsB]
    have hprod : ∀ k : Fin 4,
        (∏ i : Fin 5, B k (τ i) (τ (σ i))) =
        ∏ x : Fin 5, B k x ((τ * σ * τ⁻¹) x) := by
      intro k
      rw [← Equiv.prod_comp τ (fun x => B k x ((τ * σ * τ⁻¹) x))]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [Equiv.Perm.mul_apply]
    simp_rw [hprod]
    rw [hB.sum_eq (τ * σ * τ⁻¹)]
    have hsign : Equiv.Perm.sign (τ * σ * τ⁻¹) = Equiv.Perm.sign σ := by
      rw [map_mul, map_mul, map_inv, mul_comm _ (Equiv.Perm.sign τ)⁻¹, ← mul_assoc,
        inv_mul_cancel, one_mul]
    rw [hsign]

lemma PureRegime.permVerts {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5}
    (hP : PureRegime B) (τ : Equiv.Perm (Fin 5)) : PureRegime (permVertsB B τ) := by
  intro i j hij; exact hP (τ i) (τ j) (fun h => hij (τ.injective h))

def starGauge (B : Fin 4 → Fin 5 → Fin 5 → ZMod 5) (k : Fin 4) (i j : Fin 5) : ZMod 5 :=
  B k 0 i * B k i j * B k 0 j ^ 3

theorem starGauge_row_zero {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    (k : Fin 4) (j : Fin 5) : starGauge B k 0 j = 1 := by
  unfold starGauge; rw [hB.diag k 0, one_mul]; exact zmod5_mul_cube _ (hB.nonzero k 0 j)

theorem starGauge_permProd {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    (k : Fin 4) (σ : Equiv.Perm (Fin 5)) : permProd (starGauge B) k σ = permProd B k σ := by
  unfold permProd starGauge
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Equiv.prod_comp σ (fun j => B k 0 j ^ 3)]
  have h : (∏ i : Fin 5, B k 0 i) * ∏ i : Fin 5, B k 0 i ^ 3 = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => zmod5_mul_cube _ (hB.nonzero k 0 i)
  calc (∏ i : Fin 5, B k 0 i) * (∏ i : Fin 5, B k i (σ i)) * ∏ i : Fin 5, B k 0 i ^ 3
      = ((∏ i : Fin 5, B k 0 i) * ∏ i : Fin 5, B k 0 i ^ 3) * ∏ i : Fin 5, B k i (σ i) := by ring
    _ = _ := by rw [h, one_mul]

theorem starGauge_isNormalized {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B) :
    IsNormalizedZMod5 (starGauge B) where
  diag k i := by
    unfold starGauge; rw [hB.diag k i, mul_one]; exact zmod5_mul_cube _ (hB.nonzero k 0 i)
  nonzero k i j := mul_ne_zero (mul_ne_zero (hB.nonzero k 0 i) (hB.nonzero k i j))
    (pow_ne_zero _ (hB.nonzero k 0 j))
  sum_eq σ := by
    have h : (∑ k : Fin 4, ∏ i : Fin 5, starGauge B k i (σ i)) =
        ∑ k : Fin 4, ∏ i : Fin 5, B k i (σ i) :=
      Finset.sum_congr rfl fun k _ => starGauge_permProd hB k σ
    rw [h]; exact hB.sum_eq σ

theorem starGauge_edgeW {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    (i j : Fin 5) (k : Fin 4) : edgeW (starGauge B) i j k = edgeW B i j k := by
  unfold edgeW starGauge
  calc B k 0 i * B k i j * B k 0 j ^ 3 * (B k 0 j * B k j i * B k 0 i ^ 3)
      = (B k 0 i * B k 0 i ^ 3) * (B k 0 j * B k 0 j ^ 3) * (B k i j * B k j i) := by ring
    _ = _ := by
      rw [zmod5_mul_cube _ (hB.nonzero k 0 i), zmod5_mul_cube _ (hB.nonzero k 0 j)]; ring

theorem starGauge_edgeV {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    (i j : Fin 5) : edgeV (starGauge B) i j = edgeV B i j := by
  funext k; unfold edgeV; rw [starGauge_edgeW hB]

theorem starGauge_pureRegime {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    (hP : PureRegime B) : PureRegime (starGauge B) := by
  intro i j hij; rw [starGauge_edgeV hB]; exact hP i j hij

theorem starGauge_col_zero {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    (k : Fin 4) (i : Fin 5) : starGauge B k i 0 = edgeW B 0 i k := by
  unfold starGauge edgeW; rw [hB.diag k 0]; ring

/-! ### Cycle identities and orthogonality -/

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
          by ring⟩

lemma permProd_swap {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    (k : Fin 4) {r s : Fin 5} (hrs : r ≠ s) :
    permProd B k (Equiv.swap r s) = edgeW B r s k := by
  unfold permProd edgeW
  have h1 : ∀ x : Fin 5, x ∉ ({r, s} : Finset (Fin 5)) → B k x (Equiv.swap r s x) = 1 := by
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
  have hσt : σ t = r := by simp [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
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

lemma sum_permProd_swap {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5}
    (hB : IsNormalizedZMod5 B) {r s : Fin 5} (hrs : r ≠ s) :
    ∑ k : Fin 4, edgeW B r s k = 1 := by
  have h := hB.sum_eq (Equiv.swap r s)
  rw [Equiv.Perm.sign_swap hrs] at h
  have hcongr : ∑ k : Fin 4, ∏ x : Fin 5, B k x (Equiv.swap r s x) =
      ∑ k : Fin 4, edgeW B r s k :=
    Finset.sum_congr rfl fun k _ => permProd_swap hB k hrs
  rw [hcongr] at h; simpa using h

lemma edgeV_dot_ones {B} (hB : IsNormalizedZMod5 B) {i j : Fin 5} (hij : i ≠ j) :
    (∑ k : Fin 4, edgeV B i j k) = 0 := by
  simp only [edgeV, Finset.sum_add_distrib, sum_permProd_swap hB hij, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_one]
  decide

lemma sum_permProd_cycle3 {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5}
    (hB : IsNormalizedZMod5 B) {r s t : Fin 5} (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    ∑ k : Fin 4, B k r s * B k s t * B k t r = 4 := by
  have h := hB.sum_eq (Equiv.swap r s * Equiv.swap s t)
  rw [map_mul, Equiv.Perm.sign_swap hrs, Equiv.Perm.sign_swap hst] at h
  have hcongr : ∑ k : Fin 4, ∏ x : Fin 5, B k x ((Equiv.swap r s * Equiv.swap s t) x) =
      ∑ k : Fin 4, B k r s * B k s t * B k t r :=
    Finset.sum_congr rfl fun k _ => permProd_cycle3 hB k hrs hrt hst
  rw [hcongr] at h
  have h4 : (-1 : ZMod 5) = 4 := by decide
  simpa [h4] using h

def cycle4 (a b c d : Fin 5) : Equiv.Perm (Fin 5) :=
  Equiv.swap a b * Equiv.swap b c * Equiv.swap c d

theorem permProd_cycle4 {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    (k : Fin 4) {a b c d : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    permProd B k (cycle4 a b c d) = B k a b * B k b c * B k c d * B k d a := by
  unfold permProd
  set σ := cycle4 a b c d
  have ha : σ a = b := by
    simp [σ, cycle4, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hab, hac, had]
  have hb : σ b = c := by
    simp [σ, cycle4, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hbc hbd,
      Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
  have hc : σ c = d := by
    simp [σ, cycle4, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hbd.symm hcd.symm,
      Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]
  have hd : σ d = a := by simp [σ, cycle4, Equiv.Perm.mul_apply]
  have h1 : ∀ x : Fin 5, x ∉ ({a, b, c, d} : Finset (Fin 5)) → B k x (σ x) = 1 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    obtain ⟨hxa, hxb, hxc, hxd⟩ := hx
    have hfix : σ x = x := by
      simp [σ, cycle4, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hxa, hxb, hxc, hxd]
    rw [hfix, hB.diag]
  rw [← Finset.prod_subset (Finset.subset_univ ({a, b, c, d} : Finset (Fin 5)))
        (fun x _ hx => h1 x hx)]
  have na : a ∉ ({b, c, d} : Finset (Fin 5)) := by simp [hab, hac, had]
  have nb : b ∉ ({c, d} : Finset (Fin 5)) := by simp [hbc, hbd]
  rw [Finset.prod_insert na, Finset.prod_insert nb, Finset.prod_pair hcd, ha, hb, hc, hd]
  ring

theorem sum_permProd_cycle4 {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    {a b c d : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∑ k : Fin 4, B k a b * B k b c * B k c d * B k d a = 1 := by
  have h := hB.sum_eq (cycle4 a b c d)
  have hs : Equiv.Perm.sign (cycle4 a b c d) = -1 := by
    simp [cycle4, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hbc, Equiv.Perm.sign_swap hcd]
  rw [hs] at h
  have hcongr : ∑ k : Fin 4, ∏ x : Fin 5, B k x (cycle4 a b c d x) =
      ∑ k : Fin 4, B k a b * B k b c * B k c d * B k d a :=
    Finset.sum_congr rfl fun k _ => permProd_cycle4 hB k hab hac had hbc hbd hcd
  rw [hcongr] at h; simpa using h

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
    · subst hxi; simp [Equiv.Perm.mul_apply, hτi, hB.diag]
    · by_cases hxj : x = j
      · subst hxj; simp [Equiv.Perm.mul_apply, hτj, hxi, hB.diag]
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
  rw [Finset.prod_pair hij]; simp [hij.symm]

lemma edgeV_dot_permProd_eq_zero {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5}
    (hB : IsNormalizedZMod5 B) {i j : Fin 5} (hij : i ≠ j)
    (τ : Equiv.Perm (Fin 5)) (hτi : τ i = i) (hτj : τ j = j) :
    ∑ k : Fin 4, edgeV B i j k * permProd B k τ = 0 := by
  have h1 : ∑ k : Fin 4, edgeV B i j k * permProd B k τ =
      (∑ k : Fin 4, edgeW B i j k * permProd B k τ) + ∑ k : Fin 4, permProd B k τ := by
    simp_rw [edgeV, add_mul, one_mul, Finset.sum_add_distrib]
  rw [h1]
  have h2 : ∑ k : Fin 4, edgeW B i j k * permProd B k τ =
      ∑ k : Fin 4, permProd B k (Equiv.swap i j * τ) :=
    Finset.sum_congr rfl fun k _ => (permProd_mul_disjoint_swap hB k hij τ hτi hτj).symm
  rw [h2]
  change (∑ k : Fin 4, ∏ x : Fin 5, B k x ((Equiv.swap i j * τ) x)) +
      (∑ k : Fin 4, ∏ x : Fin 5, B k x (τ x)) = 0
  rw [hB.sum_eq (Equiv.swap i j * τ), hB.sum_eq τ, map_mul, Equiv.Perm.sign_swap hij]
  push_cast; ring

theorem edgeV_orth_disjoint_edges {B} (hB : IsNormalizedZMod5 B)
    {i j a b : Fin 5} (hij : i ≠ j) (hab : a ≠ b)
    (hia : i ≠ a) (hib : i ≠ b) (hja : j ≠ a) (hjb : j ≠ b) :
    (∑ k : Fin 4, edgeV B i j k * edgeV B a b k) = 0 := by
  have hτ := edgeV_dot_permProd_eq_zero hB hij (Equiv.swap a b)
    (Equiv.swap_apply_of_ne_of_ne hia hib) (Equiv.swap_apply_of_ne_of_ne hja hjb)
  simp_rw [permProd_swap hB _ hab] at hτ
  calc (∑ k : Fin 4, edgeV B i j k * edgeV B a b k)
      = (∑ k : Fin 4, edgeV B i j k * edgeW B a b k) + ∑ k : Fin 4, edgeV B i j k := by
        simp only [edgeV, mul_add, mul_one, Finset.sum_add_distrib]
    _ = 0 + 0 := by rw [hτ, edgeV_dot_ones hB hij]
    _ = 0 := zero_add 0

/-! ### `2nl`/`2nm` `InVRem` proof and 5-orbit partition -/

private lemma exists_three_compl_disjoint {i j : Fin 5} (hij : i ≠ j) :
    ∃ a b c : Fin 5, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      a ≠ i ∧ a ≠ j ∧ b ≠ i ∧ b ≠ j ∧ c ≠ i ∧ c ≠ j := by
  revert i j hij; decide

private theorem no_one_term_S3 (M : Fin 5 → Fin 5 → ZMod 5)
    (hdiag : ∀ m, M m m = 1)
    {a b c : Fin 5} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hM : ∀ τ : Equiv.Perm (Fin 5),
      (∀ m, m ≠ a → m ≠ b → m ≠ c → τ m = m) →
      (∏ m : Fin 5, M m (τ m)) = (((Equiv.Perm.sign τ : ℤ)) : ZMod 5)) : False := by
  have hprod_swap : ∀ x y : Fin 5, x ≠ y → (x = a ∨ x = b ∨ x = c) → (y = a ∨ y = b ∨ y = c) →
      M x y * M y x = -1 := by
    intro x y hxy hx hy
    have hτ := hM (Equiv.swap x y) (by
      intro m hma hmb hmc
      have hmx : m ≠ x := by rcases hx with rfl | rfl | rfl <;> assumption
      have hmy : m ≠ y := by rcases hy with rfl | rfl | rfl <;> assumption
      exact Equiv.swap_apply_of_ne_of_ne hmx hmy)
    rw [Equiv.Perm.sign_swap hxy] at hτ
    have hp : (∏ m : Fin 5, M m (Equiv.swap x y m)) = M x y * M y x := by
      rw [← Finset.prod_subset (Finset.subset_univ ({x, y} : Finset (Fin 5)))]
      · rw [Finset.prod_pair hxy, Equiv.swap_apply_left, Equiv.swap_apply_right]
      · intro m _ hm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        rw [Equiv.swap_apply_of_ne_of_ne hm.1 hm.2, hdiag m]
    rw [hp] at hτ; simpa using hτ
  have hwab := hprod_swap a b hab (Or.inl rfl) (Or.inr (Or.inl rfl))
  have hwbc := hprod_swap b c hbc (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
  have hwac := hprod_swap a c hac (Or.inl rfl) (Or.inr (Or.inr rfl))
  let cyc1 : Equiv.Perm (Fin 5) := Equiv.swap a b * Equiv.swap b c
  have hcyc1_fix : ∀ m, m ≠ a → m ≠ b → m ≠ c → cyc1 m = m := fun m hma hmb hmc => by
    simp [cyc1, Equiv.swap_apply_of_ne_of_ne hmb hmc, Equiv.swap_apply_of_ne_of_ne hma hmb]
  have hc1 : M a b * M b c * M c a = 1 := by
    have h := hM cyc1 hcyc1_fix
    have hs : (((Equiv.Perm.sign cyc1 : ℤ)) : ZMod 5) = 1 := by
      simp [cyc1, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hbc]
    have hp : (∏ m : Fin 5, M m (cyc1 m)) = M a b * M b c * M c a := by
      rw [← Finset.prod_subset (Finset.subset_univ ({a, b, c} : Finset (Fin 5)))]
      · have ha_not : a ∉ ({b, c} : Finset (Fin 5)) := by simp [hab, hac]
        rw [Finset.prod_insert ha_not, Finset.prod_pair hbc]
        have hca : cyc1 a = b := by simp [cyc1, Equiv.swap_apply_of_ne_of_ne hab hac]
        have hcb : cyc1 b = c := by simp [cyc1, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
        have hcc : cyc1 c = a := by simp [cyc1]
        rw [hca, hcb, hcc, mul_assoc]
      · intro m _ hm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        rw [hcyc1_fix m hm.1 hm.2.1 hm.2.2, hdiag m]
    rw [hp, hs] at h; exact h
  let cyc2 : Equiv.Perm (Fin 5) := Equiv.swap a c * Equiv.swap c b
  have hcyc2_fix : ∀ m, m ≠ a → m ≠ b → m ≠ c → cyc2 m = m := fun m hma hmb hmc => by
    simp [cyc2, Equiv.swap_apply_of_ne_of_ne hmc hmb, Equiv.swap_apply_of_ne_of_ne hma hmc]
  have hc2 : M a c * M c b * M b a = 1 := by
    have h := hM cyc2 hcyc2_fix
    have hs : (((Equiv.Perm.sign cyc2 : ℤ)) : ZMod 5) = 1 := by
      simp [cyc2, Equiv.Perm.sign_swap hac, Equiv.Perm.sign_swap hbc.symm]
    have hp : (∏ m : Fin 5, M m (cyc2 m)) = M a c * M c b * M b a := by
      rw [← Finset.prod_subset (Finset.subset_univ ({a, b, c} : Finset (Fin 5)))]
      · have ha_not : a ∉ ({b, c} : Finset (Fin 5)) := by simp [hab, hac]
        rw [Finset.prod_insert ha_not, Finset.prod_pair hbc]
        have hca : cyc2 a = c := by simp [cyc2, Equiv.swap_apply_of_ne_of_ne hac hab]
        have hcb : cyc2 b = a := by simp [cyc2]
        have hcc : cyc2 c = b := by simp [cyc2, Equiv.swap_apply_of_ne_of_ne hab.symm hbc]
        rw [hca, hcb, hcc]; ring
      · intro m _ hm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        rw [hcyc2_fix m hm.1 hm.2.1 hm.2.2, hdiag m]
    rw [hp, hs] at h; exact h
  have hcontra : (-1 : ZMod 5) = 1 := by
    calc (-1 : ZMod 5) = (-1) * (-1) * (-1) := by decide
      _ = (M a b * M b a) * (M b c * M c b) * (M a c * M c a) := by rw [hwab, hwbc, hwac]
      _ = (M a b * M b c * M c a) * (M a c * M c b * M b a) := by ring
      _ = 1 * 1 := by rw [hc1, hc2]
      _ = 1 := one_mul 1
  exact absurd hcontra (by decide)

private lemma orbit_2224_coords_kernel : ∀ a b c d : ZMod 5,
    (Finset.univ.filter (fun k : Fin 4 => (![a, b, c, d] : Fin 4 → ZMod 5) k = 2)).card = 3 →
    (Finset.univ.filter (fun k : Fin 4 => (![a, b, c, d] : Fin 4 → ZMod 5) k = 4)).card = 1 →
    ∃ k0 : Fin 4, (![a, b, c, d] : Fin 4 → ZMod 5) k0 = 4 ∧
      ∀ k ≠ k0, (![a, b, c, d] : Fin 4 → ZMod 5) k = 2 := by decide

private lemma orbit_3444_coords_kernel : ∀ a b c d : ZMod 5,
    (Finset.univ.filter (fun k : Fin 4 => (![a, b, c, d] : Fin 4 → ZMod 5) k = 3)).card = 1 →
    (Finset.univ.filter (fun k : Fin 4 => (![a, b, c, d] : Fin 4 → ZMod 5) k = 4)).card = 3 →
    ∃ k0 : Fin 4, (![a, b, c, d] : Fin 4 → ZMod 5) k0 = 3 ∧
      ∀ k ≠ k0, (![a, b, c, d] : Fin 4 → ZMod 5) k = 4 := by decide

theorem edgeV_inVRem {B} (hB : IsNormalizedZMod5 B) {i j : Fin 5} (hij : i ≠ j) :
    InVRem (edgeV B i j) := by
  refine ⟨edgeV_dot_ones hB hij, edgeV_ne_one hB i j, ?_, ?_⟩
  · rintro ⟨h2, h4⟩
    have hex : ∃ k0 : Fin 4, edgeV B i j k0 = 4 ∧ ∀ k ≠ k0, edgeV B i j k = 2 := by
      rw [fin4_eta (edgeV B i j)] at h2 h4 ⊢
      exact orbit_2224_coords_kernel _ _ _ _ h2 h4
    obtain ⟨k0, hk0, hrest⟩ := hex
    obtain ⟨a, b, c, hab, hbc, hac, hai, haj, hbi, hbj, hci, hcj⟩ := exists_three_compl_disjoint hij
    apply no_one_term_S3 (B k0) (hB.diag k0) hab hbc hac
    intro τ hfix
    have horth := edgeV_dot_permProd_eq_zero hB hij τ
      (hfix i hai.symm hbi.symm hci.symm) (hfix j haj.symm hbj.symm hcj.symm)
    have hsum := hB.sum_eq τ
    let P : Fin 4 → ZMod 5 := fun k => permProd B k τ
    have hdecomp : (∑ k : Fin 4, edgeV B i j k * P k) = 2 * (∑ k : Fin 4, P k) + 2 * P k0 := by
      have hstep : ∀ k : Fin 4, edgeV B i j k * P k = 2 * P k + if k = k0 then 2 * P k0 else 0 := by
        intro k; by_cases hk : k = k0
        · subst hk; simp only [ite_true, hk0]; ring
        · simp only [hk, ite_false, hrest k hk, add_zero]
      simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    change (∑ k : Fin 4, edgeV B i j k * P k) = 0 at horth
    change (∑ k : Fin 4, P k) = -(((Equiv.Perm.sign τ : ℤ)) : ZMod 5) at hsum
    rw [hdecomp, hsum] at horth
    have h2eq : 2 * P k0 = 2 * (((Equiv.Perm.sign τ : ℤ)) : ZMod 5) := by
      linear_combination horth
    exact mul_left_cancel₀ (by decide : (2 : ZMod 5) ≠ 0) h2eq
  · rintro ⟨h3, h4⟩
    have hex : ∃ k0 : Fin 4, edgeV B i j k0 = 3 ∧ ∀ k ≠ k0, edgeV B i j k = 4 := by
      rw [fin4_eta (edgeV B i j)] at h3 h4 ⊢
      exact orbit_3444_coords_kernel _ _ _ _ h3 h4
    obtain ⟨k0, hk0, hrest⟩ := hex
    obtain ⟨a, b, c, hab, hbc, hac, hai, haj, hbi, hbj, hci, hcj⟩ := exists_three_compl_disjoint hij
    apply no_one_term_S3 (B k0) (hB.diag k0) hab hbc hac
    intro τ hfix
    have horth := edgeV_dot_permProd_eq_zero hB hij τ
      (hfix i hai.symm hbi.symm hci.symm) (hfix j haj.symm hbj.symm hcj.symm)
    have hsum := hB.sum_eq τ
    let P : Fin 4 → ZMod 5 := fun k => permProd B k τ
    have hdecomp : (∑ k : Fin 4, edgeV B i j k * P k) = 4 * (∑ k : Fin 4, P k) + 4 * P k0 := by
      have hstep : ∀ k : Fin 4, edgeV B i j k * P k = 4 * P k + if k = k0 then 4 * P k0 else 0 := by
        intro k; by_cases hk : k = k0
        · subst hk; simp only [ite_true, hk0]
          have h34 : (3 : ZMod 5) = 4 + 4 := by decide
          rw [h34, add_mul]
        · simp only [hk, ite_false, hrest k hk, add_zero]
      simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    change (∑ k : Fin 4, edgeV B i j k * P k) = 0 at horth
    change (∑ k : Fin 4, P k) = -(((Equiv.Perm.sign τ : ℤ)) : ZMod 5) at hsum
    rw [hdecomp, hsum] at horth
    have h4eq : 4 * P k0 = 4 * (((Equiv.Perm.sign τ : ℤ)) : ZMod 5) := by
      linear_combination horth
    exact mul_left_cancel₀ (by decide : (4 : ZMod 5) ≠ 0) h4eq

private lemma vrem_orbit_classification_kernel :
    ∀ v0 v1 v2 v3 : ZMod 5,
      let v : Fin 4 → ZMod 5 := ![v0, v1, v2, v3]
      InVRem v →
      v = 0 ∨ IsOrbit0023 v ∨ IsOrbit0244 v ∨ IsOrbit0334 v ∨ IsOrbit2233 v := by
  decide

theorem vrem_orbit_classification (v : Fin 4 → ZMod 5) (hv : InVRem v) :
    v = 0 ∨ IsOrbit0023 v ∨ IsOrbit0244 v ∨ IsOrbit0334 v ∨ IsOrbit2233 v := by
  rw [fin4_eta v] at hv ⊢
  exact vrem_orbit_classification_kernel (v 0) (v 1) (v 2) (v 3) hv

/-! ## Section 2: Unified Reflected `K_4` Pinned-Triangle Certificate -/

abbrev V4 := Nat × Nat × Nat × Nat

def toV4 (f : Fin 4 → ZMod 5) : V4 :=
  ((f 0).val, (f 1).val, (f 2).val, (f 3).val)

def sumV (v : V4) : Nat := (v.1 + v.2.1 + v.2.2.1 + v.2.2.2) % 5

def mulV (a b : V4) : V4 :=
  ((a.1 * b.1) % 5, (a.2.1 * b.2.1) % 5, (a.2.2.1 * b.2.2.1) % 5, (a.2.2.2 * b.2.2.2) % 5)

def invN (x : Nat) : Nat := (x * x * x) % 5

def invV (a : V4) : V4 := (invN a.1, invN a.2.1, invN a.2.2.1, invN a.2.2.2)

def dotV (a b : V4) : Nat := sumV (mulV a b)

def dot3V (a b c : V4) : Nat := sumV (mulV (mulV a b) c)

def wToV (w : V4) : V4 :=
  ((w.1 + 1) % 5, (w.2.1 + 1) % 5, (w.2.2.1 + 1) % 5, (w.2.2.2 + 1) % 5)

def nz1 : List Nat := [1, 2, 3, 4]

def allNZ4 : List V4 :=
  nz1.flatMap fun a => nz1.flatMap fun b => nz1.flatMap fun c => nz1.map fun d => (a, b, c, d)

def countVal (v : V4) (x : Nat) : Nat :=
  (if v.1 == x then 1 else 0) + (if v.2.1 == x then 1 else 0) +
  (if v.2.2.1 == x then 1 else 0) + (if v.2.2.2 == x then 1 else 0)

def isValidW (forbid2233 : Bool) (w : V4) : Bool :=
  let v := wToV w
  sumV v == 0 &&
  v.1 != 1 && v.2.1 != 1 && v.2.2.1 != 1 && v.2.2.2 != 1 &&
  !(countVal v 2 == 3 && countVal v 4 == 1) &&
  !(countVal v 3 == 1 && countVal v 4 == 3) &&
  (!forbid2233 || !(countVal v 2 == 2 && countVal v 3 == 2))

def allValidW (forbid2233 : Bool) : List V4 :=
  allNZ4.filter (isValidW forbid2233)

/-- Exhaustive pure-kernel check on a `K_4` `{0, 1, 2, 3}` in star gauge at `0`,
    given pinned edge weights `(w01, w02, w12)` and 3-cycle products `(c12, c21)` on `{0, 1, 2}`.
    Verifies that every valid extension satisfies `goalOk w03 w13 w23 = true`. -/
def checkPinned (w01 w02 w12 c12 c21 : V4) (forbid2233 : Bool)
    (goalOk : V4 → V4 → V4 → Bool) : Bool :=
  let b12 := mulV c12 (invV w02)
  let b21 := mulV c21 (invV w01)
  let v01 := wToV w01
  let v02 := wToV w02
  let v12 := wToV w12
  let b31s := allNZ4.filter fun b31 => dotV b31 w01 == 4 && dotV b31 c12 == 1
  let b32s := allNZ4.filter fun b32 => dotV b32 w02 == 4 && dotV b32 c21 == 1
  let w03s := (allValidW forbid2233).filter fun w03 => dotV (wToV w03) v12 == 0
  w03s.all fun w03 =>
    let b13s := allNZ4.filter fun b13 => dotV b13 w03 == 4 && dot3V b21 b13 w03 == 1
    let b23s := allNZ4.filter fun b23 => dotV b23 w03 == 4 && dot3V b12 b23 w03 == 1
    let sol1 := b13s.flatMap fun b13 =>
      b31s.filterMap fun b31 =>
        let w13 := mulV b13 b31
        if isValidW forbid2233 w13 && dotV (wToV w13) v02 == 0
        then some (b13, b31, w13) else none
    let sol2 := b23s.flatMap fun b23 =>
      b32s.filterMap fun b32 =>
        let w23 := mulV b23 b32
        if isValidW forbid2233 w23 && dotV (wToV w23) v01 == 0
        then some (b23, b32, w23) else none
    sol1.all fun p1 =>
      sol2.all fun p2 =>
        !(dot3V p1.1 p2.2.1 w02 == 1 &&
          dot3V p2.1 p1.2.1 w01 == 1 &&
          dot3V b12 p2.1 p1.2.1 == 4 &&
          dot3V p1.1 p2.2.1 b21 == 4) ||
        goalOk w03 p1.2.2 p2.2.2

lemma checkPinned_sound {w01 w02 w12 c12 c21 w03 b13 b31 b23 b32 : V4}
    {forbid2233 : Bool} {goalOk : V4 → V4 → V4 → Bool}
    (hcheck : checkPinned w01 w02 w12 c12 c21 forbid2233 goalOk = true)
    (hw03_mem : w03 ∈ allNZ4) (hw03_val : isValidW forbid2233 w03 = true)
    (hw03_orth : dotV (wToV w03) (wToV w12) = 0)
    (hb31_mem : b31 ∈ allNZ4) (hb31_w01 : dotV b31 w01 = 4) (hb31_c12 : dotV b31 c12 = 1)
    (hb32_mem : b32 ∈ allNZ4) (hb32_w02 : dotV b32 w02 = 4) (hb32_c21 : dotV b32 c21 = 1)
    (hb13_mem : b13 ∈ allNZ4) (hb13_w03 : dotV b13 w03 = 4)
    (hb13_4 : dot3V (mulV c21 (invV w01)) b13 w03 = 1)
    (hb23_mem : b23 ∈ allNZ4) (hb23_w03 : dotV b23 w03 = 4)
    (hb23_4 : dot3V (mulV c12 (invV w02)) b23 w03 = 1)
    (hw13_val : isValidW forbid2233 (mulV b13 b31) = true)
    (hw13_orth : dotV (wToV (mulV b13 b31)) (wToV w02) = 0)
    (hw23_val : isValidW forbid2233 (mulV b23 b32) = true)
    (hw23_orth : dotV (wToV (mulV b23 b32)) (wToV w01) = 0)
    (hc4_132 : dot3V b13 b32 w02 = 1)
    (hc4_231 : dot3V b23 b31 w01 = 1)
    (hc3_123 : dot3V (mulV c12 (invV w02)) b23 b31 = 4)
    (hc3_132 : dot3V b13 b32 (mulV c21 (invV w01)) = 4) :
    goalOk w03 (mulV b13 b31) (mulV b23 b32) = true := by
  unfold checkPinned at hcheck
  dsimp only at hcheck
  rw [List.all_eq_true] at hcheck
  have hw03_in : w03 ∈ (allValidW forbid2233).filter fun x => dotV (wToV x) (wToV w12) == 0 :=
    List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hw03_mem, hw03_val⟩, by simp [hw03_orth]⟩
  have h1 := hcheck w03 hw03_in
  rw [List.all_eq_true] at h1
  set p1 : V4 × V4 × V4 := (b13, b31, mulV b13 b31)
  set p2 : V4 × V4 × V4 := (b23, b32, mulV b23 b32)
  have hp1 : p1 ∈ (allNZ4.filter fun x => dotV x w03 == 4 && dot3V (mulV c21 (invV w01)) x w03 == 1).flatMap fun x =>
      (allNZ4.filter fun y => dotV y w01 == 4 && dotV y c12 == 1).filterMap fun y =>
        let w13 := mulV x y
        if isValidW forbid2233 w13 && dotV (wToV w13) (wToV w02) == 0 then some (x, y, w13) else none := by
    refine List.mem_flatMap.mpr ⟨b13, List.mem_filter.mpr ⟨hb13_mem, by simp [hb13_w03, hb13_4]⟩, ?_⟩
    refine List.mem_filterMap.mpr ⟨b31, List.mem_filter.mpr ⟨hb31_mem, by simp [hb31_w01, hb31_c12]⟩, ?_⟩
    simp [hw13_val, hw13_orth, p1]
  have hp2 : p2 ∈ (allNZ4.filter fun x => dotV x w03 == 4 && dot3V (mulV c12 (invV w02)) x w03 == 1).flatMap fun x =>
      (allNZ4.filter fun y => dotV y w02 == 4 && dotV y c21 == 1).filterMap fun y =>
        let w23 := mulV x y
        if isValidW forbid2233 w23 && dotV (wToV w23) (wToV w01) == 0 then some (x, y, w23) else none := by
    refine List.mem_flatMap.mpr ⟨b23, List.mem_filter.mpr ⟨hb23_mem, by simp [hb23_w03, hb23_4]⟩, ?_⟩
    refine List.mem_filterMap.mpr ⟨b32, List.mem_filter.mpr ⟨hb32_mem, by simp [hb32_w02, hb32_c21]⟩, ?_⟩
    simp [hw23_val, hw23_orth, p2]
  have h2 := h1 p1 hp1
  rw [List.all_eq_true] at h2
  have h3 := h2 p2 hp2
  simp [p1, p2, hc4_132, hc4_231, hc3_123, hc3_132] at h3
  exact h3

/-! ### `ZMod 5` to `V4` reflection bridge -/

private lemma mem_allNZ4_kernel : ∀ a b c d : ZMod 5,
    a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → (a.val, b.val, c.val, d.val) ∈ allNZ4 := by decide

private lemma sumV_toV4_kernel : ∀ a b c d : ZMod 5,
    sumV (a.val, b.val, c.val, d.val) = (a + b + c + d).val := by decide

private lemma mul_val_mod5 : ∀ a b : ZMod 5, (a.val * b.val) % 5 = (a * b).val := by decide

private lemma add1_val_mod5 : ∀ a : ZMod 5, (a.val + 1) % 5 = (a + 1).val := by decide

private lemma invN_val : ∀ a : ZMod 5, invN a.val = (a ^ 3).val := by decide

private lemma isValidW_kernel : ∀ (forbid2233 : Bool) (a b c d : ZMod 5),
    InVRem ![a + 1, b + 1, c + 1, d + 1] →
    (forbid2233 = true → ¬ IsOrbit2233 ![a + 1, b + 1, c + 1, d + 1]) →
    isValidW forbid2233 (a.val, b.val, c.val, d.val) = true := by decide

lemma toV4_mem_allNZ4 {f : Fin 4 → ZMod 5} (hnz : ∀ k, f k ≠ 0) : toV4 f ∈ allNZ4 :=
  mem_allNZ4_kernel (f 0) (f 1) (f 2) (f 3) (hnz 0) (hnz 1) (hnz 2) (hnz 3)

lemma sumV_toV4 (f : Fin 4 → ZMod 5) : sumV (toV4 f) = (∑ k : Fin 4, f k).val := by
  rw [Fin.sum_univ_four]; exact sumV_toV4_kernel (f 0) (f 1) (f 2) (f 3)

lemma mulV_toV4 (f g : Fin 4 → ZMod 5) :
    mulV (toV4 f) (toV4 g) = toV4 (fun k => f k * g k) := by
  simp [mulV, toV4, mul_val_mod5]

lemma invV_toV4 (f : Fin 4 → ZMod 5) :
    invV (toV4 f) = toV4 (fun k => f k ^ 3) := by
  simp [invV, toV4, invN_val]

lemma wToV_toV4_edgeW (B : Fin 4 → Fin 5 → Fin 5 → ZMod 5) (i j : Fin 5) :
    wToV (toV4 (edgeW B i j)) = toV4 (edgeV B i j) := by
  simp [wToV, toV4, edgeV, add1_val_mod5]

lemma dotV_toV4 (f g : Fin 4 → ZMod 5) :
    dotV (toV4 f) (toV4 g) = (∑ k : Fin 4, f k * g k).val := by
  unfold dotV; rw [mulV_toV4, sumV_toV4]

lemma dot3V_toV4 (f g h : Fin 4 → ZMod 5) :
    dot3V (toV4 f) (toV4 g) (toV4 h) = (∑ k : Fin 4, f k * g k * h k).val := by
  unfold dot3V; rw [mulV_toV4, mulV_toV4, sumV_toV4]

lemma isValidW_toV4_edgeW {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    (forbid2233 : Bool)
    (h2233 : forbid2233 = true → ∀ i j : Fin 5, i ≠ j → ¬ IsOrbit2233 (edgeV B i j))
    {i j : Fin 5} (hij : i ≠ j) :
    isValidW forbid2233 (toV4 (edgeW B i j)) = true := by
  have hr := edgeV_inVRem hB hij
  have heq : edgeV B i j = ![edgeW B i j 0 + 1, edgeW B i j 1 + 1,
      edgeW B i j 2 + 1, edgeW B i j 3 + 1] := by
    funext k; fin_cases k <;> rfl
  rw [heq] at hr
  exact isValidW_kernel forbid2233 _ _ _ _ hr (fun hf => by rw [← heq]; exact h2233 hf i j hij)

/-- Master bridge: given ANY normalized `B`, passing internally to `starGauge B`, if
    `checkPinned` returns `true` for the triangle `{0, 1, 2}`, then `goalOk` holds on
    `(edgeW B 0 3, edgeW B 1 3, edgeW B 2 3)`. -/
theorem pinned_K4_sound {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    (forbid2233 : Bool)
    (h2233 : forbid2233 = true → ∀ i j : Fin 5, i ≠ j → ¬ IsOrbit2233 (edgeV B i j))
    (goalOk : V4 → V4 → V4 → Bool)
    (hcheck : checkPinned
      (toV4 (edgeW B 0 1)) (toV4 (edgeW B 0 2)) (toV4 (edgeW B 1 2))
      (toV4 (fun k => B k 0 1 * B k 1 2 * B k 2 0))
      (toV4 (fun k => B k 0 2 * B k 2 1 * B k 1 0))
      forbid2233 goalOk = true) :
    goalOk (toV4 (edgeW B 0 3)) (toV4 (edgeW B 1 3)) (toV4 (edgeW B 2 3)) = true := by
  let S := starGauge B
  have hS : IsNormalizedZMod5 S := starGauge_isNormalized hB
  have hrow0 : ∀ k j, S k 0 j = 1 := starGauge_row_zero hB
  have hcol0 : ∀ k i, S k i 0 = edgeW S 0 i k := fun k i => by
    dsimp only [S]; rw [starGauge_col_zero hB, starGauge_edgeW hB]
  have hw_eq : ∀ i j, edgeW S i j = edgeW B i j := fun i j => funext (starGauge_edgeW hB i j)
  have hv_eq : ∀ i j, edgeV S i j = edgeV B i j := fun i j => starGauge_edgeV hB i j
  have hS2233 : forbid2233 = true → ∀ i j : Fin 5, i ≠ j → ¬ IsOrbit2233 (edgeV S i j) := by
    intro hf i j hij; rw [hv_eq]; exact h2233 hf i j hij
  have hc12_eq : (fun k => S k 0 1 * S k 1 2 * S k 2 0) = (fun k => B k 0 1 * B k 1 2 * B k 2 0) := by
    funext k
    rw [← permProd_cycle3 hS k (by decide) (by decide) (by decide),
        ← permProd_cycle3 hB k (by decide) (by decide) (by decide)]
    exact starGauge_permProd hB k _
  have hc21_eq : (fun k => S k 0 2 * S k 2 1 * S k 1 0) = (fun k => B k 0 2 * B k 2 1 * B k 1 0) := by
    funext k
    rw [← permProd_cycle3 hS k (by decide) (by decide) (by decide),
        ← permProd_cycle3 hB k (by decide) (by decide) (by decide)]
    exact starGauge_permProd hB k _
  rw [← hw_eq 0 1, ← hw_eq 0 2, ← hw_eq 1 2, ← hc12_eq, ← hc21_eq] at hcheck
  rw [← hw_eq 0 3, ← hw_eq 1 3, ← hw_eq 2 3]
  -- Algebraic equalities in star gauge S
  have hb12_eq : (fun k => (S k 0 1 * S k 1 2 * S k 2 0) * edgeW S 0 2 k ^ 3) = (fun k => S k 1 2) := by
    funext k; rw [hrow0 k 1, hcol0 k 2, one_mul]
    calc S k 1 2 * edgeW S 0 2 k * edgeW S 0 2 k ^ 3
        = S k 1 2 * (edgeW S 0 2 k * edgeW S 0 2 k ^ 3) := by ring
      _ = S k 1 2 := by rw [zmod5_mul_cube _ (edgeW_ne_zero hS 0 2 k), mul_one]
  have hb21_eq : (fun k => (S k 0 2 * S k 2 1 * S k 1 0) * edgeW S 0 1 k ^ 3) = (fun k => S k 2 1) := by
    funext k; rw [hrow0 k 2, hcol0 k 1, one_mul]
    calc S k 2 1 * edgeW S 0 1 k * edgeW S 0 1 k ^ 3
        = S k 2 1 * (edgeW S 0 1 k * edgeW S 0 1 k ^ 3) := by ring
      _ = S k 2 1 := by rw [zmod5_mul_cube _ (edgeW_ne_zero hS 0 1 k), mul_one]
  have hm12 : mulV (toV4 (fun k => S k 0 1 * S k 1 2 * S k 2 0)) (invV (toV4 (edgeW S 0 2))) =
      toV4 (fun k => S k 1 2) := by rw [invV_toV4, mulV_toV4, hb12_eq]
  have hm21 : mulV (toV4 (fun k => S k 0 2 * S k 2 1 * S k 1 0)) (invV (toV4 (edgeW S 0 1))) =
      toV4 (fun k => S k 2 1) := by rw [invV_toV4, mulV_toV4, hb21_eq]
  have hm13 : mulV (toV4 (fun k => S k 1 3)) (toV4 (fun k => S k 3 1)) = toV4 (edgeW S 1 3) := by
    rw [mulV_toV4]; rfl
  have hm23 : mulV (toV4 (fun k => S k 2 3)) (toV4 (fun k => S k 3 2)) = toV4 (edgeW S 2 3) := by
    rw [mulV_toV4]; rfl
  -- 3-cycles and 4-cycles in star gauge S
  have h3_031 : ∑ k : Fin 4, S k 3 1 * edgeW S 0 1 k = 4 := by
    have h := sum_permProd_cycle3 hS (r := 0) (s := 3) (t := 1) (by decide) (by decide) (by decide)
    rw [← h]; refine Finset.sum_congr rfl fun k _ => ?_; rw [hrow0 k 3, hcol0 k 1]; ring
  have h4_0312 : ∑ k : Fin 4, S k 3 1 * (S k 0 1 * S k 1 2 * S k 2 0) = 1 := by
    have h := sum_permProd_cycle4 hS (a := 0) (b := 3) (c := 1) (d := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [← h]; refine Finset.sum_congr rfl fun k _ => ?_; rw [hrow0 k 3, hrow0 k 1]; ring
  have h3_032 : ∑ k : Fin 4, S k 3 2 * edgeW S 0 2 k = 4 := by
    have h := sum_permProd_cycle3 hS (r := 0) (s := 3) (t := 2) (by decide) (by decide) (by decide)
    rw [← h]; refine Finset.sum_congr rfl fun k _ => ?_; rw [hrow0 k 3, hcol0 k 2]; ring
  have h4_0321 : ∑ k : Fin 4, S k 3 2 * (S k 0 2 * S k 2 1 * S k 1 0) = 1 := by
    have h := sum_permProd_cycle4 hS (a := 0) (b := 3) (c := 2) (d := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [← h]; refine Finset.sum_congr rfl fun k _ => ?_; rw [hrow0 k 3, hrow0 k 2]; ring
  have h3_013 : ∑ k : Fin 4, S k 1 3 * edgeW S 0 3 k = 4 := by
    have h := sum_permProd_cycle3 hS (r := 0) (s := 1) (t := 3) (by decide) (by decide) (by decide)
    rw [← h]; refine Finset.sum_congr rfl fun k _ => ?_; rw [hrow0 k 1, hcol0 k 3]; ring
  have h4_0213 : ∑ k : Fin 4, S k 2 1 * S k 1 3 * edgeW S 0 3 k = 1 := by
    have h := sum_permProd_cycle4 hS (a := 0) (b := 2) (c := 1) (d := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [← h]; refine Finset.sum_congr rfl fun k _ => ?_; rw [hrow0 k 2, hcol0 k 3]; ring
  have h3_023 : ∑ k : Fin 4, S k 2 3 * edgeW S 0 3 k = 4 := by
    have h := sum_permProd_cycle3 hS (r := 0) (s := 2) (t := 3) (by decide) (by decide) (by decide)
    rw [← h]; refine Finset.sum_congr rfl fun k _ => ?_; rw [hrow0 k 2, hcol0 k 3]; ring
  have h4_0123 : ∑ k : Fin 4, S k 1 2 * S k 2 3 * edgeW S 0 3 k = 1 := by
    have h := sum_permProd_cycle4 hS (a := 0) (b := 1) (c := 2) (d := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [← h]; refine Finset.sum_congr rfl fun k _ => ?_; rw [hrow0 k 1, hcol0 k 3]; ring
  have h4_0132 : ∑ k : Fin 4, S k 1 3 * S k 3 2 * edgeW S 0 2 k = 1 := by
    have h := sum_permProd_cycle4 hS (a := 0) (b := 1) (c := 3) (d := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [← h]; refine Finset.sum_congr rfl fun k _ => ?_; rw [hrow0 k 1, hcol0 k 2]; ring
  have h4_0231 : ∑ k : Fin 4, S k 2 3 * S k 3 1 * edgeW S 0 1 k = 1 := by
    have h := sum_permProd_cycle4 hS (a := 0) (b := 2) (c := 3) (d := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [← h]; refine Finset.sum_congr rfl fun k _ => ?_; rw [hrow0 k 2, hcol0 k 1]; ring
  have h3_123 : ∑ k : Fin 4, S k 1 2 * S k 2 3 * S k 3 1 = 4 :=
    sum_permProd_cycle3 hS (r := 1) (s := 2) (t := 3) (by decide) (by decide) (by decide)
  have h3_132 : ∑ k : Fin 4, S k 1 3 * S k 3 2 * S k 2 1 = 4 :=
    sum_permProd_cycle3 hS (r := 1) (s := 3) (t := 2) (by decide) (by decide) (by decide)
  -- Apply checkPinned_sound
  have hres := checkPinned_sound hcheck
    (toV4_mem_allNZ4 (edgeW_ne_zero hS 0 3))
    (isValidW_toV4_edgeW hS forbid2233 hS2233 (by decide))
    (by rw [wToV_toV4_edgeW, wToV_toV4_edgeW, dotV_toV4,
            edgeV_orth_disjoint_edges hS (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; rfl)
    (toV4_mem_allNZ4 (fun k => hS.nonzero k 3 1))
    (by rw [dotV_toV4, h3_031]; rfl)
    (by rw [dotV_toV4, h4_0312]; rfl)
    (toV4_mem_allNZ4 (fun k => hS.nonzero k 3 2))
    (by rw [dotV_toV4, h3_032]; rfl)
    (by rw [dotV_toV4, h4_0321]; rfl)
    (toV4_mem_allNZ4 (fun k => hS.nonzero k 1 3))
    (by rw [dotV_toV4, h3_013]; rfl)
    (by rw [hm21, dot3V_toV4, h4_0213]; rfl)
    (toV4_mem_allNZ4 (fun k => hS.nonzero k 2 3))
    (by rw [dotV_toV4, h3_023]; rfl)
    (by rw [hm12, dot3V_toV4, h4_0123]; rfl)
    (by rw [hm13]; exact isValidW_toV4_edgeW hS forbid2233 hS2233 (by decide))
    (by rw [hm13, wToV_toV4_edgeW, wToV_toV4_edgeW, dotV_toV4,
            edgeV_orth_disjoint_edges hS (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; rfl)
    (by rw [hm23]; exact isValidW_toV4_edgeW hS forbid2233 hS2233 (by decide))
    (by rw [hm23, wToV_toV4_edgeW, wToV_toV4_edgeW, dotV_toV4,
            edgeV_orth_disjoint_edges hS (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; rfl)
    (by rw [dot3V_toV4, h4_0132]; rfl)
    (by rw [dot3V_toV4, h4_0231]; rfl)
    (by rw [hm12, dot3V_toV4, h3_123]; rfl)
    (by rw [hm21, dot3V_toV4, h3_132]; rfl)
  rwa [hm13, hm23] at hres

/-! ## Section 3: Step 1 — Complete Exclusion of `IsOrbit2233` (`no_edge_2233`) -/

private theorem checkPinned_2233_1 :
    checkPinned (1, 2, 1, 2) (1, 2, 1, 2) (4, 4, 4, 4) (3, 4, 3, 4) (3, 4, 3, 4) false
      (fun _ _ _ => false) = true := by decide

private theorem checkPinned_2233_2 :
    checkPinned (1, 2, 1, 2) (1, 2, 4, 4) (4, 4, 1, 2) (3, 4, 3, 4) (3, 4, 3, 4) false
      (fun _ _ _ => false) = true := by decide

private theorem checkPinned_2233_3 :
    checkPinned (1, 2, 1, 2) (4, 4, 1, 2) (1, 2, 4, 4) (3, 4, 3, 4) (3, 4, 3, 4) false
      (fun _ _ _ => false) = true := by decide

private theorem checkPinned_2233_4 :
    checkPinned (1, 2, 1, 2) (4, 4, 4, 4) (1, 2, 1, 2) (3, 4, 3, 4) (3, 4, 3, 4) false
      (fun _ _ _ => false) = true := by decide

private lemma half_pair_2233_kernel :
    ∀ a0 a1 a2 c0 : ZMod 5,
      a0 ≠ 0 → a1 ≠ 0 → a2 ≠ 0 → c0 ≠ 0 →
      IsS3Tuple (3 - a0) (3 - a1) (3 - a2) (2 - c0) (2 - (a0 * a1 * a2) * c0 ^ 3) →
      (a0 = 4 ∧ ((a1 = 1 ∧ a2 = 1) ∨ (a1 = 2 ∧ a2 = 2))) ∨
      (a1 = 4 ∧ ((a0 = 1 ∧ a2 = 1) ∨ (a0 = 2 ∧ a2 = 2))) ∨
      (a2 = 4 ∧ ((a0 = 1 ∧ a1 = 1) ∨ (a0 = 2 ∧ a1 = 2))) := by
  decide

private lemma half_pair_2233_classify {a0 a1 a2 c0 c1 b0 b1 b2 d0 d1 : ZMod 5}
    (ha : IsS3Tuple a0 a1 a2 c0 c1) (hb : IsS3Tuple b0 b1 b2 d0 d1)
    (h0 : a0 + b0 = 3) (h1 : a1 + b1 = 3) (h2 : a2 + b2 = 3)
    (hc0 : c0 + d0 = 2) (hc1 : c1 + d1 = 2) :
    (a0 = 4 ∧ b0 = 4 ∧ ((a1 = 1 ∧ b1 = 2 ∧ a2 = 1 ∧ b2 = 2) ∨ (a1 = 2 ∧ b1 = 1 ∧ a2 = 2 ∧ b2 = 1))) ∨
    (a1 = 4 ∧ b1 = 4 ∧ ((a0 = 1 ∧ b0 = 2 ∧ a2 = 1 ∧ b2 = 2) ∨ (a0 = 2 ∧ b0 = 1 ∧ a2 = 2 ∧ b2 = 1))) ∨
    (a2 = 4 ∧ b2 = 4 ∧ ((a0 = 1 ∧ b0 = 2 ∧ a1 = 1 ∧ b1 = 2) ∨ (a0 = 2 ∧ b0 = 1 ∧ a1 = 2 ∧ b1 = 1))) := by
  have hc1_eq : c1 = (a0 * a1 * a2) * c0 ^ 3 := by
    calc c1 = c1 * (c0 * c0 ^ 3) := by rw [zmod5_mul_cube c0 ha.2.2.2.1, mul_one]
      _ = (c0 * c1) * c0 ^ 3 := by ring
      _ = (a0 * a1 * a2) * c0 ^ 3 := by rw [← ha.2.2.2.2.2]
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

private lemma two_term_S3_pin_kernel :
    ∀ t02 t12 c1 : ZMod 5,
      let c2 : ZMod 5 := t02 * t12 * c1 ^ 3
      IsS3Tuple 1 t02 t12 c1 c2 →
      IsS3Tuple 2 (3 - t02) (3 - t12) (2 - c1) (2 - c2) →
      c1 = 3 ∧ c2 = 3 ∧
      ((t02 = 1 ∧ t12 = 4) ∨ (t02 = 4 ∧ t12 = 1)) := by
  decide

private lemma two_term_S3_pin_of_first_edge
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
    calc c2 = (c1 * c1 ^ 3) * c2 := by rw [zmod5_mul_cube c1 ht.2.2.2.1, one_mul]
      _ = (c1 * c2) * c1 ^ 3 := by ring
      _ = (1 * t02 * t12) * c1 ^ 3 := by rw [← ht.2.2.2.2.2]
      _ = t02 * t12 * c1 ^ 3 := by ring
  subst hu02 hu12 hd1_eq hd2_eq
  have hker := two_term_S3_pin_kernel t02 t12 c1 (by rwa [← hc2_eq]) (by rwa [← hc2_eq])
  rw [← hc2_eq] at hker
  rcases hker with ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · refine ⟨rfl, rfl, by decide, by decide, Or.inl ⟨rfl, by decide, rfl, by decide⟩⟩
  · refine ⟨rfl, rfl, by decide, by decide, Or.inr ⟨rfl, by decide, rfl, by decide⟩⟩

private lemma orbit_2233_pair_sums {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    {i j : Fin 5} (hij : i ≠ j) (hv : edgeV B i j = ![2, 2, 3, 3])
    {τ : Equiv.Perm (Fin 5)} (hτi : τ i = i) (hτj : τ j = j) :
    permProd B 0 τ + permProd B 1 τ = 2 * (((Equiv.Perm.sign τ : ℤ)) : ZMod 5) ∧
    permProd B 2 τ + permProd B 3 τ = 2 * (((Equiv.Perm.sign τ : ℤ)) : ZMod 5) := by
  have hsum : permProd B 0 τ + permProd B 1 τ + permProd B 2 τ + permProd B 3 τ =
      -(((Equiv.Perm.sign τ : ℤ)) : ZMod 5) := by
    have h := hB.sum_eq τ; simpa [permProd, Fin.sum_univ_four, add_assoc] using h
  have horth : 2 * permProd B 0 τ + 2 * permProd B 1 τ +
      3 * permProd B 2 τ + 3 * permProd B 3 τ = 0 := by
    have h := edgeV_dot_permProd_eq_zero hB hij τ hτi hτj
    rw [hv] at h; simpa [Fin.sum_univ_four, add_assoc] using h
  have h5 : (5 : ZMod 5) = 0 := by decide
  have h23 : permProd B 2 τ + permProd B 3 τ = 2 * (((Equiv.Perm.sign τ : ℤ)) : ZMod 5) := by
    linear_combination horth - 2 * hsum
  have h01 : permProd B 0 τ + permProd B 1 τ = 2 * (((Equiv.Perm.sign τ : ℤ)) : ZMod 5) := by
    linear_combination hsum - h23 - (((Equiv.Perm.sign τ : ℤ)) : ZMod 5) * h5
  exact ⟨h01, h23⟩

private lemma exists_perm_2233_kernel : ∀ v0 v1 v2 v3 : ZMod 5,
    IsOrbit2233 ![v0, v1, v2, v3] →
    ∃ π : Equiv.Perm (Fin 4), (fun k => (![v0, v1, v2, v3] : Fin 4 → ZMod 5) (π k)) = ![2, 2, 3, 3] := by
  decide

private lemma exists_perm_fin5_pair {i j : Fin 5} (hij : i ≠ j) :
    ∃ τ : Equiv.Perm (Fin 5), τ 3 = i ∧ τ 4 = j := by
  let τ1 : Equiv.Perm (Fin 5) := Equiv.swap 3 i
  let j' : Fin 5 := τ1.symm j
  have hj'3 : j' ≠ 3 := fun h => hij (by have := congrArg τ1 h; simp [j', τ1] at this; exact this.symm)
  let τ2 : Equiv.Perm (Fin 5) := τ1 * Equiv.swap 4 j'
  refine ⟨τ2, ?_, ?_⟩
  · simp [τ2, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 5) ≠ 4) hj'3.symm, τ1]
  · simp [τ2, Equiv.Perm.mul_apply, j']

/-- If `edgeV B 3 4 = ![2, 2, 3, 3]` and `edgeV B 0 1 = ![2, 3, 2, 3]`, then `False`. -/
private lemma no_2233_34_and_2323_01 {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5}
    (hB : IsNormalizedZMod5 B)
    (h34 : edgeV B 3 4 = ![2, 2, 3, 3]) (h01 : edgeV B 0 1 = ![2, 3, 2, 3]) : False := by
  have hsw : ∀ {r s : Fin 5}, (3 : Fin 5) ≠ r → (3 : Fin 5) ≠ s → (4 : Fin 5) ≠ r → (4 : Fin 5) ≠ s →
      Equiv.swap r s 3 = 3 ∧ Equiv.swap r s 4 = 4 := fun h1 h2 h3 h4 =>
    ⟨Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4⟩
  have hc3 : ∀ {r s t : Fin 5},
      (3 : Fin 5) ≠ r → (3 : Fin 5) ≠ s → (3 : Fin 5) ≠ t →
      (4 : Fin 5) ≠ r → (4 : Fin 5) ≠ s → (4 : Fin 5) ≠ t →
      (Equiv.swap r s * Equiv.swap s t) 3 = 3 ∧ (Equiv.swap r s * Equiv.swap s t) 4 = 4 := by
    intro r s t h1 h2 h3 h4 h5 h6; constructor <;> simp [Equiv.Perm.mul_apply, *]
  have hs02 := orbit_2233_pair_sums hB (by decide) h34
    (hsw (r := 0) (s := 2) (by decide) (by decide) (by decide) (by decide)).1
    (hsw (r := 0) (s := 2) (by decide) (by decide) (by decide) (by decide)).2
  have hs12 := orbit_2233_pair_sums hB (by decide) h34
    (hsw (r := 1) (s := 2) (by decide) (by decide) (by decide) (by decide)).1
    (hsw (r := 1) (s := 2) (by decide) (by decide) (by decide) (by decide)).2
  have hsc1 := orbit_2233_pair_sums hB (by decide) h34
    (hc3 (r := 0) (s := 1) (t := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
    (hc3 (r := 0) (s := 1) (t := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have hsc2 := orbit_2233_pair_sums hB (by decide) h34
    (hc3 (r := 0) (s := 2) (t := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
    (hc3 (r := 0) (s := 2) (t := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  simp only [permProd_swap hB _ (by decide : (0 : Fin 5) ≠ 2),
             permProd_swap hB _ (by decide : (1 : Fin 5) ≠ 2),
             permProd_cycle3 hB _ (by decide : (0 : Fin 5) ≠ 1) (by decide : (0 : Fin 5) ≠ 2) (by decide : (1 : Fin 5) ≠ 2),
             permProd_cycle3 hB _ (by decide : (0 : Fin 5) ≠ 2) (by decide : (0 : Fin 5) ≠ 1) (by decide : (2 : Fin 5) ≠ 1),
             Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 2),
             Equiv.Perm.sign_swap (by decide : (1 : Fin 5) ≠ 2),
             Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 1),
             Equiv.Perm.sign_swap (by decide : (2 : Fin 5) ≠ 1), map_mul] at hs02 hs12 hsc1 hsc2
  have h2neg : (2 : ZMod 5) * (-1) = 3 := by decide
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
             mul_neg, neg_neg, mul_one, h2neg] at hs02 hs12 hsc1 hsc2
  have hw01_0 : edgeW B 0 1 0 = 1 := by have h := congrFun h01 0; simp [edgeV] at h; linear_combination h
  have hw01_1 : edgeW B 0 1 1 = 2 := by have h := congrFun h01 1; simp [edgeV] at h; linear_combination h
  have hw01_2 : edgeW B 0 1 2 = 1 := by have h := congrFun h01 2; simp [edgeV] at h; linear_combination h
  have hw01_3 : edgeW B 0 1 3 = 2 := by have h := congrFun h01 3; simp [edgeV] at h; linear_combination h
  have hp01 : IsTwoTermS3Pair 1 (edgeW B 0 2 0) (edgeW B 1 2 0)
      (B 0 0 1 * B 0 1 2 * B 0 2 0) (B 0 0 2 * B 0 2 1 * B 0 1 0)
      2 (edgeW B 0 2 1) (edgeW B 1 2 1)
      (B 1 0 1 * B 1 1 2 * B 1 2 0) (B 1 0 2 * B 1 2 1 * B 1 1 0) :=
    ⟨by have h := isS3Tuple_of_normalized hB 0 0 1 2; change IsS3Tuple (edgeW B 0 1 0) _ _ _ _ at h; rwa [hw01_0] at h,
     by have h := isS3Tuple_of_normalized hB 1 0 1 2; change IsS3Tuple (edgeW B 0 1 1) _ _ _ _ at h; rwa [hw01_1] at h,
     by decide, hs02.1, hs12.1, hsc1.1, hsc2.1⟩
  have hp23 : IsTwoTermS3Pair 1 (edgeW B 0 2 2) (edgeW B 1 2 2)
      (B 2 0 1 * B 2 1 2 * B 2 2 0) (B 2 0 2 * B 2 2 1 * B 2 1 0)
      2 (edgeW B 0 2 3) (edgeW B 1 2 3)
      (B 3 0 1 * B 3 1 2 * B 3 2 0) (B 3 0 2 * B 3 2 1 * B 3 1 0) :=
    ⟨by have h := isS3Tuple_of_normalized hB 2 0 1 2; change IsS3Tuple (edgeW B 0 1 2) _ _ _ _ at h; rwa [hw01_2] at h,
     by have h := isS3Tuple_of_normalized hB 3 0 1 2; change IsS3Tuple (edgeW B 0 1 3) _ _ _ _ at h; rwa [hw01_3] at h,
     by decide, hs02.2, hs12.2, hsc1.2, hsc2.2⟩
  obtain ⟨hc0_1, hc0_2, hc1_1, hc1_2, he01⟩ := two_term_S3_pin_of_first_edge _ _ _ _ _ _ _ _ hp01
  obtain ⟨hc2_1, hc2_2, hc3_1, hc3_2, he23⟩ := two_term_S3_pin_of_first_edge _ _ _ _ _ _ _ _ hp23
  have ht_w01 : toV4 (edgeW B 0 1) = (1, 2, 1, 2) := by
    dsimp only [toV4]; rw [hw01_0, hw01_1, hw01_2, hw01_3]; decide
  have ht_c12 : toV4 (fun k => B k 0 1 * B k 1 2 * B k 2 0) = (3, 4, 3, 4) := by
    dsimp only [toV4]; rw [hc0_1, hc1_1, hc2_1, hc3_1]; decide
  have ht_c21 : toV4 (fun k => B k 0 2 * B k 2 1 * B k 1 0) = (3, 4, 3, 4) := by
    dsimp only [toV4]; rw [hc0_2, hc1_2, hc2_2, hc3_2]; decide
  have run : checkPinned (toV4 (edgeW B 0 1)) (toV4 (edgeW B 0 2)) (toV4 (edgeW B 1 2))
      (toV4 (fun k => B k 0 1 * B k 1 2 * B k 2 0))
      (toV4 (fun k => B k 0 2 * B k 2 1 * B k 1 0)) false (fun _ _ _ => false) = true → False := by
    intro hck
    have h := pinned_K4_sound hB false (by intro hf; cases hf) (fun _ _ _ => false) hck
    cases h
  rcases he01 with ⟨ha0, ha1, hb0, hb1⟩ | ⟨ha0, ha1, hb0, hb1⟩ <;>
  rcases he23 with ⟨ha2, ha3, hb2, hb3⟩ | ⟨ha2, ha3, hb2, hb3⟩
  · apply run; rw [ht_w01, ht_c12, ht_c21]
    have h1 : toV4 (edgeW B 0 2) = (1, 2, 1, 2) := by unfold toV4; rw [ha0, ha1, ha2, ha3]; decide
    have h2 : toV4 (edgeW B 1 2) = (4, 4, 4, 4) := by unfold toV4; rw [hb0, hb1, hb2, hb3]; decide
    rw [h1, h2]; exact checkPinned_2233_1
  · apply run; rw [ht_w01, ht_c12, ht_c21]
    have h1 : toV4 (edgeW B 0 2) = (1, 2, 4, 4) := by unfold toV4; rw [ha0, ha1, ha2, ha3]; decide
    have h2 : toV4 (edgeW B 1 2) = (4, 4, 1, 2) := by unfold toV4; rw [hb0, hb1, hb2, hb3]; decide
    rw [h1, h2]; exact checkPinned_2233_2
  · apply run; rw [ht_w01, ht_c12, ht_c21]
    have h1 : toV4 (edgeW B 0 2) = (4, 4, 1, 2) := by unfold toV4; rw [ha0, ha1, ha2, ha3]; decide
    have h2 : toV4 (edgeW B 1 2) = (1, 2, 4, 4) := by unfold toV4; rw [hb0, hb1, hb2, hb3]; decide
    rw [h1, h2]; exact checkPinned_2233_3
  · apply run; rw [ht_w01, ht_c12, ht_c21]
    have h1 : toV4 (edgeW B 0 2) = (4, 4, 4, 4) := by unfold toV4; rw [ha0, ha1, ha2, ha3]; decide
    have h2 : toV4 (edgeW B 1 2) = (1, 2, 1, 2) := by unfold toV4; rw [hb0, hb1, hb2, hb3]; decide
    rw [h1, h2]; exact checkPinned_2233_4

private lemma exists_perm_mixed2233 : ∀ v : Fin 4 → ZMod 5, IsMixed2233 v →
    ∃ π : Equiv.Perm (Fin 4),
      (fun k => (![2, 2, 3, 3] : Fin 4 → ZMod 5) (π k)) = ![2, 2, 3, 3] ∧
      (fun k => v (π k)) = ![2, 3, 2, 3] := by
  intro v hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact ⟨Equiv.refl _, rfl, rfl⟩
  · exact ⟨Equiv.swap 2 3, by funext k; fin_cases k <;> decide, by funext k; fin_cases k <;> decide⟩
  · exact ⟨Equiv.swap 0 1, by funext k; fin_cases k <;> decide, by funext k; fin_cases k <;> decide⟩
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 2 3,
      by funext k; fin_cases k <;> decide, by funext k; fin_cases k <;> decide⟩

/-- **Step 1 (`no_edge_2233`):** No edge of a normalized `ZMod 5` family lies in `IsOrbit2233`. -/
theorem no_edge_2233 {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    {i j : Fin 5} (hij : i ≠ j) : ¬ IsOrbit2233 (edgeV B i j) := by
  intro horb
  obtain ⟨τ, hτ3, hτ4⟩ := exists_perm_fin5_pair hij
  let B1 := permVertsB B τ
  have hB1 : IsNormalizedZMod5 B1 := hB.permVerts τ
  have horb1 : IsOrbit2233 (edgeV B1 3 4) := by
    change IsOrbit2233 (edgeV B (τ 3) (τ 4)); rw [hτ3, hτ4]; exact horb
  obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin 4), (fun k => edgeV B1 3 4 (π k)) = ![2, 2, 3, 3] := by
    rw [fin4_eta (edgeV B1 3 4)] at horb1 ⊢
    exact exists_perm_2233_kernel _ _ _ _ horb1
  let B2 := reindexB B1 π
  have hB2 : IsNormalizedZMod5 B2 := hB1.reindex π
  have h34 : edgeV B2 3 4 = ![2, 2, 3, 3] := hπ
  -- Use half_pair_2233_classify on {0, 1, 2} to get at least one IsMixed2233 edge in {0, 1, 2}
  have hsw : ∀ {r s : Fin 5}, (3 : Fin 5) ≠ r → (3 : Fin 5) ≠ s → (4 : Fin 5) ≠ r → (4 : Fin 5) ≠ s →
      Equiv.swap r s 3 = 3 ∧ Equiv.swap r s 4 = 4 := fun h1 h2 h3 h4 =>
    ⟨Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4⟩
  have hc3 : ∀ {r s t : Fin 5},
      (3 : Fin 5) ≠ r → (3 : Fin 5) ≠ s → (3 : Fin 5) ≠ t →
      (4 : Fin 5) ≠ r → (4 : Fin 5) ≠ s → (4 : Fin 5) ≠ t →
      (Equiv.swap r s * Equiv.swap s t) 3 = 3 ∧ (Equiv.swap r s * Equiv.swap s t) 4 = 4 := by
    intro r s t h1 h2 h3 h4 h5 h6; constructor <;> simp [Equiv.Perm.mul_apply, *]
  have hs01 := orbit_2233_pair_sums hB2 (by decide) h34
    (hsw (r := 0) (s := 1) (by decide) (by decide) (by decide) (by decide)).1
    (hsw (r := 0) (s := 1) (by decide) (by decide) (by decide) (by decide)).2
  have hs02 := orbit_2233_pair_sums hB2 (by decide) h34
    (hsw (r := 0) (s := 2) (by decide) (by decide) (by decide) (by decide)).1
    (hsw (r := 0) (s := 2) (by decide) (by decide) (by decide) (by decide)).2
  have hs12 := orbit_2233_pair_sums hB2 (by decide) h34
    (hsw (r := 1) (s := 2) (by decide) (by decide) (by decide) (by decide)).1
    (hsw (r := 1) (s := 2) (by decide) (by decide) (by decide) (by decide)).2
  have hsc1 := orbit_2233_pair_sums hB2 (by decide) h34
    (hc3 (r := 0) (s := 1) (t := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
    (hc3 (r := 0) (s := 1) (t := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have hsc2 := orbit_2233_pair_sums hB2 (by decide) h34
    (hc3 (r := 0) (s := 2) (t := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
    (hc3 (r := 0) (s := 2) (t := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
  simp only [permProd_swap hB2 _ (by decide : (0 : Fin 5) ≠ 1),
             permProd_swap hB2 _ (by decide : (0 : Fin 5) ≠ 2),
             permProd_swap hB2 _ (by decide : (1 : Fin 5) ≠ 2),
             permProd_cycle3 hB2 _ (by decide : (0 : Fin 5) ≠ 1) (by decide : (0 : Fin 5) ≠ 2) (by decide : (1 : Fin 5) ≠ 2),
             permProd_cycle3 hB2 _ (by decide : (0 : Fin 5) ≠ 2) (by decide : (0 : Fin 5) ≠ 1) (by decide : (2 : Fin 5) ≠ 1),
             Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 1),
             Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 2),
             Equiv.Perm.sign_swap (by decide : (1 : Fin 5) ≠ 2),
             Equiv.Perm.sign_swap (by decide : (2 : Fin 5) ≠ 1), map_mul] at hs01 hs02 hs12 hsc1 hsc2
  have h2neg : (2 : ZMod 5) * (-1) = 3 := by decide
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
             mul_neg, neg_neg, mul_one, h2neg] at hs01 hs02 hs12 hsc1 hsc2
  have h01 := half_pair_2233_classify (isS3Tuple_of_normalized hB2 0 0 1 2)
    (isS3Tuple_of_normalized hB2 1 0 1 2) hs01.1 hs02.1 hs12.1 hsc1.1 hsc2.1
  have h23 := half_pair_2233_classify (isS3Tuple_of_normalized hB2 2 0 1 2)
    (isS3Tuple_of_normalized hB2 3 0 1 2) hs01.2 hs02.2 hs12.2 hsc1.2 hsc2.2
  have mk_m : ∀ (r s : Fin 5),
      ((edgeW B2 r s 0 = 1 ∧ edgeW B2 r s 1 = 2) ∨ (edgeW B2 r s 0 = 2 ∧ edgeW B2 r s 1 = 1)) →
      ((edgeW B2 r s 2 = 1 ∧ edgeW B2 r s 3 = 2) ∨ (edgeW B2 r s 2 = 2 ∧ edgeW B2 r s 3 = 1)) →
      IsMixed2233 (edgeV B2 r s) := by
    intro r s h1 h2
    rcases h1 with ⟨a0, a1⟩ | ⟨a0, a1⟩ <;> rcases h2 with ⟨a2, a3⟩ | ⟨a2, a3⟩
    · left; funext k; fin_cases k <;> simp [edgeV, a0, a1, a2, a3] <;> decide
    · right; left; funext k; fin_cases k <;> simp [edgeV, a0, a1, a2, a3] <;> decide
    · right; right; left; funext k; fin_cases k <;> simp [edgeV, a0, a1, a2, a3] <;> decide
    · right; right; right; funext k; fin_cases k <;> simp [edgeV, a0, a1, a2, a3] <;> decide
  have hmix : IsMixed2233 (edgeV B2 0 1) ∨ IsMixed2233 (edgeV B2 0 2) ∨ IsMixed2233 (edgeV B2 1 2) := by
    rcases h01 with ⟨_, _, r1⟩ | ⟨_, _, r1⟩ | ⟨_, _, r1⟩ <;>
    rcases h23 with ⟨_, _, r2⟩ | ⟨_, _, r2⟩ | ⟨_, _, r2⟩
    · exact Or.inr (Or.inl (mk_m 0 2 (r1.imp (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1⟩))
                                     (r2.imp (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1⟩))))
    · exact Or.inr (Or.inr (mk_m 1 2 (r1.imp (fun h => h.2.2) (fun h => h.2.2))
                                     (r2.imp (fun h => h.2.2) (fun h => h.2.2))))
    · exact Or.inr (Or.inl (mk_m 0 2 (r1.imp (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1⟩))
                                     (r2.imp (fun h => h.2.2) (fun h => h.2.2))))
    · exact Or.inr (Or.inr (mk_m 1 2 (r1.imp (fun h => h.2.2) (fun h => h.2.2))
                                     (r2.imp (fun h => h.2.2) (fun h => h.2.2))))
    · exact Or.inl (mk_m 0 1 (r1.imp (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1⟩))
                             (r2.imp (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1⟩)))
    · exact Or.inl (mk_m 0 1 (r1.imp (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1⟩))
                             (r2.imp (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1⟩)))
    · exact Or.inr (Or.inl (mk_m 0 2 (r1.imp (fun h => h.2.2) (fun h => h.2.2))
                                     (r2.imp (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1⟩))))
    · exact Or.inl (mk_m 0 1 (r1.imp (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1⟩))
                             (r2.imp (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1⟩)))
    · exact Or.inl (mk_m 0 1 (r1.imp (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1⟩))
                             (r2.imp (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1⟩)))
  have finish : ∀ (τ' : Equiv.Perm (Fin 5)), τ' 3 = 3 → τ' 4 = 4 →
      IsMixed2233 (edgeV (permVertsB B2 τ') 0 1) → False := by
    intro τ' h3 h4 hm
    let B3 := permVertsB B2 τ'
    have hB3 : IsNormalizedZMod5 B3 := hB2.permVerts τ'
    have h34' : edgeV B3 3 4 = ![2, 2, 3, 3] := by
      change edgeV B2 (τ' 3) (τ' 4) = _; rw [h3, h4]; exact h34
    obtain ⟨π', hπ'34, hπ'01⟩ := exists_perm_mixed2233 (edgeV B3 0 1) hm
    exact no_2233_34_and_2323_01 (hB3.reindex π')
      (by funext k; change edgeV B3 3 4 (π' k) = _; rw [h34']; exact congrFun hπ'34 k) hπ'01
  rcases hmix with hm01 | hm02 | hm12
  · exact finish (Equiv.refl _) rfl rfl hm01
  · exact finish (Equiv.swap 1 2) (by decide) (by decide)
      (by change IsMixed2233 (edgeV B2 0 2); exact hm02)
  · exact finish (Equiv.swap 0 2) (by decide) (by decide)
      (by change IsMixed2233 (edgeV B2 2 1); rw [edgeV_comm]; exact hm12)

/-! ## Section 4: Step 2 — Five-Zero-Edge `K_4` Exclusion (`no_five_zero_K4`) -/

private def goodNegOneList : List (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) :=
  [(1, 3, 3, 4), (1, 3, 4, 3), (1, 4, 3, 3), (2, 3, 3, 3), (3, 1, 3, 4), (3, 1, 4, 3),
   (3, 2, 3, 3), (3, 3, 1, 4), (3, 3, 2, 3), (3, 3, 3, 2), (3, 3, 4, 1), (3, 4, 1, 3),
   (3, 4, 3, 1), (4, 1, 3, 3), (4, 3, 1, 3), (4, 3, 3, 1)]

private lemma mem_goodNegOneList :
    ∀ a b c d : ZMod 5,
      a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
      a + b + c + d = 1 →
      a * a * a + b * b * b + c * c * c + d * d * d = 4 →
      (a, b, c, d) ∈ goodNegOneList := by
  decide

private def badPairCheck (p q : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) : Bool :=
  !(decide (p.1 * q.1 + p.2.1 * q.2.1 + p.2.2.1 * q.2.2.1 + p.2.2.2 * q.2.2.2 = 4) &&
    decide ((p.1 * p.1 * p.1) * (q.1 * q.1 * q.1) +
            (p.2.1 * p.2.1 * p.2.1) * (q.2.1 * q.2.1 * q.2.1) +
            (p.2.2.1 * p.2.2.1 * p.2.2.1) * (q.2.2.1 * q.2.2.1 * q.2.2.1) +
            (p.2.2.2 * p.2.2.2 * p.2.2.2) * (q.2.2.2 * q.2.2.2 * q.2.2.2) = 4))

private lemma all_goodNegOne_pairs_bad :
    (goodNegOneList.all fun p => goodNegOneList.all fun q => badPairCheck p q) = true := by
  rfl

private lemma no_neg_one_S4_pair (x z : Fin 4 → ZMod 5)
    (hx0 : ∀ k, x k ≠ 0) (hx1 : (∑ k : Fin 4, x k) = 1) (hx2 : (∑ k : Fin 4, (x k)⁻¹) = 4)
    (hz0 : ∀ k, z k ≠ 0) (hz1 : (∑ k : Fin 4, z k) = 1) (hz2 : (∑ k : Fin 4, (z k)⁻¹) = 4)
    (hxz : (∑ k : Fin 4, x k * z k) = 4)
    (hxz_inv : (∑ k : Fin 4, (x k)⁻¹ * (z k)⁻¹) = 4) : False := by
  rw [Fin.sum_univ_four] at hx1 hx2 hz1 hz2 hxz hxz_inv
  simp only [zmod5_inv_eq_cube] at hx2 hz2 hxz_inv
  have hpx := mem_goodNegOneList (x 0) (x 1) (x 2) (x 3) (hx0 0) (hx0 1) (hx0 2) (hx0 3) hx1 hx2
  have hpz := mem_goodNegOneList (z 0) (z 1) (z 2) (z 3) (hz0 0) (hz0 1) (hz0 2) (hz0 3) hz1 hz2
  have hall := List.all_eq_true.mp all_goodNegOne_pairs_bad _ hpx
  have hbad := List.all_eq_true.mp hall _ hpz
  simp [badPairCheck, hxz, hxz_inv] at hbad

/-- **Step 2 (`no_five_zero_K4`):** Strengthening of `2nl`'s `no_all_neg_one_S4`:
    even FIVE zero edges on `{0, 1, 2, 3}` — `(0,1), (0,2), (0,3), (1,2), (2,3)`
    (two zero triangles sharing edge `(0, 2)`, regardless of `(1, 3)`) — are impossible. -/
theorem no_five_zero_K4 {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    (h01 : edgeV B 0 1 = 0) (h02 : edgeV B 0 2 = 0) (h03 : edgeV B 0 3 = 0)
    (h12 : edgeV B 1 2 = 0) (h23 : edgeV B 2 3 = 0) : False := by
  have to_neg1 : ∀ {i j : Fin 5}, edgeV B i j = 0 → ∀ k, B k j i = -(B k i j)⁻¹ := by
    intro i j h k
    have hk : B k i j * B k j i = -1 := by
      have h0 : B k i j * B k j i + 1 = 0 := congrFun h k
      linear_combination h0
    calc B k j i = (B k i j)⁻¹ * (B k i j * B k j i) := by
          rw [← mul_assoc, inv_mul_cancel₀ (hB.nonzero k i j), one_mul]
      _ = -(B k i j)⁻¹ := by rw [hk]; ring
  have h10 := to_neg1 h01
  have h20 := to_neg1 h02
  have h30 := to_neg1 h03
  have h21 := to_neg1 h12
  have h32 := to_neg1 h23
  let x : Fin 4 → ZMod 5 := fun k => B k 0 1 * B k 1 2 * (B k 0 2)⁻¹
  let z : Fin 4 → ZMod 5 := fun k => B k 0 2 * B k 2 3 * (B k 0 3)⁻¹
  have hx1 : ∑ k : Fin 4, x k = 1 := by
    have h := sum_permProd_cycle3 hB (r := 0) (s := 1) (t := 2) (by decide) (by decide) (by decide)
    have h' : ∑ k : Fin 4, -(x k) = 4 := by
      rw [← h]; refine Finset.sum_congr rfl fun k _ => ?_; dsimp only [x]; rw [h20 k]; ring
    rw [Finset.sum_neg_distrib] at h'
    have hneg : -(1 : ZMod 5) = 4 := by decide
    exact neg_inj.mp (h'.trans hneg.symm)
  have hx2 : ∑ k : Fin 4, (x k)⁻¹ = 4 := by
    have h := sum_permProd_cycle3 hB (r := 0) (s := 2) (t := 1) (by decide) (by decide) (by decide)
    rw [← h]; refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [x]; rw [h10 k, h21 k]; simp only [mul_inv, inv_inv]; ring
  have hz1 : ∑ k : Fin 4, z k = 1 := by
    have h := sum_permProd_cycle3 hB (r := 0) (s := 2) (t := 3) (by decide) (by decide) (by decide)
    have h' : ∑ k : Fin 4, -(z k) = 4 := by
      rw [← h]; refine Finset.sum_congr rfl fun k _ => ?_; dsimp only [z]; rw [h30 k]; ring
    rw [Finset.sum_neg_distrib] at h'
    have hneg : -(1 : ZMod 5) = 4 := by decide
    exact neg_inj.mp (h'.trans hneg.symm)
  have hz2 : ∑ k : Fin 4, (z k)⁻¹ = 4 := by
    have h := sum_permProd_cycle3 hB (r := 0) (s := 3) (t := 2) (by decide) (by decide) (by decide)
    rw [← h]; refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [z]; rw [h20 k, h32 k]; simp only [mul_inv, inv_inv]; ring
  have hxz : ∑ k : Fin 4, x k * z k = 4 := by
    have h := sum_permProd_cycle4 hB (a := 0) (b := 1) (c := 2) (d := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h' : ∑ k : Fin 4, -(x k * z k) = 1 := by
      rw [← h]; refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [x, z]; rw [h30 k]
      have h02n := hB.nonzero k 0 2
      calc -(B k 0 1 * B k 1 2 * (B k 0 2)⁻¹ * (B k 0 2 * B k 2 3 * (B k 0 3)⁻¹))
          = -(B k 0 1 * B k 1 2 * ((B k 0 2)⁻¹ * B k 0 2) * B k 2 3 * (B k 0 3)⁻¹) := by ring
        _ = B k 0 1 * B k 1 2 * B k 2 3 * -(B k 0 3)⁻¹ := by rw [inv_mul_cancel₀ h02n]; ring
    rw [Finset.sum_neg_distrib] at h'
    have hneg : -(4 : ZMod 5) = 1 := by decide
    exact neg_inj.mp (h'.trans hneg.symm)
  have hxz_inv : ∑ k : Fin 4, (x k)⁻¹ * (z k)⁻¹ = 4 := by
    have h := sum_permProd_cycle4 hB (a := 0) (b := 3) (c := 2) (d := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h' : ∑ k : Fin 4, -((x k)⁻¹ * (z k)⁻¹) = 1 := by
      rw [← h]; refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [x, z]; rw [h10 k, h21 k, h32 k]
      simp only [mul_inv, inv_inv]
      have h02n := hB.nonzero k 0 2
      calc -((B k 0 1)⁻¹ * (B k 1 2)⁻¹ * B k 0 2 * ((B k 0 2)⁻¹ * (B k 2 3)⁻¹ * B k 0 3))
          = -(B k 0 3 * (B k 0 1)⁻¹ * (B k 1 2)⁻¹ * (B k 0 2 * (B k 0 2)⁻¹) * (B k 2 3)⁻¹) := by ring
        _ = B k 0 3 * -(B k 2 3)⁻¹ * -(B k 1 2)⁻¹ * -(B k 0 1)⁻¹ := by rw [mul_inv_cancel₀ h02n]; ring
    rw [Finset.sum_neg_distrib] at h'
    have hneg : -(4 : ZMod 5) = 1 := by decide
    exact neg_inj.mp (h'.trans hneg.symm)
  exact no_neg_one_S4_pair x z
    (fun k => mul_ne_zero (mul_ne_zero (hB.nonzero k 0 1) (hB.nonzero k 1 2)) (inv_ne_zero (hB.nonzero k 0 2)))
    hx1 hx2
    (fun k => mul_ne_zero (mul_ne_zero (hB.nonzero k 0 2) (hB.nonzero k 2 3)) (inv_ne_zero (hB.nonzero k 0 3)))
    hz1 hz2 hxz hxz_inv

/-! ## Section 5: Unified `(0, 2, 4, 4)` / `(0, 4, 3, 3)` Dichotomy & Step 3 (`no_branchB`) -/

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

private lemma s3_sum_33344_has_four_four {a0 a1 a2 c0 c1 b0 b1 b2 d0 d1 : ZMod 5}
    (ha : IsS3Tuple a0 a1 a2 c0 c1) (hb : IsS3Tuple b0 b1 b2 d0 d1)
    (h0 : a0 + b0 = 3) (h1 : a1 + b1 = 3) (h2 : a2 + b2 = 3)
    (hc0 : c0 + d0 = 4) (hc1 : c1 + d1 = 4) :
    ((a0 = 4 ∧ b0 = 4) ∨ (a1 = 4 ∧ b1 = 4) ∨ (a2 = 4 ∧ b2 = 4)) ∧
    ((a0 = 4 ∧ b0 = 4) ∨ (a0 = 1 ∧ b0 = 2) ∨ (a0 = 2 ∧ b0 = 1)) ∧
    ((a1 = 4 ∧ b1 = 4) ∨ (a1 = 1 ∧ b1 = 2) ∨ (a1 = 2 ∧ b1 = 1)) ∧
    ((a2 = 4 ∧ b2 = 4) ∨ (a2 = 1 ∧ b2 = 2) ∨ (a2 = 2 ∧ b2 = 1)) := by
  have hc1_eq : c1 = (a0 * a1 * a2) * c0 ^ 3 := by
    calc c1 = c1 * (c0 * c0 ^ 3) := by rw [zmod5_mul_cube c0 ha.2.2.2.1, mul_one]
      _ = (c0 * c1) * c0 ^ 3 := by ring
      _ = (a0 * a1 * a2) * c0 ^ 3 := by rw [← ha.2.2.2.2.2]
  have hb0 : b0 = 3 - a0 := eq_sub_of_add_eq' h0
  have hb1 : b1 = 3 - a1 := eq_sub_of_add_eq' h1
  have hb2 : b2 = 3 - a2 := eq_sub_of_add_eq' h2
  have hd0 : d0 = 4 - c0 := eq_sub_of_add_eq' hc0
  have hd1 : d1 = 4 - c1 := eq_sub_of_add_eq' hc1
  subst hb0 hb1 hb2 hd0 hd1 hc1_eq
  exact s3_sum_33344_kernel a0 a1 a2 c0 ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 hb

private lemma s3_sum_11322_kernel :
    ∀ a0 a1 a2 c0 : ZMod 5,
      (a0 = 2 ∨ a0 = 4) → (a1 = 2 ∨ a1 = 4) → a2 ≠ 0 → c0 ≠ 0 →
      IsS3Tuple (1 - a0) (1 - a1) (3 - a2) (2 - c0) (2 - (a0 * a1 * a2) * c0 ^ 3) →
      (a2 = 4 ∧ (3 - a2 : ZMod 5) = 4) := by
  decide

private lemma s3_sum_11322_rigidity {a0 a1 a2 c0 c1 b0 b1 b2 d0 d1 : ZMod 5}
    (ha : IsS3Tuple a0 a1 a2 c0 c1) (hb : IsS3Tuple b0 b1 b2 d0 d1)
    (h0 : a0 + b0 = 1) (h1 : a1 + b1 = 1) (h2 : a2 + b2 = 3)
    (hc0 : c0 + d0 = 2) (hc1 : c1 + d1 = 2)
    (ha0 : a0 = 2 ∨ a0 = 4) (ha1 : a1 = 2 ∨ a1 = 4) :
    a2 = 4 ∧ b2 = 4 := by
  have hc1_eq : c1 = (a0 * a1 * a2) * c0 ^ 3 := by
    calc c1 = c1 * (c0 * c0 ^ 3) := by rw [zmod5_mul_cube c0 ha.2.2.2.1, mul_one]
      _ = (c0 * c1) * c0 ^ 3 := by ring
      _ = (a0 * a1 * a2) * c0 ^ 3 := by rw [← ha.2.2.2.2.2]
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
      (w2 = 2 ∧ w3 = 4) ∨ (w2 = 4 ∧ w3 = 2) := by decide

private lemma inVRem_w0_eq_3_forces :
    ∀ w2 w3 : ZMod 5, w2 ≠ 0 → w3 ≠ 0 → w2 + w3 = 2 →
      InVRem ![3 + 1, 1 + 1, w2 + 1, w3 + 1] →
      (w2 = 3 ∧ w3 = 4) ∨ (w2 = 4 ∧ w3 = 3) := by decide

private lemma zmod5_prod_222_impossible :
    ∀ u0 v0 u1 v1 : ZMod 5,
      u0 ≠ 0 → v0 ≠ 0 → u1 ≠ 0 → v1 ≠ 0 →
      u0 + v0 = 2 → u1 + v1 = 4 → (u0 * v0) * (u1 * v1) ≠ 2 := by decide

private lemma zmod5_prod_223_impossible :
    ∀ u0 v0 u1 v1 : ZMod 5,
      u0 ≠ 0 → v0 ≠ 0 → u1 ≠ 0 → v1 ≠ 0 →
      u0 + v0 = 2 → u1 + v1 = 3 → (u0 * v0) * (u1 * v1) ≠ 3 := by decide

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

/-- Predicate for Branch A on triangle `{0, 1, 2}`:
    `P_0 = (4,4,4,3,3)`, `P_1 = (4,4,4,2,2)`, `P_2 + P_3 = (3,3,3,4,4)` with ≥ 1 zero edge. -/
def IsBranchA (B : Fin 4 → Fin 5 → Fin 5 → ZMod 5) : Prop :=
  let inA (v : Fin 4 → ZMod 5) : Prop :=
    v = ![0, 0, 0, 0] ∨ v = ![0, 0, 2, 3] ∨ v = ![0, 0, 3, 2]
  (edgeV B 0 1 = ![0, 0, 0, 0] ∨ edgeV B 0 2 = ![0, 0, 0, 0] ∨ edgeV B 1 2 = ![0, 0, 0, 0]) ∧
  inA (edgeV B 0 1) ∧ inA (edgeV B 0 2) ∧ inA (edgeV B 1 2) ∧
  B 0 0 1 * B 0 1 2 * B 0 2 0 = 3 ∧ B 0 0 2 * B 0 2 1 * B 0 1 0 = 3 ∧
  B 1 0 1 * B 1 1 2 * B 1 2 0 = 2 ∧ B 1 0 2 * B 1 2 1 * B 1 1 0 = 2 ∧
  (B 2 0 1 * B 2 1 2 * B 2 2 0) + (B 3 0 1 * B 3 1 2 * B 3 2 0) = 4 ∧
  (B 2 0 2 * B 2 2 1 * B 2 1 0) + (B 3 0 2 * B 3 2 1 * B 3 1 0) = 4

/-- Predicate for Branch B on triangle `{0, 1, 2}` with zero edge `(1, 2)`:
    `edgeV B 1 2 = 0`, `edgeV B 0 1, edgeV B 0 2 ∈ {![3,4,0,3], ![3,4,3,0]}`,
    `P_0(c_±) = P_1(c_±) = 1`, `P_2(c_±) + P_3(c_±) = 2`. -/
def IsBranchB0 (B : Fin 4 → Fin 5 → Fin 5 → ZMod 5) : Prop :=
  let inB (v : Fin 4 → ZMod 5) : Prop := v = ![3, 4, 0, 3] ∨ v = ![3, 4, 3, 0]
  edgeV B 1 2 = ![0, 0, 0, 0] ∧ inB (edgeV B 0 1) ∧ inB (edgeV B 0 2) ∧
  B 0 0 1 * B 0 1 2 * B 0 2 0 = 1 ∧ B 0 0 2 * B 0 2 1 * B 0 1 0 = 1 ∧
  B 1 0 1 * B 1 1 2 * B 1 2 0 = 1 ∧ B 1 0 2 * B 1 2 1 * B 1 1 0 = 1 ∧
  (B 2 0 1 * B 2 1 2 * B 2 2 0) + (B 3 0 1 * B 3 1 2 * B 3 2 0) = 2 ∧
  (B 2 0 2 * B 2 2 1 * B 2 1 0) + (B 3 0 2 * B 3 2 1 * B 3 1 0) = 2

/-- Unified complementary-triangle dichotomy for BOTH `![0, 2, 4, 4]` and `![0, 4, 3, 3]`
    on edge `(3, 4)`: the complementary triangle `{0, 1, 2}` is either in `IsBranchA B`,
    or (up to a permutation of `{0, 1, 2}`) in `IsBranchB0`. -/
theorem lin_13_triangle_dichotomy {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5}
    (hB : IsNormalizedZMod5 B)
    (h34 : edgeV B 3 4 = ![0, 2, 4, 4] ∨ edgeV B 3 4 = ![0, 4, 3, 3]) :
    IsBranchA B ∨
    IsBranchB0 B ∨
    IsBranchB0 (permVertsB B (Equiv.swap 0 1)) ∨
    IsBranchB0 (permVertsB B (Equiv.swap 0 2)) := by
  have hrel : ∀ (τ : Equiv.Perm (Fin 5)), τ 3 = 3 → τ 4 = 4 →
      permProd B 2 τ + permProd B 3 τ = 2 * permProd B 1 τ := by
    intro τ h3 h4
    have hdot := edgeV_dot_permProd_eq_zero hB (by decide : (3 : Fin 5) ≠ 4) τ h3 h4
    rw [Fin.sum_univ_four] at hdot
    have h5 : (5 : ZMod 5) = 0 := by decide
    rcases h34 with hv | hv <;> rw [hv] at hdot <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, zero_add] at hdot
    · linear_combination -hdot + (permProd B 2 τ + permProd B 3 τ) * h5
    · linear_combination 2 * hdot - (2 * permProd B 1 τ + permProd B 2 τ + permProd B 3 τ) * h5
  have hsw : ∀ {r s : Fin 5}, (3 : Fin 5) ≠ r → (3 : Fin 5) ≠ s → (4 : Fin 5) ≠ r → (4 : Fin 5) ≠ s →
      Equiv.swap r s 3 = 3 ∧ Equiv.swap r s 4 = 4 := fun h1 h2 h3 h4 =>
    ⟨Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4⟩
  have hc3 : ∀ {r s t : Fin 5},
      (3 : Fin 5) ≠ r → (3 : Fin 5) ≠ s → (3 : Fin 5) ≠ t →
      (4 : Fin 5) ≠ r → (4 : Fin 5) ≠ s → (4 : Fin 5) ≠ t →
      (Equiv.swap r s * Equiv.swap s t) 3 = 3 ∧ (Equiv.swap r s * Equiv.swap s t) 4 = 4 := by
    intro r s t h1 h2 h3 h4 h5 h6; constructor <;> simp [Equiv.Perm.mul_apply, *]
  have lin_swap : ∀ (r s : Fin 5) (hrs : r ≠ s) (hfix : Equiv.swap r s 3 = 3 ∧ Equiv.swap r s 4 = 4),
      edgeW B r s 1 = 3 * edgeW B r s 0 + 2 ∧
      edgeW B r s 2 + edgeW B r s 3 = 1 - edgeW B r s 0 - edgeW B r s 1 := by
    intro r s hrs hfix
    have hsum := sum_permProd_swap hB hrs
    rw [Fin.sum_univ_four] at hsum
    have hr := hrel (Equiv.swap r s) hfix.1 hfix.2
    simp only [permProd_swap hB _ hrs] at hr
    constructor
    · have h3 : 3 * edgeW B r s 1 = 1 - edgeW B r s 0 := by linear_combination hsum - hr
      have h23 : (2 : ZMod 5) * 3 = 1 := by decide
      have hmod : ∀ x : ZMod 5, 2 * (1 - x) = 3 * x + 2 := by decide
      calc edgeW B r s 1 = 2 * (3 * edgeW B r s 1) := by rw [← mul_assoc, h23, one_mul]
        _ = 2 * (1 - edgeW B r s 0) := by rw [h3]
        _ = 3 * edgeW B r s 0 + 2 := hmod _
    · linear_combination hsum
  have lin_c3 : ∀ (r s t : Fin 5) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
      (hfix : (Equiv.swap r s * Equiv.swap s t) 3 = 3 ∧ (Equiv.swap r s * Equiv.swap s t) 4 = 4),
      B 1 r s * B 1 s t * B 1 t r = 3 * (B 0 r s * B 0 s t * B 0 t r) + 3 ∧
      (B 2 r s * B 2 s t * B 2 t r) + (B 3 r s * B 3 s t * B 3 t r) =
        4 - (B 0 r s * B 0 s t * B 0 t r) - (B 1 r s * B 1 s t * B 1 t r) := by
    intro r s t hrs hrt hst hfix
    have hsum := sum_permProd_cycle3 hB hrs hrt hst
    rw [Fin.sum_univ_four] at hsum
    have hr := hrel (Equiv.swap r s * Equiv.swap s t) hfix.1 hfix.2
    simp only [permProd_cycle3 hB _ hrs hrt hst] at hr
    constructor
    · have h3 : 3 * (B 1 r s * B 1 s t * B 1 t r) = 4 - (B 0 r s * B 0 s t * B 0 t r) := by
        linear_combination hsum - hr
      have h23 : (2 : ZMod 5) * 3 = 1 := by decide
      have hmod : ∀ x : ZMod 5, 2 * (4 - x) = 3 * x + 3 := by decide
      calc B 1 r s * B 1 s t * B 1 t r
          = 2 * (3 * (B 1 r s * B 1 s t * B 1 t r)) := by rw [← mul_assoc, h23, one_mul]
        _ = 2 * (4 - (B 0 r s * B 0 s t * B 0 t r)) := by rw [h3]
        _ = 3 * (B 0 r s * B 0 s t * B 0 t r) + 3 := hmod _
    · linear_combination hsum
  have hl01 := lin_swap 0 1 (by decide) (hsw (by decide) (by decide) (by decide) (by decide))
  have hl02 := lin_swap 0 2 (by decide) (hsw (by decide) (by decide) (by decide) (by decide))
  have hl12 := lin_swap 1 2 (by decide) (hsw (by decide) (by decide) (by decide) (by decide))
  have hlc1 := lin_c3 0 1 2 (by decide) (by decide) (by decide)
    (hc3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have hlc2 := lin_c3 0 2 1 (by decide) (by decide) (by decide)
    (hc3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have hT0 : IsS3Tuple (edgeW B 0 1 0) (edgeW B 0 2 0) (edgeW B 1 2 0)
      (B 0 0 1 * B 0 1 2 * B 0 2 0) (B 0 0 2 * B 0 2 1 * B 0 1 0) :=
    isS3Tuple_of_normalized hB 0 0 1 2
  have hT1 : IsS3Tuple (edgeW B 0 1 1) (edgeW B 0 2 1) (edgeW B 1 2 1)
      (B 1 0 1 * B 1 1 2 * B 1 2 0) (B 1 0 2 * B 1 2 1 * B 1 1 0) :=
    isS3Tuple_of_normalized hB 1 0 1 2
  have hT2 : IsS3Tuple (edgeW B 0 1 2) (edgeW B 0 2 2) (edgeW B 1 2 2)
      (B 2 0 1 * B 2 1 2 * B 2 2 0) (B 2 0 2 * B 2 2 1 * B 2 1 0) :=
    isS3Tuple_of_normalized hB 2 0 1 2
  have hT3 : IsS3Tuple (edgeW B 0 1 3) (edgeW B 0 2 3) (edgeW B 1 2 3)
      (B 3 0 1 * B 3 1 2 * B 3 2 0) (B 3 0 2 * B 3 2 1 * B 3 1 0) :=
    isS3Tuple_of_normalized hB 3 0 1 2
  have hc1_eq : B 0 0 2 * B 0 2 1 * B 0 1 0 =
      (edgeW B 0 1 0 * edgeW B 0 2 0 * edgeW B 1 2 0) * (B 0 0 1 * B 0 1 2 * B 0 2 0) ^ 3 := by
    calc B 0 0 2 * B 0 2 1 * B 0 1 0
        = (B 0 0 2 * B 0 2 1 * B 0 1 0) * ((B 0 0 1 * B 0 1 2 * B 0 2 0) * (B 0 0 1 * B 0 1 2 * B 0 2 0) ^ 3) := by
            rw [zmod5_mul_cube _ hT0.2.2.2.1, mul_one]
      _ = ((B 0 0 1 * B 0 1 2 * B 0 2 0) * (B 0 0 2 * B 0 2 1 * B 0 1 0)) * (B 0 0 1 * B 0 1 2 * B 0 2 0) ^ 3 := by ring
      _ = (edgeW B 0 1 0 * edgeW B 0 2 0 * edgeW B 1 2 0) * (B 0 0 1 * B 0 1 2 * B 0 2 0) ^ 3 := by rw [← hT0.2.2.2.2.2]
  have hT1' : IsS3Tuple
      (3 * edgeW B 0 1 0 + 2) (3 * edgeW B 0 2 0 + 2) (3 * edgeW B 1 2 0 + 2)
      (3 * (B 0 0 1 * B 0 1 2 * B 0 2 0) + 3)
      (3 * ((edgeW B 0 1 0 * edgeW B 0 2 0 * edgeW B 1 2 0) * (B 0 0 1 * B 0 1 2 * B 0 2 0) ^ 3) + 3) := by
    rw [← hc1_eq, ← hl01.1, ← hl02.1, ← hl12.1, ← hlc1.1, ← hlc2.1]; exact hT1
  have hcases := s3_0244_p0_classify_kernel
    (edgeW B 0 1 0) (edgeW B 0 2 0) (edgeW B 1 2 0) (B 0 0 1 * B 0 1 2 * B 0 2 0)
    hT0.1 hT0.2.1 hT0.2.2.1 hT0.2.2.2.1 hT1'
  rw [← hc1_eq] at hcases
  have mk_vec : ∀ (r s : Fin 5) (w0 w1 w2 w3 v0 v1 v2 v3 : ZMod 5),
      edgeW B r s 0 = w0 → edgeW B r s 1 = w1 → edgeW B r s 2 = w2 → edgeW B r s 3 = w3 →
      w0 + 1 = v0 → w1 + 1 = v1 → w2 + 1 = v2 → w3 + 1 = v3 →
      edgeV B r s = ![v0, v1, v2, v3] := by
    intro r s w0 w1 w2 w3 v0 v1 v2 v3 h0 h1 h2 h3 hv0 hv1 hv2 hv3
    funext k; fin_cases k <;> simp [edgeV, h0, h1, h2, h3, hv0, hv1, hv2, hv3]
  have edge_w0_2 : ∀ (r s : Fin 5) (hrs : r ≠ s),
      edgeW B r s 0 = 2 → edgeW B r s 1 = 3 * edgeW B r s 0 + 2 →
      edgeW B r s 2 + edgeW B r s 3 = 1 - edgeW B r s 0 - edgeW B r s 1 →
      (edgeW B r s 2 = 2 ∧ edgeW B r s 3 = 4) ∨ (edgeW B r s 2 = 4 ∧ edgeW B r s 3 = 2) := by
    intro r s hrs h0 h1 h23
    have h1' : edgeW B r s 1 = 3 := by rw [h1, h0]; decide
    have h23' : edgeW B r s 2 + edgeW B r s 3 = 1 := by rw [h23, h0, h1']; decide
    have hV' : InVRem ![2 + 1, 3 + 1, edgeW B r s 2 + 1, edgeW B r s 3 + 1] := by
      convert edgeV_inVRem hB hrs using 1; funext k; fin_cases k <;> simp [edgeV, h0, h1']
    exact inVRem_w0_eq_2_forces _ _ (edgeW_ne_zero hB r s 2) (edgeW_ne_zero hB r s 3) h23' hV'
  have edge_w0_3 : ∀ (r s : Fin 5) (hrs : r ≠ s),
      edgeW B r s 0 = 3 → edgeW B r s 1 = 3 * edgeW B r s 0 + 2 →
      edgeW B r s 2 + edgeW B r s 3 = 1 - edgeW B r s 0 - edgeW B r s 1 →
      (edgeW B r s 2 = 3 ∧ edgeW B r s 3 = 4) ∨ (edgeW B r s 2 = 4 ∧ edgeW B r s 3 = 3) := by
    intro r s hrs h0 h1 h23
    have h1' : edgeW B r s 1 = 1 := by rw [h1, h0]; decide
    have h23' : edgeW B r s 2 + edgeW B r s 3 = 2 := by rw [h23, h0, h1']; decide
    have hV' : InVRem ![3 + 1, 1 + 1, edgeW B r s 2 + 1, edgeW B r s 3 + 1] := by
      convert edgeV_inVRem hB hrs using 1; funext k; fin_cases k <;> simp [edgeV, h0, h1']
    exact inVRem_w0_eq_3_forces _ _ (edgeW_ne_zero hB r s 2) (edgeW_ne_zero hB r s 3) h23' hV'
  have prod_eq :
      (edgeW B 0 1 2 * edgeW B 0 1 3) * (edgeW B 0 2 2 * edgeW B 0 2 3) *
        (edgeW B 1 2 2 * edgeW B 1 2 3) =
      ((B 2 0 1 * B 2 1 2 * B 2 2 0) * (B 3 0 1 * B 3 1 2 * B 3 2 0)) *
      ((B 2 0 2 * B 2 2 1 * B 2 1 0) * (B 3 0 2 * B 3 2 1 * B 3 1 0)) := by
    calc (edgeW B 0 1 2 * edgeW B 0 1 3) * (edgeW B 0 2 2 * edgeW B 0 2 3) *
            (edgeW B 1 2 2 * edgeW B 1 2 3)
        = (edgeW B 0 1 2 * edgeW B 0 2 2 * edgeW B 1 2 2) *
          (edgeW B 0 1 3 * edgeW B 0 2 3 * edgeW B 1 2 3) := by ring
      _ = ((B 2 0 1 * B 2 1 2 * B 2 2 0) * (B 2 0 2 * B 2 2 1 * B 2 1 0)) *
          ((B 3 0 1 * B 3 1 2 * B 3 2 0) * (B 3 0 2 * B 3 2 1 * B 3 1 0)) := by
          rw [hT2.2.2.2.2.2, hT3.2.2.2.2.2]
      _ = _ := by ring
  have mkB : ∀ (r s : Fin 5), edgeW B r s 0 = 2 → edgeW B r s 1 = 3 →
      ((edgeW B r s 2 = 2 ∧ edgeW B r s 3 = 4) ∨ (edgeW B r s 2 = 4 ∧ edgeW B r s 3 = 2)) →
      edgeV B r s = ![3, 4, 0, 3] ∨ edgeV B r s = ![3, 4, 3, 0] := by
    intro r s h0 h1 h23
    rcases h23 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact Or.inr (mk_vec r s 2 3 2 4 3 4 3 0 h0 h1 h2 h3 (by decide) (by decide) (by decide) (by decide))
    · exact Or.inl (mk_vec r s 2 3 4 2 3 4 0 3 h0 h1 h2 h3 (by decide) (by decide) (by decide) (by decide))
  rcases hcases with ⟨ha0, ha1, ha2, hc0, hc1⟩ | ⟨ha0, ha1, ha2, hc0, hc1⟩ |
                     ⟨ha0, ha1, ha2, hc0, hc1⟩ | ⟨ha0, ha1, ha2, hc0, hc1⟩ |
                     ⟨ha0, ha1, ha2, hc01⟩ | ⟨h223, hc01⟩
  · -- Branch A
    have h1_01 : edgeW B 0 1 1 = 4 := by rw [hl01.1, ha0]; decide
    have h1_02 : edgeW B 0 2 1 = 4 := by rw [hl02.1, ha1]; decide
    have h1_12 : edgeW B 1 2 1 = 4 := by rw [hl12.1, ha2]; decide
    have hc1_1 : B 1 0 1 * B 1 1 2 * B 1 2 0 = 2 := by rw [hlc1.1, hc0]; decide
    have hc2_1 : B 1 0 2 * B 1 2 1 * B 1 1 0 = 2 := by rw [hlc2.1, hc1]; decide
    have hs_c1 : (B 2 0 1 * B 2 1 2 * B 2 2 0) + (B 3 0 1 * B 3 1 2 * B 3 2 0) = 4 := by
      rw [hlc1.2, hc0, hc1_1]; decide
    have hs_c2 : (B 2 0 2 * B 2 2 1 * B 2 1 0) + (B 3 0 2 * B 3 2 1 * B 3 1 0) = 4 := by
      rw [hlc2.2, hc1, hc2_1]; decide
    have h23 := s3_sum_33344_has_four_four hT2 hT3
      (by rw [hl01.2, ha0, h1_01]; decide)
      (by rw [hl02.2, ha1, h1_02]; decide)
      (by rw [hl12.2, ha2, h1_12]; decide) hs_c1 hs_c2
    have mkA : ∀ r s : Fin 5, edgeW B r s 0 = 4 → edgeW B r s 1 = 4 →
        ((edgeW B r s 2 = 4 ∧ edgeW B r s 3 = 4) ∨
         (edgeW B r s 2 = 1 ∧ edgeW B r s 3 = 2) ∨
         (edgeW B r s 2 = 2 ∧ edgeW B r s 3 = 1)) →
        edgeV B r s = ![0, 0, 0, 0] ∨ edgeV B r s = ![0, 0, 2, 3] ∨ edgeV B r s = ![0, 0, 3, 2] := by
      intro r s h0 h1 h
      rcases h with ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact Or.inl (mk_vec r s 4 4 4 4 0 0 0 0 h0 h1 h2 h3 (by decide) (by decide) (by decide) (by decide))
      · exact Or.inr (Or.inl (mk_vec r s 4 4 1 2 0 0 2 3 h0 h1 h2 h3 (by decide) (by decide) (by decide) (by decide)))
      · exact Or.inr (Or.inr (mk_vec r s 4 4 2 1 0 0 3 2 h0 h1 h2 h3 (by decide) (by decide) (by decide) (by decide)))
    left
    refine ⟨?_, mkA 0 1 ha0 h1_01 h23.2.1, mkA 0 2 ha1 h1_02 h23.2.2.1, mkA 1 2 ha2 h1_12 h23.2.2.2,
            hc0, hc1, hc1_1, hc2_1, hs_c1, hs_c2⟩
    rcases h23.1 with ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact Or.inl (mk_vec 0 1 4 4 4 4 0 0 0 0 ha0 h1_01 h2 h3 (by decide) (by decide) (by decide) (by decide))
    · exact Or.inr (Or.inl (mk_vec 0 2 4 4 4 4 0 0 0 0 ha1 h1_02 h2 h3 (by decide) (by decide) (by decide) (by decide)))
    · exact Or.inr (Or.inr (mk_vec 1 2 4 4 4 4 0 0 0 0 ha2 h1_12 h2 h3 (by decide) (by decide) (by decide) (by decide)))
  · -- Branch B0: (2, 2, 4, 1, 1) -> edge (1, 2) = 0
    have h01_2 := edge_w0_2 0 1 (by decide) ha0 hl01.1 hl01.2
    have h02_2 := edge_w0_2 0 2 (by decide) ha1 hl02.1 hl02.2
    have h1_01 : edgeW B 0 1 1 = 3 := by rw [hl01.1, ha0]; decide
    have h1_02 : edgeW B 0 2 1 = 3 := by rw [hl02.1, ha1]; decide
    have h1_12 : edgeW B 1 2 1 = 4 := by rw [hl12.1, ha2]; decide
    have hc1_1 : B 1 0 1 * B 1 1 2 * B 1 2 0 = 1 := by rw [hlc1.1, hc0]; decide
    have hc2_1 : B 1 0 2 * B 1 2 1 * B 1 1 0 = 1 := by rw [hlc2.1, hc1]; decide
    have hs_c1 : (B 2 0 1 * B 2 1 2 * B 2 2 0) + (B 3 0 1 * B 3 1 2 * B 3 2 0) = 2 := by
      rw [hlc1.2, hc0, hc1_1]; decide
    have hs_c2 : (B 2 0 2 * B 2 2 1 * B 2 1 0) + (B 3 0 2 * B 3 2 1 * B 3 1 0) = 2 := by
      rw [hlc2.2, hc1, hc2_1]; decide
    have h23 := s3_sum_11322_rigidity hT2 hT3
      (by rw [hl01.2, ha0, h1_01]; decide) (by rw [hl02.2, ha1, h1_02]; decide)
      (by rw [hl12.2, ha2, h1_12]; decide) hs_c1 hs_c2
      (h01_2.imp And.left And.left) (h02_2.imp And.left And.left)
    right; left
    exact ⟨mk_vec 1 2 4 4 4 4 0 0 0 0 ha2 h1_12 h23.1 h23.2 (by decide) (by decide) (by decide) (by decide),
           mkB 0 1 ha0 h1_01 h01_2, mkB 0 2 ha1 h1_02 h02_2, hc0, hc1, hc1_1, hc2_1, hs_c1, hs_c2⟩
  · -- Branch B1: (2, 4, 2, 1, 1) -> edge (0, 2) = 0 -> swap 0 1
    have h01_2 := edge_w0_2 0 1 (by decide) ha0 hl01.1 hl01.2
    have h12_2 := edge_w0_2 1 2 (by decide) ha2 hl12.1 hl12.2
    have h1_01 : edgeW B 0 1 1 = 3 := by rw [hl01.1, ha0]; decide
    have h1_02 : edgeW B 0 2 1 = 4 := by rw [hl02.1, ha1]; decide
    have h1_12 : edgeW B 1 2 1 = 3 := by rw [hl12.1, ha2]; decide
    have hc1_1 : B 1 0 1 * B 1 1 2 * B 1 2 0 = 1 := by rw [hlc1.1, hc0]; decide
    have hc2_1 : B 1 0 2 * B 1 2 1 * B 1 1 0 = 1 := by rw [hlc2.1, hc1]; decide
    have hs_c1 : (B 2 0 1 * B 2 1 2 * B 2 2 0) + (B 3 0 1 * B 3 1 2 * B 3 2 0) = 2 := by
      rw [hlc1.2, hc0, hc1_1]; decide
    have hs_c2 : (B 2 0 2 * B 2 2 1 * B 2 1 0) + (B 3 0 2 * B 3 2 1 * B 3 1 0) = 2 := by
      rw [hlc2.2, hc1, hc2_1]; decide
    have hT2' : IsS3Tuple (edgeW B 0 1 2) (edgeW B 1 2 2) (edgeW B 0 2 2)
        (B 2 0 1 * B 2 1 2 * B 2 2 0) (B 2 0 2 * B 2 2 1 * B 2 1 0) :=
      ⟨hT2.1, hT2.2.2.1, hT2.2.1, hT2.2.2.2.1, hT2.2.2.2.2.1, by linear_combination hT2.2.2.2.2.2⟩
    have hT3' : IsS3Tuple (edgeW B 0 1 3) (edgeW B 1 2 3) (edgeW B 0 2 3)
        (B 3 0 1 * B 3 1 2 * B 3 2 0) (B 3 0 2 * B 3 2 1 * B 3 1 0) :=
      ⟨hT3.1, hT3.2.2.1, hT3.2.1, hT3.2.2.2.1, hT3.2.2.2.2.1, by linear_combination hT3.2.2.2.2.2⟩
    have h23 := s3_sum_11322_rigidity hT2' hT3'
      (by rw [hl01.2, ha0, h1_01]; decide) (by rw [hl12.2, ha2, h1_12]; decide)
      (by rw [hl02.2, ha1, h1_02]; decide) hs_c1 hs_c2
      (h01_2.imp And.left And.left) (h12_2.imp And.left And.left)
    right; right; left
    dsimp only [IsBranchB0, permVertsB]
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
               Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 5) ≠ 0) (by decide : (2 : Fin 5) ≠ 1)]
    refine ⟨mk_vec 0 2 4 4 4 4 0 0 0 0 ha1 h1_02 h23.1 h23.2 (by decide) (by decide) (by decide) (by decide),
            by rw [edgeV_comm]; exact mkB 0 1 ha0 h1_01 h01_2,
            mkB 1 2 ha2 h1_12 h12_2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination hc1
    · linear_combination hc0
    · linear_combination hc2_1
    · linear_combination hc1_1
    · linear_combination hs_c2
    · linear_combination hs_c1
  · -- Branch B2: (4, 2, 2, 1, 1) -> edge (0, 1) = 0 -> swap 0 2
    have h02_2 := edge_w0_2 0 2 (by decide) ha1 hl02.1 hl02.2
    have h12_2 := edge_w0_2 1 2 (by decide) ha2 hl12.1 hl12.2
    have h1_01 : edgeW B 0 1 1 = 4 := by rw [hl01.1, ha0]; decide
    have h1_02 : edgeW B 0 2 1 = 3 := by rw [hl02.1, ha1]; decide
    have h1_12 : edgeW B 1 2 1 = 3 := by rw [hl12.1, ha2]; decide
    have hc1_1 : B 1 0 1 * B 1 1 2 * B 1 2 0 = 1 := by rw [hlc1.1, hc0]; decide
    have hc2_1 : B 1 0 2 * B 1 2 1 * B 1 1 0 = 1 := by rw [hlc2.1, hc1]; decide
    have hs_c1 : (B 2 0 1 * B 2 1 2 * B 2 2 0) + (B 3 0 1 * B 3 1 2 * B 3 2 0) = 2 := by
      rw [hlc1.2, hc0, hc1_1]; decide
    have hs_c2 : (B 2 0 2 * B 2 2 1 * B 2 1 0) + (B 3 0 2 * B 3 2 1 * B 3 1 0) = 2 := by
      rw [hlc2.2, hc1, hc2_1]; decide
    have hT2' : IsS3Tuple (edgeW B 0 2 2) (edgeW B 1 2 2) (edgeW B 0 1 2)
        (B 2 0 1 * B 2 1 2 * B 2 2 0) (B 2 0 2 * B 2 2 1 * B 2 1 0) :=
      ⟨hT2.2.1, hT2.2.2.1, hT2.1, hT2.2.2.2.1, hT2.2.2.2.2.1, by linear_combination hT2.2.2.2.2.2⟩
    have hT3' : IsS3Tuple (edgeW B 0 2 3) (edgeW B 1 2 3) (edgeW B 0 1 3)
        (B 3 0 1 * B 3 1 2 * B 3 2 0) (B 3 0 2 * B 3 2 1 * B 3 1 0) :=
      ⟨hT3.2.1, hT3.2.2.1, hT3.1, hT3.2.2.2.1, hT3.2.2.2.2.1, by linear_combination hT3.2.2.2.2.2⟩
    have h23 := s3_sum_11322_rigidity hT2' hT3'
      (by rw [hl02.2, ha1, h1_02]; decide) (by rw [hl12.2, ha2, h1_12]; decide)
      (by rw [hl01.2, ha0, h1_01]; decide) hs_c1 hs_c2
      (h02_2.imp And.left And.left) (h12_2.imp And.left And.left)
    right; right; right
    dsimp only [IsBranchB0, permVertsB]
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
               Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 5) ≠ 0) (by decide : (1 : Fin 5) ≠ 2)]
    refine ⟨by rw [edgeV_comm]; exact mk_vec 0 1 4 4 4 4 0 0 0 0 ha0 h1_01 h23.1 h23.2 (by decide) (by decide) (by decide) (by decide),
            by rw [edgeV_comm]; exact mkB 1 2 ha2 h1_12 h12_2,
            by rw [edgeV_comm]; exact mkB 0 2 ha1 h1_02 h02_2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination hc1
    · linear_combination hc0
    · linear_combination hc2_1
    · linear_combination hc1_1
    · linear_combination hs_c2
    · linear_combination hs_c1
  · -- Impossible: (2, 2, 2)
    exfalso
    have p1 := edge_w0_2 0 1 (by decide) ha0 hl01.1 hl01.2
    have p2 := edge_w0_2 0 2 (by decide) ha1 hl02.1 hl02.2
    have p3 := edge_w0_2 1 2 (by decide) ha2 hl12.1 hl12.2
    have hp1 : edgeW B 0 1 2 * edgeW B 0 1 3 = 3 := by rcases p1 with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> decide
    have hp2 : edgeW B 0 2 2 * edgeW B 0 2 3 = 3 := by rcases p2 with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> decide
    have hp3 : edgeW B 1 2 2 * edgeW B 1 2 3 = 3 := by rcases p3 with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> decide
    have hlhs : (edgeW B 0 1 2 * edgeW B 0 1 3) * (edgeW B 0 2 2 * edgeW B 0 2 3) *
        (edgeW B 1 2 2 * edgeW B 1 2 3) = 2 := by rw [hp1, hp2, hp3]; decide
    rcases hc01 with ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩
    · exact zmod5_prod_222_impossible _ _ _ _ hT2.2.2.2.1 hT3.2.2.2.1 hT2.2.2.2.2.1 hT3.2.2.2.2.1
        (by rw [hlc1.2, hlc1.1, hc0]; decide) (by rw [hlc2.2, hlc2.1, hc1]; decide)
        (prod_eq.symm.trans hlhs)
    · exact zmod5_prod_222_impossible _ _ _ _ hT2.2.2.2.2.1 hT3.2.2.2.2.1 hT2.2.2.2.1 hT3.2.2.2.1
        (by rw [hlc2.2, hlc2.1, hc1]; decide) (by rw [hlc1.2, hlc1.1, hc0]; decide)
        (by rw [mul_comm]; exact prod_eq.symm.trans hlhs)
  · -- Impossible: (2, 2, 3) & perms
    exfalso
    have hlhs : (edgeW B 0 1 2 * edgeW B 0 1 3) * (edgeW B 0 2 2 * edgeW B 0 2 3) *
        (edgeW B 1 2 2 * edgeW B 1 2 3) = 3 := by
      rcases h223 with ⟨ha0, ha1, ha2⟩ | ⟨ha0, ha1, ha2⟩ | ⟨ha0, ha1, ha2⟩
      · have p1 := edge_w0_2 0 1 (by decide) ha0 hl01.1 hl01.2
        have p2 := edge_w0_2 0 2 (by decide) ha1 hl02.1 hl02.2
        have p3 := edge_w0_3 1 2 (by decide) ha2 hl12.1 hl12.2
        have hp1 : edgeW B 0 1 2 * edgeW B 0 1 3 = 3 := by rcases p1 with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> decide
        have hp2 : edgeW B 0 2 2 * edgeW B 0 2 3 = 3 := by rcases p2 with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> decide
        have hp3 : edgeW B 1 2 2 * edgeW B 1 2 3 = 2 := by rcases p3 with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> decide
        rw [hp1, hp2, hp3]; decide
      · have p1 := edge_w0_2 0 1 (by decide) ha0 hl01.1 hl01.2
        have p2 := edge_w0_3 0 2 (by decide) ha1 hl02.1 hl02.2
        have p3 := edge_w0_2 1 2 (by decide) ha2 hl12.1 hl12.2
        have hp1 : edgeW B 0 1 2 * edgeW B 0 1 3 = 3 := by rcases p1 with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> decide
        have hp2 : edgeW B 0 2 2 * edgeW B 0 2 3 = 2 := by rcases p2 with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> decide
        have hp3 : edgeW B 1 2 2 * edgeW B 1 2 3 = 3 := by rcases p3 with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> decide
        rw [hp1, hp2, hp3]; decide
      · have p1 := edge_w0_3 0 1 (by decide) ha0 hl01.1 hl01.2
        have p2 := edge_w0_2 0 2 (by decide) ha1 hl02.1 hl02.2
        have p3 := edge_w0_2 1 2 (by decide) ha2 hl12.1 hl12.2
        have hp1 : edgeW B 0 1 2 * edgeW B 0 1 3 = 2 := by rcases p1 with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> decide
        have hp2 : edgeW B 0 2 2 * edgeW B 0 2 3 = 3 := by rcases p2 with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> decide
        have hp3 : edgeW B 1 2 2 * edgeW B 1 2 3 = 3 := by rcases p3 with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> decide
        rw [hp1, hp2, hp3]; decide
    rcases hc01 with ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩
    · exact zmod5_prod_223_impossible _ _ _ _ hT2.2.2.2.1 hT3.2.2.2.1 hT2.2.2.2.2.1 hT3.2.2.2.2.1
        (by rw [hlc1.2, hlc1.1, hc0]; decide) (by rw [hlc2.2, hlc2.1, hc1]; decide)
        (prod_eq.symm.trans hlhs)
    · exact zmod5_prod_223_impossible _ _ _ _ hT2.2.2.2.2.1 hT3.2.2.2.2.1 hT2.2.2.2.1 hT3.2.2.2.1
        (by rw [hlc2.2, hlc2.1, hc1]; decide) (by rw [hlc1.2, hlc1.1, hc0]; decide)
        (by rw [mul_comm]; exact prod_eq.symm.trans hlhs)

/-! ### Step 3 (`no_branchB`): 3 tiny reflected certificates + `no_five_zero_K4` -/

private def goalZeroBC (_w03 w13 w23 : V4) : Bool :=
  w13 == (4, 4, 4, 4) && w23 == (4, 4, 4, 4)

private theorem checkPinned_branchB_same :
    checkPinned (2, 3, 4, 2) (2, 3, 4, 2) (4, 4, 4, 4) (1, 1, 3, 4) (1, 1, 3, 4) true
      goalZeroBC = true := by decide

private theorem checkPinned_branchB_diff1 :
    checkPinned (2, 3, 4, 2) (2, 3, 2, 4) (4, 4, 4, 4) (1, 1, 3, 4) (1, 1, 4, 3) true
      goalZeroBC = true := by decide

private theorem checkPinned_branchB_diff2 :
    checkPinned (2, 3, 4, 2) (2, 3, 2, 4) (4, 4, 4, 4) (1, 1, 4, 3) (1, 1, 3, 4) true
      goalZeroBC = true := by decide

private lemma branchB_c_same_kernel : ∀ c2 c3 d2 d3 : ZMod 5,
    c2 ≠ 0 → c3 ≠ 0 → d2 ≠ 0 → d3 ≠ 0 →
    c2 + c3 = 2 → d2 + d3 = 2 → c2 * d2 = 4 → c3 * d3 = 1 →
    c2 = 3 ∧ c3 = 4 ∧ d2 = 3 ∧ d3 = 4 := by decide

private lemma branchB_c_diff_kernel : ∀ c2 c3 d2 d3 : ZMod 5,
    c2 ≠ 0 → c3 ≠ 0 → d2 ≠ 0 → d3 ≠ 0 →
    c2 + c3 = 2 → d2 + d3 = 2 → c2 * d2 = 2 → c3 * d3 = 2 →
    (c2 = 3 ∧ c3 = 4 ∧ d2 = 4 ∧ d3 = 3) ∨ (c2 = 4 ∧ c3 = 3 ∧ d2 = 3 ∧ d3 = 4) := by decide

private lemma edgeV_zero_of_toV4_4444 {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} {i j : Fin 5}
    (h : toV4 (edgeW B i j) = (4, 4, 4, 4)) : edgeV B i j = 0 := by
  have hv : ∀ a : ZMod 5, a.val = 4 → a + 1 = 0 := by decide
  simp only [toV4, Prod.mk.injEq] at h
  funext k; fin_cases k
  · exact hv _ h.1
  · exact hv _ h.2.1
  · exact hv _ h.2.2.1
  · exact hv _ h.2.2.2

private lemma edgeW_eq_of_edgeV {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} {i j : Fin 5}
    {v0 v1 v2 v3 : ZMod 5} (hv : edgeV B i j = ![v0, v1, v2, v3]) :
    edgeW B i j 0 = v0 - 1 ∧ edgeW B i j 1 = v1 - 1 ∧
    edgeW B i j 2 = v2 - 1 ∧ edgeW B i j 3 = v3 - 1 := by
  have f : ∀ k : Fin 4, edgeW B i j k = edgeV B i j k - 1 := fun k => by unfold edgeV; ring
  exact ⟨by rw [f 0, hv]; rfl, by rw [f 1, hv]; rfl, by rw [f 2, hv]; rfl, by rw [f 3, hv]; rfl⟩

private lemma branchB0_forces_v3_zeros {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5}
    (hB : IsNormalizedZMod5 B) (hB0 : IsBranchB0 B) :
    edgeV B 1 3 = 0 ∧ edgeV B 2 3 = 0 := by
  -- Reduce to edgeV B 0 1 = ![3, 4, 0, 3] by possibly swapping coords 2 <-> 3
  have core : ∀ {C : Fin 4 → Fin 5 → Fin 5 → ZMod 5}, IsNormalizedZMod5 C → IsBranchB0 C →
      edgeV C 0 1 = ![3, 4, 0, 3] → edgeV C 1 3 = 0 ∧ edgeV C 2 3 = 0 := by
    intro C hC hCB h01
    obtain ⟨h12, _, h02, hc0, hd0, hc1, hd1, hsc23, hsd23⟩ := hCB
    have hw01 := edgeW_eq_of_edgeV h01
    have hw12 := edgeW_eq_of_edgeV h12
    have hT2 := isS3Tuple_of_normalized hC 2 0 1 2
    have hT3 := isS3Tuple_of_normalized hC 3 0 1 2
    have ht01 : toV4 (edgeW C 0 1) = (2, 3, 4, 2) := by
      unfold toV4; rw [hw01.1, hw01.2.1, hw01.2.2.1, hw01.2.2.2]; decide
    have ht12 : toV4 (edgeW C 1 2) = (4, 4, 4, 4) := by
      unfold toV4; rw [hw12.1, hw12.2.1, hw12.2.2.1, hw12.2.2.2]; decide
    have run : checkPinned (toV4 (edgeW C 0 1)) (toV4 (edgeW C 0 2)) (toV4 (edgeW C 1 2))
        (toV4 (fun k => C k 0 1 * C k 1 2 * C k 2 0))
        (toV4 (fun k => C k 0 2 * C k 2 1 * C k 1 0)) true goalZeroBC = true →
        edgeV C 1 3 = 0 ∧ edgeV C 2 3 = 0 := by
      intro hck
      have hg := pinned_K4_sound hC true (fun _ i j hij => no_edge_2233 hC hij) goalZeroBC hck
      simp [goalZeroBC] at hg
      exact ⟨edgeV_zero_of_toV4_4444 hg.1, edgeV_zero_of_toV4_4444 hg.2⟩
    rcases h02 with h02 | h02
    · have hw02 := edgeW_eq_of_edgeV h02
      have hp2 : (C 2 0 1 * C 2 1 2 * C 2 2 0) * (C 2 0 2 * C 2 2 1 * C 2 1 0) = 4 := by
        rw [← hT2.2.2.2.2.2]; change edgeW C 0 1 2 * edgeW C 0 2 2 * edgeW C 1 2 2 = 4
        rw [hw01.2.2.1, hw02.2.2.1, hw12.2.2.1]; decide
      have hp3 : (C 3 0 1 * C 3 1 2 * C 3 2 0) * (C 3 0 2 * C 3 2 1 * C 3 1 0) = 1 := by
        rw [← hT3.2.2.2.2.2]; change edgeW C 0 1 3 * edgeW C 0 2 3 * edgeW C 1 2 3 = 1
        rw [hw01.2.2.2, hw02.2.2.2, hw12.2.2.2]; decide
      obtain ⟨c2, c3, d2, d3⟩ := branchB_c_same_kernel _ _ _ _
        hT2.2.2.2.1 hT3.2.2.2.1 hT2.2.2.2.2.1 hT3.2.2.2.2.1 hsc23 hsd23 hp2 hp3
      apply run; rw [ht01, ht12]
      have ht02 : toV4 (edgeW C 0 2) = (2, 3, 4, 2) := by
        unfold toV4; rw [hw02.1, hw02.2.1, hw02.2.2.1, hw02.2.2.2]; decide
      have htc : toV4 (fun k => C k 0 1 * C k 1 2 * C k 2 0) = (1, 1, 3, 4) := by
        dsimp only [toV4]; rw [hc0, hc1, c2, c3]; decide
      have htd : toV4 (fun k => C k 0 2 * C k 2 1 * C k 1 0) = (1, 1, 3, 4) := by
        dsimp only [toV4]; rw [hd0, hd1, d2, d3]; decide
      rw [ht02, htc, htd]; exact checkPinned_branchB_same
    · have hw02 := edgeW_eq_of_edgeV h02
      have hp2 : (C 2 0 1 * C 2 1 2 * C 2 2 0) * (C 2 0 2 * C 2 2 1 * C 2 1 0) = 2 := by
        rw [← hT2.2.2.2.2.2]; change edgeW C 0 1 2 * edgeW C 0 2 2 * edgeW C 1 2 2 = 2
        rw [hw01.2.2.1, hw02.2.2.1, hw12.2.2.1]; decide
      have hp3 : (C 3 0 1 * C 3 1 2 * C 3 2 0) * (C 3 0 2 * C 3 2 1 * C 3 1 0) = 2 := by
        rw [← hT3.2.2.2.2.2]; change edgeW C 0 1 3 * edgeW C 0 2 3 * edgeW C 1 2 3 = 2
        rw [hw01.2.2.2, hw02.2.2.2, hw12.2.2.2]; decide
      have ht02 : toV4 (edgeW C 0 2) = (2, 3, 2, 4) := by
        dsimp only [toV4]; rw [hw02.1, hw02.2.1, hw02.2.2.1, hw02.2.2.2]; decide
      rcases branchB_c_diff_kernel _ _ _ _
        hT2.2.2.2.1 hT3.2.2.2.1 hT2.2.2.2.2.1 hT3.2.2.2.2.1 hsc23 hsd23 hp2 hp3 with
        ⟨c2, c3, d2, d3⟩ | ⟨c2, c3, d2, d3⟩
      · apply run; rw [ht01, ht02, ht12]
        have htc : toV4 (fun k => C k 0 1 * C k 1 2 * C k 2 0) = (1, 1, 3, 4) := by
          dsimp only [toV4]; rw [hc0, hc1, c2, c3]; decide
        have htd : toV4 (fun k => C k 0 2 * C k 2 1 * C k 1 0) = (1, 1, 4, 3) := by
          dsimp only [toV4]; rw [hd0, hd1, d2, d3]; decide
        rw [htc, htd]; exact checkPinned_branchB_diff1
      · apply run; rw [ht01, ht02, ht12]
        have htc : toV4 (fun k => C k 0 1 * C k 1 2 * C k 2 0) = (1, 1, 4, 3) := by
          dsimp only [toV4]; rw [hc0, hc1, c2, c3]; decide
        have htd : toV4 (fun k => C k 0 2 * C k 2 1 * C k 1 0) = (1, 1, 3, 4) := by
          dsimp only [toV4]; rw [hd0, hd1, d2, d3]; decide
        rw [htc, htd]; exact checkPinned_branchB_diff2
  rcases hB0.2.1 with h01 | h01
  · exact core hB hB0 h01
  · let π : Equiv.Perm (Fin 4) := Equiv.swap 2 3
    let C := reindexB B π
    have hC0 : IsBranchB0 C := by
      obtain ⟨h12, _, h02, hc0, hd0, hc1, hd1, hs1, hs2⟩ := hB0
      have sw0 : ∀ v : Fin 4 → ZMod 5, v = ![0, 0, 0, 0] → (fun k => v (π k)) = ![0, 0, 0, 0] := by
        rintro v rfl; funext k; fin_cases k <;> decide
      have swB : ∀ v : Fin 4 → ZMod 5, (v = ![3, 4, 0, 3] ∨ v = ![3, 4, 3, 0]) →
          (fun k => v (π k)) = ![3, 4, 0, 3] ∨ (fun k => v (π k)) = ![3, 4, 3, 0] := by
        rintro v (rfl | rfl)
        · right; funext k; fin_cases k <;> decide
        · left; funext k; fin_cases k <;> decide
      exact ⟨sw0 _ h12, swB _ (Or.inr h01), swB _ h02, hc0, hd0, hc1, hd1,
             by simpa [C, reindexB, π, add_comm] using hs1,
             by simpa [C, reindexB, π, add_comm] using hs2⟩
    have hC01 : edgeV C 0 1 = ![3, 4, 0, 3] := by
      funext k; change edgeV B 0 1 (π k) = _; rw [h01]; fin_cases k <;> decide
    obtain ⟨h13, h23⟩ := core (hB.reindex π) hC0 hC01
    have unsw : ∀ i j : Fin 5, edgeV C i j = 0 → edgeV B i j = 0 := by
      intro i j h; funext k
      have hk := congrFun h (π k)
      change edgeV B i j (π (π k)) = 0 at hk
      simpa [π] using hk
    exact ⟨unsw 1 3 h13, unsw 2 3 h23⟩

/-- **Step 3 (`no_branchB0`):** No normalized `K_5` family can realize `IsBranchB0`. -/
theorem no_branchB0 {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5}
    (hB : IsNormalizedZMod5 B) (hB0 : IsBranchB0 B) : False := by
  have ⟨h13, h23⟩ := branchB0_forces_v3_zeros hB hB0
  let τ : Equiv.Perm (Fin 5) := Equiv.swap 3 4
  have hB0' : IsBranchB0 (permVertsB B τ) := hB0
  have ⟨h14, h24⟩ := branchB0_forces_v3_zeros (hB.permVerts τ) hB0'
  have h14' : edgeV B 1 4 = 0 := h14
  have h24' : edgeV B 2 4 = 0 := h24
  have h12' : edgeV B 1 2 = 0 := by
    funext k; have hk := congrFun hB0.1 k; fin_cases k <;> exact hk
  -- Map (0, 1, 2, 3) -> (1, 3, 2, 4) so shared edge (0, 2) maps to (1, 2)
  let ρ : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 4
  exact no_five_zero_K4 (hB.permVerts ρ)
    (by change edgeV B (ρ 0) (ρ 1) = 0; rw [show ρ 0 = 1 by decide, show ρ 1 = 3 by decide]; exact h13)
    (by change edgeV B (ρ 0) (ρ 2) = 0; rw [show ρ 0 = 1 by decide, show ρ 2 = 2 by decide]; exact h12')
    (by change edgeV B (ρ 0) (ρ 3) = 0; rw [show ρ 0 = 1 by decide, show ρ 3 = 4 by decide]; exact h14')
    (by change edgeV B (ρ 1) (ρ 2) = 0; rw [show ρ 1 = 3 by decide, show ρ 2 = 2 by decide, edgeV_comm]; exact h23)
    (by change edgeV B (ρ 2) (ρ 3) = 0; rw [show ρ 2 = 2 by decide, show ρ 3 = 4 by decide]; exact h24')

private lemma exists_perm_fin5_quad {i j a b : Fin 5}
    (hij : i ≠ j) (hab : a ≠ b) (hia : i ≠ a) (hib : i ≠ b) (hja : j ≠ a) (hjb : j ≠ b) :
    ∃ τ : Equiv.Perm (Fin 5), τ 3 = i ∧ τ 4 = j ∧ τ 0 = a ∧ τ 1 = b := by
  let τ1 : Equiv.Perm (Fin 5) := Equiv.swap 3 i
  let j' := τ1.symm j
  have hj'3 : j' ≠ 3 := fun h => hij (by have := congrArg τ1 h; simp [j', τ1] at this; exact this.symm)
  let τ2 : Equiv.Perm (Fin 5) := τ1 * Equiv.swap 4 j'
  have h2_3 : τ2 3 = i := by
    simp [τ2, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide : (3:Fin 5) ≠ 4) hj'3.symm, τ1]
  have h2_4 : τ2 4 = j := by simp [τ2, Equiv.Perm.mul_apply, j']
  let a' := τ2.symm a
  have ha'3 : a' ≠ 3 := fun h => hia (by have := congrArg τ2 h; simp [a', h2_3] at this; exact this.symm)
  have ha'4 : a' ≠ 4 := fun h => hja (by have := congrArg τ2 h; simp [a', h2_4] at this; exact this.symm)
  let τ3 : Equiv.Perm (Fin 5) := τ2 * Equiv.swap 0 a'
  have h3_3 : τ3 3 = i := by
    simp [τ3, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide : (3:Fin 5) ≠ 0) ha'3.symm, h2_3]
  have h3_4 : τ3 4 = j := by
    simp [τ3, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide : (4:Fin 5) ≠ 0) ha'4.symm, h2_4]
  have h3_0 : τ3 0 = a := by simp [τ3, Equiv.Perm.mul_apply, a']
  let b' := τ3.symm b
  have hb'3 : b' ≠ 3 := fun h => hib (by have := congrArg τ3 h; simp [b', h3_3] at this; exact this.symm)
  have hb'4 : b' ≠ 4 := fun h => hjb (by have := congrArg τ3 h; simp [b', h3_4] at this; exact this.symm)
  have hb'0 : b' ≠ 0 := fun h => hab (by have := congrArg τ3 h; simp [b', h3_0] at this; exact this.symm)
  let τ4 : Equiv.Perm (Fin 5) := τ3 * Equiv.swap 1 b'
  refine ⟨τ4, ?_, ?_, ?_, ?_⟩
  · simp [τ4, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide : (3:Fin 5) ≠ 1) hb'3.symm, h3_3]
  · simp [τ4, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide : (4:Fin 5) ≠ 1) hb'4.symm, h3_4]
  · simp [τ4, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide : (0:Fin 5) ≠ 1) hb'0.symm, h3_0]
  · simp [τ4, Equiv.Perm.mul_apply, b']

/-- Corollary of Step 3: ANY edge `{i, j}` in `IsOrbit0244 ∨ IsOrbit0334` has NO disjoint
    edge `{a, b}` with any coordinate equal to `4`. -/
lemma no_four_coord_disjoint_from_0244_or_0334 {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5}
    (hB : IsNormalizedZMod5 B) {i j a b : Fin 5}
    (hij : i ≠ j) (hab : a ≠ b) (hia : i ≠ a) (hib : i ≠ b) (hja : j ≠ a) (hjb : j ≠ b)
    (horb : IsOrbit0244 (edgeV B i j) ∨ IsOrbit0334 (edgeV B i j))
    (k0 : Fin 4) (h4 : edgeV B a b k0 = 4) : False := by
  obtain ⟨τ, hτ3, hτ4, hτ0, hτ1⟩ := exists_perm_fin5_quad hij hab hia hib hja hjb
  let B1 := permVertsB B τ
  have hB1 : IsNormalizedZMod5 B1 := hB.permVerts τ
  have horb1 : IsOrbit0244 (edgeV B1 3 4) ∨ IsOrbit0334 (edgeV B1 3 4) := by
    change IsOrbit0244 (edgeV B (τ 3) (τ 4)) ∨ IsOrbit0334 (edgeV B (τ 3) (τ 4))
    rw [hτ3, hτ4]; exact horb
  have h0244_p : ∀ v0 v1 v2 v3 : ZMod 5, IsOrbit0244 ![v0, v1, v2, v3] →
      ∃ π : Equiv.Perm (Fin 4), (fun k => (![v0, v1, v2, v3] : Fin 4 → ZMod 5) (π k)) = ![0, 2, 4, 4] := by decide
  have h0334_p : ∀ v0 v1 v2 v3 : ZMod 5, IsOrbit0334 ![v0, v1, v2, v3] →
      ∃ π : Equiv.Perm (Fin 4), (fun k => (![v0, v1, v2, v3] : Fin 4 → ZMod 5) (π k)) = ![0, 4, 3, 3] := by decide
  have hπ_ex : ∃ π : Equiv.Perm (Fin 4),
      (fun k => edgeV B1 3 4 (π k)) = ![0, 2, 4, 4] ∨
      (fun k => edgeV B1 3 4 (π k)) = ![0, 4, 3, 3] := by
    rcases horb1 with h | h
    · rw [fin4_eta (edgeV B1 3 4)] at h ⊢
      obtain ⟨π, hπ⟩ := h0244_p _ _ _ _ h; exact ⟨π, Or.inl hπ⟩
    · rw [fin4_eta (edgeV B1 3 4)] at h ⊢
      obtain ⟨π, hπ⟩ := h0334_p _ _ _ _ h; exact ⟨π, Or.inr hπ⟩
  obtain ⟨π, hπ⟩ := hπ_ex
  let B2 := reindexB B1 π
  have hB2 : IsNormalizedZMod5 B2 := hB1.reindex π
  have h4' : edgeV B2 0 1 (π.symm k0) = 4 := by
    change edgeV B (τ 0) (τ 1) (π (π.symm k0)) = 4
    rw [hτ0, hτ1, Equiv.apply_symm_apply]; exact h4
  rcases lin_13_triangle_dichotomy hB2 hπ with hA | hB0 | hB1 | hB2_case
  · have hno4 : ∀ k : Fin 4,
        (![0, 0, 0, 0] : Fin 4 → ZMod 5) k ≠ 4 ∧
        (![0, 0, 2, 3] : Fin 4 → ZMod 5) k ≠ 4 ∧
        (![0, 0, 3, 2] : Fin 4 → ZMod 5) k ≠ 4 := by decide
    rcases hA.2.1 with h | h | h <;> rw [h] at h4'
    · exact (hno4 _).1 h4'
    · exact (hno4 _).2.1 h4'
    · exact (hno4 _).2.2 h4'
  · exact no_branchB0 hB2 hB0
  · exact no_branchB0 (hB2.permVerts (Equiv.swap 0 1)) hB1
  · exact no_branchB0 (hB2.permVerts (Equiv.swap 0 2)) hB2_case

/-! ## Section 6: Step 4 — Pure Algebraic `canon(0,0,0)` + Refutation of Branch A (`no_edge_0244`, `no_edge_0334`) -/

/-- Pure 10-line algebraic lemma: if `{0, 1, 2}` is an all-zero triangle with
    3-cycle products `c12 = c21 = ![3, 2, 2, 2]`, then `edgeV B 0 3 0 = 4`. -/
lemma all_zero_3222_forces_v0_eq_4 {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5}
    (hB : IsNormalizedZMod5 B)
    (h01 : edgeV B 0 1 = ![0, 0, 0, 0])
    (h02 : edgeV B 0 2 = ![0, 0, 0, 0])
    (hc21 : (fun k => B k 0 2 * B k 2 1 * B k 1 0) = ![3, 2, 2, 2]) :
    edgeV B 0 3 0 = 4 := by
  let S := starGauge B
  have hS : IsNormalizedZMod5 S := starGauge_isNormalized hB
  have hrow0 : ∀ k j, S k 0 j = 1 := starGauge_row_zero hB
  have hcol0 : ∀ k i, S k i 0 = edgeW S 0 i k := fun k i => by
    dsimp only [S]; rw [starGauge_col_zero hB, starGauge_edgeW hB]
  have hw01 : ∀ k, edgeW S 0 1 k = 4 := fun k => by
    have hk : edgeW B 0 1 k + 1 = 0 := by
      have := congrFun h01 k; fin_cases k <;> exact this
    rw [starGauge_edgeW hB]; exact (by decide : ∀ x : ZMod 5, x + 1 = 0 → x = 4) _ hk
  have hw02 : ∀ k, edgeW S 0 2 k = 4 := fun k => by
    have hk : edgeW B 0 2 k + 1 = 0 := by
      have := congrFun h02 k; fin_cases k <;> exact this
    rw [starGauge_edgeW hB]; exact (by decide : ∀ x : ZMod 5, x + 1 = 0 → x = 4) _ hk
  have hSc21 : ∀ k, S k 0 2 * S k 2 1 * S k 1 0 = (![3, 2, 2, 2] : Fin 4 → ZMod 5) k := fun k => by
    rw [← permProd_cycle3 hS k (by decide) (by decide) (by decide),
        starGauge_permProd hB k _,
        permProd_cycle3 hB k (by decide) (by decide) (by decide)]
    exact congrFun hc21 k
  have hS21 : ∀ k, S k 2 1 = (![2, 3, 3, 3] : Fin 4 → ZMod 5) k := fun k => by
    have h := hSc21 k
    rw [hrow0 k 2, hcol0 k 1, hw01 k, one_mul] at h
    have key : ∀ x y : ZMod 5, x * 4 = y → (y = 3 → x = 2) ∧ (y = 2 → x = 3) := by decide
    fin_cases k
    · exact (key _ _ h).1 rfl
    · exact (key _ _ h).2 rfl
    · exact (key _ _ h).2 rfl
    · exact (key _ _ h).2 rfl
  -- Step A: b32 0 = 4 from (0 3 2) and (0 3 2 1)
  have hsum_b32 : ∑ k : Fin 4, S k 3 2 = 1 := by
    have h := sum_permProd_cycle3 hS (r := 0) (s := 3) (t := 2) (by decide) (by decide) (by decide)
    have h4 : 4 * ∑ k : Fin 4, S k 3 2 = 4 := by
      calc 4 * ∑ k : Fin 4, S k 3 2
          = ∑ k : Fin 4, S k 0 3 * S k 3 2 * S k 2 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
            rw [hrow0 k 3, hcol0 k 2, hw02 k]; ring
        _ = 4 := h
    have key : ∀ x : ZMod 5, 4 * x = 4 → x = 1 := by decide
    exact key _ h4
  have hdot_b32 : 3 * S 0 3 2 + 2 * (S 1 3 2 + S 2 3 2 + S 3 3 2) = 1 := by
    have h := sum_permProd_cycle4 hS (a := 0) (b := 3) (c := 2) (d := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [Fin.sum_univ_four] at h
    have hterm : ∀ k : Fin 4, S k 0 3 * S k 3 2 * S k 2 1 * S k 1 0 =
        (![3, 2, 2, 2] : Fin 4 → ZMod 5) k * S k 3 2 := fun k => by
      have hc := hSc21 k; rw [hrow0 k 2, one_mul] at hc
      rw [hrow0 k 3, one_mul]; calc S k 3 2 * S k 2 1 * S k 1 0 = (S k 2 1 * S k 1 0) * S k 3 2 := by ring
        _ = _ := by rw [hc]
    simp only [hterm] at h
    change 3 * S 0 3 2 + 2 * S 1 3 2 + 2 * S 2 3 2 + 2 * S 3 3 2 = 1 at h
    linear_combination h
  have hb32_0 : S 0 3 2 = 4 := by
    rw [Fin.sum_univ_four] at hsum_b32
    have key : ∀ a b c d : ZMod 5, a + b + c + d = 1 → 3 * a + 2 * (b + c + d) = 1 → a = 4 := by decide
    exact key _ _ _ _ hsum_b32 hdot_b32
  -- Step B: c13 0 = 1 where c13 k = S k 1 3 * edgeW S 0 3 k, from (0 1 3) and (0 2 1 3)
  let c13 : Fin 4 → ZMod 5 := fun k => S k 1 3 * edgeW S 0 3 k
  have hsum_c13 : ∑ k : Fin 4, c13 k = 4 := by
    have h := sum_permProd_cycle3 hS (r := 0) (s := 1) (t := 3) (by decide) (by decide) (by decide)
    rw [← h]; refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [c13]; rw [hrow0 k 1, hcol0 k 3]; ring
  have hdot_c13 : 2 * c13 0 + 3 * (c13 1 + c13 2 + c13 3) = 1 := by
    have h := sum_permProd_cycle4 hS (a := 0) (b := 2) (c := 1) (d := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [Fin.sum_univ_four] at h
    have hterm : ∀ k : Fin 4, S k 0 2 * S k 2 1 * S k 1 3 * S k 3 0 =
        (![2, 3, 3, 3] : Fin 4 → ZMod 5) k * c13 k := fun k => by
      dsimp only [c13]; rw [hrow0 k 2, hcol0 k 3, hS21 k]; ring
    simp only [hterm] at h
    change 2 * c13 0 + 3 * c13 1 + 3 * c13 2 + 3 * c13 3 = 1 at h
    linear_combination h
  have hc13_0 : c13 0 = 1 := by
    rw [Fin.sum_univ_four] at hsum_c13
    have key : ∀ a b c d : ZMod 5, a + b + c + d = 4 → 2 * a + 3 * (b + c + d) = 1 → a = 1 := by decide
    exact key _ _ _ _ hsum_c13 hdot_c13
  -- Step C: u 0 = 3 where u k = S k 1 3 * S k 3 2, from (0 1 3 2) and (1 3 2)
  let u : Fin 4 → ZMod 5 := fun k => S k 1 3 * S k 3 2
  have hsum_u : ∑ k : Fin 4, u k = 4 := by
    have h := sum_permProd_cycle4 hS (a := 0) (b := 1) (c := 3) (d := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h4 : 4 * ∑ k : Fin 4, u k = 1 := by
      rw [Finset.mul_sum, ← h]; refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [u]; rw [hrow0 k 1, hcol0 k 2, hw02 k]; ring
    have key : ∀ x : ZMod 5, 4 * x = 1 → x = 4 := by decide
    exact key _ h4
  have hdot_u : 2 * u 0 + 3 * (u 1 + u 2 + u 3) = 4 := by
    have h := sum_permProd_cycle3 hS (r := 1) (s := 3) (t := 2) (by decide) (by decide) (by decide)
    rw [Fin.sum_univ_four] at h
    have hterm : ∀ k : Fin 4, S k 1 3 * S k 3 2 * S k 2 1 =
        (![2, 3, 3, 3] : Fin 4 → ZMod 5) k * u k := fun k => by
      dsimp only [u]; rw [hS21 k]; ring
    simp only [hterm] at h
    change 2 * u 0 + 3 * u 1 + 3 * u 2 + 3 * u 3 = 4 at h
    linear_combination h
  have hu_0 : u 0 = 3 := by
    rw [Fin.sum_univ_four] at hsum_u
    have key : ∀ a b c d : ZMod 5, a + b + c + d = 4 → 2 * a + 3 * (b + c + d) = 4 → a = 3 := by decide
    exact key _ _ _ _ hsum_u hdot_u
  -- Step D: u 0 * edgeW S 0 3 0 = c13 0 * S 0 3 2 => 3 * edgeW S 0 3 0 = 4 => edgeW S 0 3 0 = 3
  have hprod : 3 * edgeW S 0 3 0 = 4 := by
    calc 3 * edgeW S 0 3 0 = u 0 * edgeW S 0 3 0 := by rw [hu_0]
      _ = c13 0 * S 0 3 2 := by dsimp only [u, c13]; ring
      _ = 1 * 4 := by rw [hc13_0, hb32_0]
      _ = 4 := by decide
  have hw03_0 : edgeW B 0 3 0 = 3 := by
    rw [← starGauge_edgeW hB]
    have key : ∀ x : ZMod 5, 3 * x = 4 → x = 3 := by decide
    exact key _ hprod
  unfold edgeV; rw [hw03_0]; decide

/-! ### Non-all-zero Branch A certificates (4 tiny `decide` theorems) -/

private theorem checkPinned_branchA_001 :
    checkPinned (4, 4, 4, 4) (4, 4, 4, 4) (4, 4, 1, 2) (3, 2, 2, 2) (3, 2, 3, 1) true
      (fun _ _ _ => false) = true := by decide

private theorem checkPinned_branchA_011 :
    checkPinned (4, 4, 4, 4) (4, 4, 1, 2) (4, 4, 1, 2) (3, 2, 3, 1) (3, 2, 3, 1) true
      (fun _ _ _ => false) = true := by decide

private theorem checkPinned_branchA_012a :
    checkPinned (4, 4, 4, 4) (4, 4, 1, 2) (4, 4, 2, 1) (3, 2, 1, 3) (3, 2, 3, 1) true
      (fun _ _ _ => false) = true := by decide

private theorem checkPinned_branchA_012b :
    checkPinned (4, 4, 4, 4) (4, 4, 1, 2) (4, 4, 2, 1) (3, 2, 3, 1) (3, 2, 1, 3) true
      (fun _ _ _ => false) = true := by decide

private lemma branchA_c_000_kernel : ∀ c2 c3 d2 d3 : ZMod 5,
    c2 ≠ 0 → c3 ≠ 0 → d2 ≠ 0 → d3 ≠ 0 →
    c2 + c3 = 4 → d2 + d3 = 4 → c2 * d2 = 4 → c3 * d3 = 4 →
    c2 = 2 ∧ c3 = 2 ∧ d2 = 2 ∧ d3 = 2 := by decide

private lemma branchA_c_001_kernel : ∀ c2 c3 d2 d3 : ZMod 5,
    c2 ≠ 0 → c3 ≠ 0 → d2 ≠ 0 → d3 ≠ 0 →
    c2 + c3 = 4 → d2 + d3 = 4 → c2 * d2 = 1 → c3 * d3 = 2 →
    (c2 = 2 ∧ c3 = 2 ∧ d2 = 3 ∧ d3 = 1) ∨ (c2 = 3 ∧ c3 = 1 ∧ d2 = 2 ∧ d3 = 2) := by decide

private lemma branchA_c_011_kernel : ∀ c2 c3 d2 d3 : ZMod 5,
    c2 ≠ 0 → c3 ≠ 0 → d2 ≠ 0 → d3 ≠ 0 →
    c2 + c3 = 4 → d2 + d3 = 4 → c2 * d2 = 4 → c3 * d3 = 1 →
    c2 = 3 ∧ c3 = 1 ∧ d2 = 3 ∧ d3 = 1 := by decide

private lemma branchA_c_012_kernel : ∀ c2 c3 d2 d3 : ZMod 5,
    c2 ≠ 0 → c3 ≠ 0 → d2 ≠ 0 → d3 ≠ 0 →
    c2 + c3 = 4 → d2 + d3 = 4 → c2 * d2 = 3 → c3 * d3 = 3 →
    (c2 = 1 ∧ c3 = 3 ∧ d2 = 3 ∧ d3 = 1) ∨ (c2 = 3 ∧ c3 = 1 ∧ d2 = 1 ∧ d3 = 3) := by decide

private lemma vrem_v0_eq_4_orb_kernel : ∀ v1 v2 v3 : ZMod 5,
    InVRem ![4, v1, v2, v3] → IsOrbit0244 ![4, v1, v2, v3] ∨ IsOrbit0334 ![4, v1, v2, v3] := by
  decide

private lemma IsBranchA.swap01 {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hA : IsBranchA B) :
    IsBranchA (permVertsB B (Equiv.swap 0 1)) := by
  obtain ⟨hz, hA01, hA02, hA12, hc0, hd0, hc1, hd1, hs1, hs2⟩ := hA
  refine ⟨?_, ?_, hA12, hA02, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change edgeV B 1 0 = _ ∨ edgeV B 1 2 = _ ∨ edgeV B 0 2 = _
    rw [edgeV_comm B 1 0]; exact hz.elim Or.inl (fun h => h.elim (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl))
  · change _ ; rw [show edgeV (permVertsB B (Equiv.swap 0 1)) 0 1 = edgeV B 0 1 from edgeV_comm B 1 0]; exact hA01
  · change B 0 1 0 * B 0 0 2 * B 0 2 1 = 3; linear_combination hd0
  · change B 0 1 2 * B 0 2 0 * B 0 0 1 = 3; linear_combination hc0
  · change B 1 1 0 * B 1 0 2 * B 1 2 1 = 2; linear_combination hd1
  · change B 1 1 2 * B 1 2 0 * B 1 0 1 = 2; linear_combination hc1
  · change B 2 1 0 * B 2 0 2 * B 2 2 1 + B 3 1 0 * B 3 0 2 * B 3 2 1 = 4; linear_combination hs2
  · change B 2 1 2 * B 2 2 0 * B 2 0 1 + B 3 1 2 * B 3 2 0 * B 3 0 1 = 4; linear_combination hs1

private lemma IsBranchA.swap12 {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hA : IsBranchA B) :
    IsBranchA (permVertsB B (Equiv.swap 1 2)) := by
  obtain ⟨hz, hA01, hA02, hA12, hc0, hd0, hc1, hd1, hs1, hs2⟩ := hA
  refine ⟨?_, hA02, hA01, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change edgeV B 0 2 = _ ∨ edgeV B 0 1 = _ ∨ edgeV B 2 1 = _
    rw [edgeV_comm B 2 1]; exact hz.elim (Or.inr ∘ Or.inl) (fun h => h.elim Or.inl (Or.inr ∘ Or.inr))
  · change _ ; rw [show edgeV (permVertsB B (Equiv.swap 1 2)) 1 2 = edgeV B 1 2 from edgeV_comm B 2 1]; exact hA12
  · change B 0 0 2 * B 0 2 1 * B 0 1 0 = 3; linear_combination hd0
  · change B 0 0 1 * B 0 1 2 * B 0 2 0 = 3; linear_combination hc0
  · change B 1 0 2 * B 1 2 1 * B 1 1 0 = 2; linear_combination hd1
  · change B 1 0 1 * B 1 1 2 * B 1 2 0 = 2; linear_combination hc1
  · change B 2 0 2 * B 2 2 1 * B 2 1 0 + B 3 0 2 * B 3 2 1 * B 3 1 0 = 4; linear_combination hs2
  · change B 2 0 1 * B 2 1 2 * B 2 2 0 + B 3 0 1 * B 3 1 2 * B 3 2 0 = 4; linear_combination hs1

private lemma IsBranchA.swap02 {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hA : IsBranchA B) :
    IsBranchA (permVertsB B (Equiv.swap 0 2)) := by
  obtain ⟨hz, hA01, hA02, hA12, hc0, hd0, hc1, hd1, hs1, hs2⟩ := hA
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change edgeV B 2 1 = _ ∨ edgeV B 2 0 = _ ∨ edgeV B 1 0 = _
    rw [edgeV_comm B 2 1, edgeV_comm B 2 0, edgeV_comm B 1 0]
    exact hz.elim (Or.inr ∘ Or.inr) (fun h => h.elim (Or.inr ∘ Or.inl) Or.inl)
  · change _ ; rw [show edgeV (permVertsB B (Equiv.swap 0 2)) 0 1 = edgeV B 1 2 from edgeV_comm B 2 1]; exact hA12
  · change _ ; rw [show edgeV (permVertsB B (Equiv.swap 0 2)) 0 2 = edgeV B 0 2 from edgeV_comm B 2 0]; exact hA02
  · change _ ; rw [show edgeV (permVertsB B (Equiv.swap 0 2)) 1 2 = edgeV B 0 1 from edgeV_comm B 1 0]; exact hA01
  · change B 0 2 1 * B 0 1 0 * B 0 0 2 = 3; linear_combination hd0
  · change B 0 2 0 * B 0 0 1 * B 0 1 2 = 3; linear_combination hc0
  · change B 1 2 1 * B 1 1 0 * B 1 0 2 = 2; linear_combination hd1
  · change B 1 2 0 * B 1 0 1 * B 1 1 2 = 2; linear_combination hc1
  · change B 2 2 1 * B 2 1 0 * B 2 0 2 + B 3 2 1 * B 3 1 0 * B 3 0 2 = 4; linear_combination hs2
  · change B 2 2 0 * B 2 0 1 * B 2 1 2 + B 3 2 0 * B 3 0 1 * B 3 1 2 = 4; linear_combination hs1

private lemma IsBranchA.swapCoord23 {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hA : IsBranchA B) :
    IsBranchA (reindexB B (Equiv.swap 2 3)) := by
  let π : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  obtain ⟨hz, hA01, hA02, hA12, hc0, hd0, hc1, hd1, hs1, hs2⟩ := hA
  have sw0 : ∀ v : Fin 4 → ZMod 5, v = ![0, 0, 0, 0] → (fun k => v (π k)) = ![0, 0, 0, 0] := by
    rintro v rfl; funext k; fin_cases k <;> decide
  have swA : ∀ v : Fin 4 → ZMod 5,
      (v = ![0, 0, 0, 0] ∨ v = ![0, 0, 2, 3] ∨ v = ![0, 0, 3, 2]) →
      ((fun k => v (π k)) = ![0, 0, 0, 0] ∨ (fun k => v (π k)) = ![0, 0, 2, 3] ∨
       (fun k => v (π k)) = ![0, 0, 3, 2]) := by
    rintro v (rfl | rfl | rfl)
    · left; funext k; fin_cases k <;> decide
    · right; right; funext k; fin_cases k <;> decide
    · right; left; funext k; fin_cases k <;> decide
  refine ⟨?_, swA _ hA01, swA _ hA02, swA _ hA12, hc0, hd0, hc1, hd1,
          by simpa [reindexB, π, add_comm] using hs1,
          by simpa [reindexB, π, add_comm] using hs2⟩
  rcases hz with h | h | h
  · exact Or.inl (sw0 _ h)
  · exact Or.inr (Or.inl (sw0 _ h))
  · exact Or.inr (Or.inr (sw0 _ h))

/-- **Step 4 (`no_branchA`):** No normalized `K_5` family can realize `IsBranchA`. -/
theorem no_branchA {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5}
    (hB : IsNormalizedZMod5 B) (hA : IsBranchA B) : False := by
  -- Helper: canonical edgeV B 0 1 = 0, edgeV B 0 2 ∈ {0, 0023}, edgeV B 1 2 ∈ {0, 0023, 0032}
  have core : ∀ {C : Fin 4 → Fin 5 → Fin 5 → ZMod 5}, IsNormalizedZMod5 C → IsBranchA C →
      edgeV C 0 1 = ![0, 0, 0, 0] →
      ((edgeV C 0 2 = ![0, 0, 0, 0] ∧ edgeV C 1 2 = ![0, 0, 0, 0]) ∨
       (edgeV C 0 2 = ![0, 0, 0, 0] ∧ edgeV C 1 2 = ![0, 0, 2, 3]) ∨
       (edgeV C 0 2 = ![0, 0, 2, 3] ∧ edgeV C 1 2 = ![0, 0, 2, 3]) ∨
       (edgeV C 0 2 = ![0, 0, 2, 3] ∧ edgeV C 1 2 = ![0, 0, 3, 2])) → False := by
    intro C hC hCA h01 hcases
    obtain ⟨_, _, _, _, hc0, hd0, hc1, hd1, hsc23, hsd23⟩ := hCA
    have hw01 := edgeW_eq_of_edgeV h01
    have ht01 : toV4 (edgeW C 0 1) = (4, 4, 4, 4) := by
      unfold toV4; rw [hw01.1, hw01.2.1, hw01.2.2.1, hw01.2.2.2]; decide
    have hT2 := isS3Tuple_of_normalized hC 2 0 1 2
    have hT3 := isS3Tuple_of_normalized hC 3 0 1 2
    have run_false : ∀ {D : Fin 4 → Fin 5 → Fin 5 → ZMod 5}, IsNormalizedZMod5 D →
        checkPinned (toV4 (edgeW D 0 1)) (toV4 (edgeW D 0 2)) (toV4 (edgeW D 1 2))
          (toV4 (fun k => D k 0 1 * D k 1 2 * D k 2 0))
          (toV4 (fun k => D k 0 2 * D k 2 1 * D k 1 0)) true (fun _ _ _ => false) = true →
        False := fun hD hck => by
      have h := pinned_K4_sound hD true (fun _ i j hij => no_edge_2233 hD hij) (fun _ _ _ => false) hck
      cases h
    rcases hcases with ⟨h02, h12⟩ | ⟨h02, h12⟩ | ⟨h02, h12⟩ | ⟨h02, h12⟩
    · -- Case (0, 0, 0): pure algebraic refutation!
      have hw02 := edgeW_eq_of_edgeV h02
      have hw12 := edgeW_eq_of_edgeV h12
      have hp2 : (C 2 0 1 * C 2 1 2 * C 2 2 0) * (C 2 0 2 * C 2 2 1 * C 2 1 0) = 4 := by
        rw [← hT2.2.2.2.2.2]; change edgeW C 0 1 2 * edgeW C 0 2 2 * edgeW C 1 2 2 = 4
        rw [hw01.2.2.1, hw02.2.2.1, hw12.2.2.1]; decide
      have hp3 : (C 3 0 1 * C 3 1 2 * C 3 2 0) * (C 3 0 2 * C 3 2 1 * C 3 1 0) = 4 := by
        rw [← hT3.2.2.2.2.2]; change edgeW C 0 1 3 * edgeW C 0 2 3 * edgeW C 1 2 3 = 4
        rw [hw01.2.2.2, hw02.2.2.2, hw12.2.2.2]; decide
      obtain ⟨c2, c3, d2, d3⟩ := branchA_c_000_kernel _ _ _ _
        hT2.2.2.2.1 hT3.2.2.2.1 hT2.2.2.2.2.1 hT3.2.2.2.2.1 hsc23 hsd23 hp2 hp3
      have hfc12 : (fun k => C k 0 1 * C k 1 2 * C k 2 0) = ![3, 2, 2, 2] := by
        funext k; fin_cases k <;> simp [hc0, hc1, c2, c3]
      have hfc21 : (fun k => C k 0 2 * C k 2 1 * C k 1 0) = ![3, 2, 2, 2] := by
        funext k; fin_cases k <;> simp [hd0, hd1, d2, d3]
      -- edgeV C 0 3 0 = 4
      have hv03_0 : edgeV C 0 3 0 = 4 := all_zero_3222_forces_v0_eq_4 hC h01 h02 hfc21
      -- edgeV C 1 4 0 = 4 by swapping 0 <-> 1 and 3 <-> 4
      let τ : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 3 4
      have hv14_0 : edgeV C 1 4 0 = 4 := by
        have h := all_zero_3222_forces_v0_eq_4 (hC.permVerts τ)
          (by change edgeV C 1 0 = _; rw [edgeV_comm]; exact h01)
          (by change edgeV C 1 2 = _; exact h12)
          (by funext k; change C k 1 2 * C k 2 0 * C k 0 1 = _
              have := congrFun hfc12 k; linear_combination this)
        exact h
      have horb03 : IsOrbit0244 (edgeV C 0 3) ∨ IsOrbit0334 (edgeV C 0 3) := by
        have hr := edgeV_inVRem hC (by decide : (0 : Fin 5) ≠ 3)
        rw [fin4_eta (edgeV C 0 3), hv03_0] at hr ⊢
        exact vrem_v0_eq_4_orb_kernel _ _ _ hr
      exact no_four_coord_disjoint_from_0244_or_0334 hC (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) horb03 0 hv14_0
    · -- Case (0, 0, 1): 1 certificate (swap vertices 1 <-> 2 for the reversed c12/c21!)
      have hw02 := edgeW_eq_of_edgeV h02
      have hw12 := edgeW_eq_of_edgeV h12
      have ht02 : toV4 (edgeW C 0 2) = (4, 4, 4, 4) := by
        unfold toV4; rw [hw02.1, hw02.2.1, hw02.2.2.1, hw02.2.2.2]; decide
      have ht12 : toV4 (edgeW C 1 2) = (4, 4, 1, 2) := by
        unfold toV4; rw [hw12.1, hw12.2.1, hw12.2.2.1, hw12.2.2.2]; decide
      have hp2 : (C 2 0 1 * C 2 1 2 * C 2 2 0) * (C 2 0 2 * C 2 2 1 * C 2 1 0) = 1 := by
        rw [← hT2.2.2.2.2.2]; change edgeW C 0 1 2 * edgeW C 0 2 2 * edgeW C 1 2 2 = 1
        rw [hw01.2.2.1, hw02.2.2.1, hw12.2.2.1]; decide
      have hp3 : (C 3 0 1 * C 3 1 2 * C 3 2 0) * (C 3 0 2 * C 3 2 1 * C 3 1 0) = 2 := by
        rw [← hT3.2.2.2.2.2]; change edgeW C 0 1 3 * edgeW C 0 2 3 * edgeW C 1 2 3 = 2
        rw [hw01.2.2.2, hw02.2.2.2, hw12.2.2.2]; decide
      rcases branchA_c_001_kernel _ _ _ _
        hT2.2.2.2.1 hT3.2.2.2.1 hT2.2.2.2.2.1 hT3.2.2.2.2.1 hsc23 hsd23 hp2 hp3 with
        ⟨c2, c3, d2, d3⟩ | ⟨c2, c3, d2, d3⟩
      · apply run_false hC; rw [ht01, ht02, ht12]
        have htc : toV4 (fun k => C k 0 1 * C k 1 2 * C k 2 0) = (3, 2, 2, 2) := by
          dsimp only [toV4]; rw [hc0, hc1, c2, c3]; decide
        have htd : toV4 (fun k => C k 0 2 * C k 2 1 * C k 1 0) = (3, 2, 3, 1) := by
          dsimp only [toV4]; rw [hd0, hd1, d2, d3]; decide
        rw [htc, htd]; exact checkPinned_branchA_001
      · let D := permVertsB C (Equiv.swap 1 2)
        apply run_false (hC.permVerts (Equiv.swap 1 2))
        have hD01 : toV4 (edgeW D 0 1) = (4, 4, 4, 4) := by
          change toV4 (edgeW C 0 2) = _; exact ht02
        have hD02 : toV4 (edgeW D 0 2) = (4, 4, 4, 4) := by
          change toV4 (edgeW C 0 1) = _; exact ht01
        have hD12 : toV4 (edgeW D 1 2) = (4, 4, 1, 2) := by
          change toV4 (edgeW C 2 1) = _; rw [edgeW_comm]; exact ht12
        have hDc : toV4 (fun k => D k 0 1 * D k 1 2 * D k 2 0) = (3, 2, 2, 2) := by
          change toV4 (fun k => C k 0 2 * C k 2 1 * C k 1 0) = _
          dsimp only [toV4]; rw [hd0, hd1, d2, d3]; decide
        have hDd : toV4 (fun k => D k 0 2 * D k 2 1 * D k 1 0) = (3, 2, 3, 1) := by
          change toV4 (fun k => C k 0 1 * C k 1 2 * C k 2 0) = _
          dsimp only [toV4]; rw [hc0, hc1, c2, c3]; decide
        rw [hD01, hD02, hD12, hDc, hDd]; exact checkPinned_branchA_001
    · -- Case (0, 1, 1)
      have hw02 := edgeW_eq_of_edgeV h02
      have hw12 := edgeW_eq_of_edgeV h12
      have hp2 : (C 2 0 1 * C 2 1 2 * C 2 2 0) * (C 2 0 2 * C 2 2 1 * C 2 1 0) = 4 := by
        rw [← hT2.2.2.2.2.2]; change edgeW C 0 1 2 * edgeW C 0 2 2 * edgeW C 1 2 2 = 4
        rw [hw01.2.2.1, hw02.2.2.1, hw12.2.2.1]; decide
      have hp3 : (C 3 0 1 * C 3 1 2 * C 3 2 0) * (C 3 0 2 * C 3 2 1 * C 3 1 0) = 1 := by
        rw [← hT3.2.2.2.2.2]; change edgeW C 0 1 3 * edgeW C 0 2 3 * edgeW C 1 2 3 = 1
        rw [hw01.2.2.2, hw02.2.2.2, hw12.2.2.2]; decide
      obtain ⟨c2, c3, d2, d3⟩ := branchA_c_011_kernel _ _ _ _
        hT2.2.2.2.1 hT3.2.2.2.1 hT2.2.2.2.2.1 hT3.2.2.2.2.1 hsc23 hsd23 hp2 hp3
      apply run_false hC; rw [ht01]
      have ht02 : toV4 (edgeW C 0 2) = (4, 4, 1, 2) := by
        dsimp only [toV4]; rw [hw02.1, hw02.2.1, hw02.2.2.1, hw02.2.2.2]; decide
      have ht12 : toV4 (edgeW C 1 2) = (4, 4, 1, 2) := by
        dsimp only [toV4]; rw [hw12.1, hw12.2.1, hw12.2.2.1, hw12.2.2.2]; decide
      have htc : toV4 (fun k => C k 0 1 * C k 1 2 * C k 2 0) = (3, 2, 3, 1) := by
        dsimp only [toV4]; rw [hc0, hc1, c2, c3]; decide
      have htd : toV4 (fun k => C k 0 2 * C k 2 1 * C k 1 0) = (3, 2, 3, 1) := by
        dsimp only [toV4]; rw [hd0, hd1, d2, d3]; decide
      rw [ht02, ht12, htc, htd]; exact checkPinned_branchA_011
    · -- Case (0, 1, 2)
      have hw02 := edgeW_eq_of_edgeV h02
      have hw12 := edgeW_eq_of_edgeV h12
      have ht02 : toV4 (edgeW C 0 2) = (4, 4, 1, 2) := by
        dsimp only [toV4]; rw [hw02.1, hw02.2.1, hw02.2.2.1, hw02.2.2.2]; decide
      have ht12 : toV4 (edgeW C 1 2) = (4, 4, 2, 1) := by
        dsimp only [toV4]; rw [hw12.1, hw12.2.1, hw12.2.2.1, hw12.2.2.2]; decide
      have hp2 : (C 2 0 1 * C 2 1 2 * C 2 2 0) * (C 2 0 2 * C 2 2 1 * C 2 1 0) = 3 := by
        rw [← hT2.2.2.2.2.2]; change edgeW C 0 1 2 * edgeW C 0 2 2 * edgeW C 1 2 2 = 3
        rw [hw01.2.2.1, hw02.2.2.1, hw12.2.2.1]; decide
      have hp3 : (C 3 0 1 * C 3 1 2 * C 3 2 0) * (C 3 0 2 * C 3 2 1 * C 3 1 0) = 3 := by
        rw [← hT3.2.2.2.2.2]; change edgeW C 0 1 3 * edgeW C 0 2 3 * edgeW C 1 2 3 = 3
        rw [hw01.2.2.2, hw02.2.2.2, hw12.2.2.2]; decide
      rcases branchA_c_012_kernel _ _ _ _
        hT2.2.2.2.1 hT3.2.2.2.1 hT2.2.2.2.2.1 hT3.2.2.2.2.1 hsc23 hsd23 hp2 hp3 with
        ⟨c2, c3, d2, d3⟩ | ⟨c2, c3, d2, d3⟩
      · apply run_false hC; rw [ht01, ht02, ht12]
        have htc : toV4 (fun k => C k 0 1 * C k 1 2 * C k 2 0) = (3, 2, 1, 3) := by
          dsimp only [toV4]; rw [hc0, hc1, c2, c3]; decide
        have htd : toV4 (fun k => C k 0 2 * C k 2 1 * C k 1 0) = (3, 2, 3, 1) := by
          dsimp only [toV4]; rw [hd0, hd1, d2, d3]; decide
        rw [htc, htd]; exact checkPinned_branchA_012a
      · apply run_false hC; rw [ht01, ht02, ht12]
        have htc : toV4 (fun k => C k 0 1 * C k 1 2 * C k 2 0) = (3, 2, 3, 1) := by
          dsimp only [toV4]; rw [hc0, hc1, c2, c3]; decide
        have htd : toV4 (fun k => C k 0 2 * C k 2 1 * C k 1 0) = (3, 2, 1, 3) := by
          dsimp only [toV4]; rw [hd0, hd1, d2, d3]; decide
        rw [htc, htd]; exact checkPinned_branchA_012b
  -- Reduce arbitrary IsBranchA B to edgeV 0 1 = 0, then normalize (02, 12) into the 4 canonical cases
  have with_01_zero : ∀ {C : Fin 4 → Fin 5 → Fin 5 → ZMod 5}, IsNormalizedZMod5 C → IsBranchA C →
      edgeV C 0 1 = ![0, 0, 0, 0] → False := by
    intro C hC hCA h01
    have sw23_0 : ∀ {v : Fin 4 → ZMod 5}, v = ![0, 0, 0, 0] →
        (fun k => v (Equiv.swap (2 : Fin 4) 3 k)) = ![0, 0, 0, 0] := by
      rintro v rfl; funext k; fin_cases k <;> decide
    have sw23_1 : ∀ {v : Fin 4 → ZMod 5}, v = ![0, 0, 3, 2] →
        (fun k => v (Equiv.swap (2 : Fin 4) 3 k)) = ![0, 0, 2, 3] := by
      rintro v rfl; funext k; fin_cases k <;> decide
    have sw23_2 : ∀ {v : Fin 4 → ZMod 5}, v = ![0, 0, 2, 3] →
        (fun k => v (Equiv.swap (2 : Fin 4) 3 k)) = ![0, 0, 3, 2] := by
      rintro v rfl; funext k; fin_cases k <;> decide
    rcases hCA.2.2.1 with h02 | h02 | h02 <;> rcases hCA.2.2.2.1 with h12 | h12 | h12
    · exact core hC hCA h01 (Or.inl ⟨h02, h12⟩)
    · exact core hC hCA h01 (Or.inr (Or.inl ⟨h02, h12⟩))
    · exact core (hC.reindex (Equiv.swap 2 3)) hCA.swapCoord23 (sw23_0 h01)
        (Or.inr (Or.inl ⟨sw23_0 h02, sw23_1 h12⟩))
    · exact core (hC.permVerts (Equiv.swap 0 1)) hCA.swap01
        (by change edgeV C 1 0 = _; rw [edgeV_comm]; exact h01)
        (Or.inr (Or.inl ⟨by change edgeV C 1 2 = _; exact h12, by change edgeV C 0 2 = _; exact h02⟩))
    · exact core hC hCA h01 (Or.inr (Or.inr (Or.inl ⟨h02, h12⟩)))
    · exact core hC hCA h01 (Or.inr (Or.inr (Or.inr ⟨h02, h12⟩)))
    · exact core ((hC.permVerts (Equiv.swap 0 1)).reindex (Equiv.swap 2 3))
        hCA.swap01.swapCoord23
        (sw23_0 (by change edgeV C 1 0 = _; rw [edgeV_comm]; exact h01))
        (Or.inr (Or.inl ⟨sw23_0 (by change edgeV C 1 2 = _; exact h12),
                         sw23_1 (by change edgeV C 0 2 = _; exact h02)⟩))
    · exact core (hC.reindex (Equiv.swap 2 3)) hCA.swapCoord23 (sw23_0 h01)
        (Or.inr (Or.inr (Or.inr ⟨sw23_1 h02, sw23_2 h12⟩)))
    · exact core (hC.reindex (Equiv.swap 2 3)) hCA.swapCoord23 (sw23_0 h01)
        (Or.inr (Or.inr (Or.inl ⟨sw23_1 h02, sw23_1 h12⟩)))
  rcases hA.1 with h01 | h02 | h12
  · exact with_01_zero hB hA h01
  · exact with_01_zero (hB.permVerts (Equiv.swap 1 2)) hA.swap12
      (by change edgeV B 0 2 = _; exact h02)
  · exact with_01_zero (hB.permVerts (Equiv.swap 0 2)) hA.swap02
      (by change edgeV B 2 1 = _; rw [edgeV_comm]; exact h12)

/-- **Combined Step 4:** No edge of a normalized `ZMod 5` family lies in `IsOrbit0244` or
    `IsOrbit0334`. -/
theorem no_edge_0244_or_0334 {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    {i j : Fin 5} (hij : i ≠ j) :
    ¬ IsOrbit0244 (edgeV B i j) ∧ ¬ IsOrbit0334 (edgeV B i j) := by
  have kill : (IsOrbit0244 (edgeV B i j) ∨ IsOrbit0334 (edgeV B i j)) → False := by
    intro horb
    obtain ⟨τ, hτ3, hτ4⟩ := exists_perm_fin5_pair hij
    let B1 := permVertsB B τ
    have hB1 : IsNormalizedZMod5 B1 := hB.permVerts τ
    have horb1 : IsOrbit0244 (edgeV B1 3 4) ∨ IsOrbit0334 (edgeV B1 3 4) := by
      change IsOrbit0244 (edgeV B (τ 3) (τ 4)) ∨ IsOrbit0334 (edgeV B (τ 3) (τ 4))
      rw [hτ3, hτ4]; exact horb
    have h0244_p : ∀ v0 v1 v2 v3 : ZMod 5, IsOrbit0244 ![v0, v1, v2, v3] →
        ∃ π : Equiv.Perm (Fin 4), (fun k => (![v0, v1, v2, v3] : Fin 4 → ZMod 5) (π k)) = ![0, 2, 4, 4] := by decide
    have h0334_p : ∀ v0 v1 v2 v3 : ZMod 5, IsOrbit0334 ![v0, v1, v2, v3] →
        ∃ π : Equiv.Perm (Fin 4), (fun k => (![v0, v1, v2, v3] : Fin 4 → ZMod 5) (π k)) = ![0, 4, 3, 3] := by decide
    have hπ_ex : ∃ π : Equiv.Perm (Fin 4),
        (fun k => edgeV B1 3 4 (π k)) = ![0, 2, 4, 4] ∨
        (fun k => edgeV B1 3 4 (π k)) = ![0, 4, 3, 3] := by
      rcases horb1 with h | h
      · rw [fin4_eta (edgeV B1 3 4)] at h ⊢
        obtain ⟨π, hπ⟩ := h0244_p _ _ _ _ h; exact ⟨π, Or.inl hπ⟩
      · rw [fin4_eta (edgeV B1 3 4)] at h ⊢
        obtain ⟨π, hπ⟩ := h0334_p _ _ _ _ h; exact ⟨π, Or.inr hπ⟩
    obtain ⟨π, hπ⟩ := hπ_ex
    let B2 := reindexB B1 π
    have hB2 : IsNormalizedZMod5 B2 := hB1.reindex π
    rcases lin_13_triangle_dichotomy hB2 hπ with hA | hB0 | hB1 | hB2_case
    · exact no_branchA hB2 hA
    · exact no_branchB0 hB2 hB0
    · exact no_branchB0 (hB2.permVerts (Equiv.swap 0 1)) hB1
    · exact no_branchB0 (hB2.permVerts (Equiv.swap 0 2)) hB2_case
  exact ⟨fun h => kill (Or.inl h), fun h => kill (Or.inr h)⟩

theorem no_edge_0244 {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    {i j : Fin 5} (hij : i ≠ j) : ¬ IsOrbit0244 (edgeV B i j) :=
  (no_edge_0244_or_0334 hB hij).1

theorem no_edge_0334 {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    {i j : Fin 5} (hij : i ≠ j) : ¬ IsOrbit0334 (edgeV B i j) :=
  (no_edge_0244_or_0334 hB hij).2

/-- Every normalized `ZMod 5` family on `K_5` must lie in the pure `{0000, 0023}` regime. -/
theorem normalized_implies_pureRegime {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5}
    (hB : IsNormalizedZMod5 B) : PureRegime B := by
  intro i j hij
  rcases vrem_orbit_classification (edgeV B i j) (edgeV_inVRem hB hij) with h0 | h23 | h0244 | h0334 | h2233
  · exact Or.inl h0
  · exact Or.inr h23
  · exact absurd h0244 (no_edge_0244 hB hij)
  · exact absurd h0334 (no_edge_0334 hB hij)
  · exact absurd h2233 (no_edge_2233 hB hij)

/-! ## Section 7: Self-Contained `2ns` Pure-Regime Closure & Main Theorem `normalized_false` (G1) -/

def Compl (u v : Fin 4 → ZMod 5) : Prop := ∀ k, (u k = 0) ↔ (v k ≠ 0)

instance (u v : Fin 4 → ZMod 5) : Decidable (Compl u v) := by unfold Compl; infer_instance

lemma Compl.trans {u v w : Fin 4 → ZMod 5} (h1 : Compl u v) (h2 : Compl v w) :
    ∀ k, (u k = 0) ↔ (w k = 0) := fun k => by have := h1 k; have := h2 k; tauto

lemma Compl.not_same {u v : Fin 4 → ZMod 5} (h : Compl u v)
    (hs : ∀ k, (u k = 0) ↔ (v k = 0)) : False := by have := h 0; have := hs 0; tauto

private lemma orbit0023_sum_kernel : ∀ a b c d : ZMod 5,
    IsOrbit0023 ![a, b, c, d] → a + b + c + d = 0 := by decide

private lemma orbit0023_coords_kernel : ∀ a b c d : ZMod 5,
    IsOrbit0023 ![a, b, c, d] → ∃ p q : Fin 4,
      (![a, b, c, d] : Fin 4 → ZMod 5) p = 2 ∧ (![a, b, c, d] : Fin 4 → ZMod 5) q = 3 ∧
      ∀ k, k ≠ p → k ≠ q → (![a, b, c, d] : Fin 4 → ZMod 5) k = 0 := by decide

private lemma orbit0023_eq_zero_kernel : ∀ a b c d : ZMod 5,
    IsOrbit0023 ![a, b, c, d] → ∀ p q : Fin 4, p ≠ q →
      (![a, b, c, d] : Fin 4 → ZMod 5) p = (![a, b, c, d] : Fin 4 → ZMod 5) q →
      (![a, b, c, d] : Fin 4 → ZMod 5) p = 0 ∧
      ∀ k, k ≠ p → k ≠ q → (![a, b, c, d] : Fin 4 → ZMod 5) k ≠ 0 := by decide

private lemma orbit0023_sum {u : Fin 4 → ZMod 5} (hu : IsOrbit0023 u) : ∑ k, u k = 0 := by
  rw [Fin.sum_univ_four]; rw [fin4_eta u] at hu; exact orbit0023_sum_kernel _ _ _ _ hu

private lemma orth_0023_compl {u v : Fin 4 → ZMod 5} (hu : IsOrbit0023 u) (hv : IsOrbit0023 v)
    (horth : ∑ k, u k * v k = 0) : Compl u v := by
  obtain ⟨p, q, hp, hq, hr⟩ : ∃ p q : Fin 4, u p = 2 ∧ u q = 3 ∧ ∀ k, k ≠ p → k ≠ q → u k = 0 := by
    have hu' := hu; rw [fin4_eta u] at hu'
    have := orbit0023_coords_kernel _ _ _ _ hu'; rwa [← fin4_eta u] at this
  have hpq : p ≠ q := by rintro rfl; rw [hp] at hq; exact absurd hq (by decide)
  have hsum : ∑ k, u k * v k = u p * v p + u q * v q := by
    rw [← Finset.sum_subset (Finset.subset_univ ({p, q} : Finset (Fin 4)))]
    · exact Finset.sum_pair hpq
    · intro k _ hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [hr k hk.1 hk.2, zero_mul]
  rw [hsum, hp, hq] at horth
  have heq : v p = v q := (by decide : ∀ x y : ZMod 5, 2 * x + 3 * y = 0 → x = y) _ _ horth
  have hz : v p = 0 ∧ ∀ k, k ≠ p → k ≠ q → v k ≠ 0 := by
    have hv' := hv; rw [fin4_eta v] at hv'
    have := orbit0023_eq_zero_kernel _ _ _ _ hv' p q hpq; rw [← fin4_eta v] at this; exact this heq
  intro k
  by_cases hkp : k = p
  · subst hkp; rw [hp, hz.1]; decide
  by_cases hkq : k = q
  · subst hkq; rw [hq, ← heq, hz.1]; decide
  rw [hr k hkp hkq]; exact ⟨fun _ => hz.2 k hkp hkq, fun _ => rfl⟩

private lemma disjoint_0023_complement {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    {i j r s : Fin 5} (hij : i ≠ j) (hrs : r ≠ s)
    (hir : i ≠ r) (his : i ≠ s) (hjr : j ≠ r) (hjs : j ≠ s)
    (hu : IsOrbit0023 (edgeV B i j)) (hv : IsOrbit0023 (edgeV B r s)) :
    Compl (edgeV B i j) (edgeV B r s) :=
  orth_0023_compl hu hv (edgeV_orth_disjoint_edges hB hij hrs hir his hjr hjs)

private lemma no_0023_five_cycle {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    {a b c d e : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hbc : b ≠ c)
    (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (h1 : IsOrbit0023 (edgeV B a b)) (h2 : IsOrbit0023 (edgeV B b c))
    (h3 : IsOrbit0023 (edgeV B c d)) (h4 : IsOrbit0023 (edgeV B d e))
    (h5 : IsOrbit0023 (edgeV B e a)) : False := by
  have c13 := disjoint_0023_complement hB hab hcd hac had hbc hbd h1 h3
  have c35 := disjoint_0023_complement hB hcd hae.symm hce hac.symm hde had.symm h3 h5
  have c52 := disjoint_0023_complement hB hae.symm hbc hbe.symm hce.symm hab hac h5 h2
  have c24 := disjoint_0023_complement hB hbc hde hbd hbe hcd hce h2 h4
  have c41 := disjoint_0023_complement hB hde hab had.symm hbd.symm hae.symm hbe.symm h4 h1
  exact Compl.not_same c41 (fun k => ((Compl.trans c13 c35 k).trans (Compl.trans c52 c24 k)).symm)

private def zerosAvoiding (g : Fin 5 → Fin 5 → Bool) (v : Fin 5) : ℕ :=
  ((Finset.univ : Finset (Fin 5 × Fin 5)).filter
    (fun p => p.1 < p.2 ∧ p.1 ≠ v ∧ p.2 ≠ v ∧ g p.1 p.2 = false)).card

private def mkG (e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool) : Fin 5 → Fin 5 → Bool :=
  ![![false, e01, e02, e03, e04], ![e01, false, e12, e13, e14], ![e02, e12, false, e23, e24],
    ![e03, e13, e23, false, e34], ![e04, e14, e24, e34, false]]

private def z (b : Bool) : ℕ := if b then 0 else 1

private lemma graph_kernel : ∀ e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool,
    !(e01 && e12 && e23 && e34 && e04) → !(e01 && e12 && e24 && e34 && e03) →
    !(e01 && e13 && e23 && e24 && e04) → !(e01 && e13 && e34 && e24 && e02) →
    !(e01 && e14 && e24 && e23 && e03) → !(e01 && e14 && e34 && e23 && e02) →
    !(e02 && e12 && e13 && e34 && e04) → !(e02 && e12 && e14 && e34 && e03) →
    !(e02 && e23 && e13 && e14 && e04) → !(e02 && e24 && e14 && e13 && e03) →
    !(e03 && e13 && e12 && e24 && e04) → !(e03 && e23 && e12 && e14 && e04) →
    (3 ≤ z e12 + z e13 + z e14 + z e23 + z e24 + z e34 ∨
     3 ≤ z e02 + z e03 + z e04 + z e23 + z e24 + z e34 ∨
     3 ≤ z e01 + z e03 + z e04 + z e13 + z e14 + z e34 ∨
     3 ≤ z e01 + z e02 + z e04 + z e12 + z e14 + z e24 ∨
     3 ≤ z e01 + z e02 + z e03 + z e12 + z e13 + z e23) := by decide

private lemma zerosAvoiding_mkG (e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool) :
    let g := mkG e01 e02 e03 e04 e12 e13 e14 e23 e24 e34
    zerosAvoiding g 0 = z e12 + z e13 + z e14 + z e23 + z e24 + z e34 ∧
    zerosAvoiding g 1 = z e02 + z e03 + z e04 + z e23 + z e24 + z e34 ∧
    zerosAvoiding g 2 = z e01 + z e03 + z e04 + z e13 + z e14 + z e34 ∧
    zerosAvoiding g 3 = z e01 + z e02 + z e04 + z e12 + z e14 + z e24 ∧
    zerosAvoiding g 4 = z e01 + z e02 + z e03 + z e12 + z e13 + z e23 := by decide +revert

private def g0023 (B : Fin 4 → Fin 5 → Fin 5 → ZMod 5) (i j : Fin 5) : Bool :=
  decide (i ≠ j ∧ IsOrbit0023 (edgeV B i j))

private lemma g0023_comm (B : Fin 4 → Fin 5 → Fin 5 → ZMod 5) (i j : Fin 5) :
    g0023 B i j = g0023 B j i := by unfold g0023; rw [edgeV_comm]; simp [ne_comm]

private lemma g0023_eq_mkG (B : Fin 4 → Fin 5 → Fin 5 → ZMod 5) :
    g0023 B = mkG (g0023 B 0 1) (g0023 B 0 2) (g0023 B 0 3) (g0023 B 0 4) (g0023 B 1 2)
      (g0023 B 1 3) (g0023 B 1 4) (g0023 B 2 3) (g0023 B 2 4) (g0023 B 3 4) := by
  funext i j; fin_cases i <;> fin_cases j <;> first | rfl | exact g0023_comm B _ _

private lemma no_cyc {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    (a b c d e : Fin 5) (hnd : [a, b, c, d, e].Nodup) :
    !(g0023 B a b && g0023 B b c && g0023 B c d && g0023 B d e && g0023 B e a) = true := by
  by_contra h
  simp only [Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true, g0023, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨hab, hac, had, hae⟩, ⟨hbc, hbd, hbe⟩, ⟨hcd, hce⟩, hde, -⟩ := hnd
  exact no_0023_five_cycle hB hab hac had hae hbc hbd hbe hcd hce hde h1.2 h2.2 h3.2 h4.2 h5.2

private lemma exists_K4_three_non0023 {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B) :
    ∃ v : Fin 5, 3 ≤ zerosAvoiding (g0023 B) v := by
  have k := graph_kernel (g0023 B 0 1) (g0023 B 0 2) (g0023 B 0 3) (g0023 B 0 4) (g0023 B 1 2)
      (g0023 B 1 3) (g0023 B 1 4) (g0023 B 2 3) (g0023 B 2 4) (g0023 B 3 4)
  have c1 := no_cyc hB 0 1 2 3 4 (by decide)
  have c2 := no_cyc hB 0 1 2 4 3 (by decide)
  have c3 := no_cyc hB 0 1 3 2 4 (by decide)
  have c4 := no_cyc hB 0 1 3 4 2 (by decide)
  have c5 := no_cyc hB 0 1 4 2 3 (by decide)
  have c6 := no_cyc hB 0 1 4 3 2 (by decide)
  have c7 := no_cyc hB 0 2 1 3 4 (by decide)
  have c8 := no_cyc hB 0 2 1 4 3 (by decide)
  have c9 := no_cyc hB 0 2 3 1 4 (by decide)
  have c10 := no_cyc hB 0 2 4 1 3 (by decide)
  have c11 := no_cyc hB 0 3 1 2 4 (by decide)
  have c12 := no_cyc hB 0 3 2 1 4 (by decide)
  simp only [g0023_comm B 4 0, g0023_comm B 4 3, g0023_comm B 3 0, g0023_comm B 3 2,
    g0023_comm B 4 2, g0023_comm B 2 0, g0023_comm B 2 1, g0023_comm B 3 1, g0023_comm B 4 1]
    at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
  obtain ⟨h0, h1, h2, h3, h4⟩ := zerosAvoiding_mkG (g0023 B 0 1) (g0023 B 0 2) (g0023 B 0 3)
      (g0023 B 0 4) (g0023 B 1 2) (g0023 B 1 3) (g0023 B 1 4) (g0023 B 2 3) (g0023 B 2 4)
      (g0023 B 3 4)
  rw [g0023_eq_mkG B]
  rcases k c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 with h | h | h | h | h
  · exact ⟨0, h0 ▸ h⟩
  · exact ⟨1, h1 ▸ h⟩
  · exact ⟨2, h2 ▸ h⟩
  · exact ⟨3, h3 ▸ h⟩
  · exact ⟨4, h4 ▸ h⟩

private lemma zeroEdgesAvoiding_eq_zerosAvoiding {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5}
    (hP : PureRegime B) (v : Fin 5) :
    zeroEdgesAvoiding B v = zerosAvoiding (g0023 B) v := by
  unfold zeroEdgesAvoiding zerosAvoiding
  congr 1; apply Finset.filter_congr; intro p _
  constructor
  · rintro ⟨hlt, h1, h2, hz⟩; refine ⟨hlt, h1, h2, ?_⟩; unfold g0023; rw [hz]; simp [IsOrbit0023]
  · rintro ⟨hlt, h1, h2, hf⟩; refine ⟨hlt, h1, h2, ?_⟩
    rcases hP p.1 p.2 (ne_of_lt hlt) with h | h
    · exact h
    · simp [g0023, ne_of_lt hlt, h] at hf

private def allSum1 : List V4 := allNZ4.filter fun v => sumV v == 1
private def allSum4 : List V4 := allNZ4.filter fun v => sumV v == 4

private def isPureW (w : V4) : Bool :=
  (w.1 == 4 && w.2.1 == 4 && w.2.2.1 == 4 && w.2.2.2 == 4) ||
  (countVal w 4 == 2 && countVal w 1 == 1 && countVal w 2 == 1)

private def checkPureCherry (w12 w03 : V4) : Bool :=
  let iw03 := invV w03
  let b12s := allSum1.filter fun b12 => sumV (mulV w12 (invV b12)) == 1
  b12s.all fun b12 =>
    let b21 := mulV w12 (invV b12)
    let cB31 := allSum1.filter fun b31 => sumV (mulV b12 b31) == 4
    let cC13 := allSum4.filter fun c13 => sumV (mulV b21 c13) == 1
    let sol1 := cB31.flatMap fun b31 =>
      cC13.filterMap fun c13 =>
        let b13 := mulV c13 iw03
        if isPureW (mulV b13 b31) then some (b13, b31) else none
    let cB32 := allSum1.filter fun b32 => sumV (mulV b21 b32) == 4
    let cC23 := allSum4.filter fun c23 => sumV (mulV b12 c23) == 1
    let sol2 := cB32.flatMap fun b32 =>
      cC23.filterMap fun c23 =>
        let b23 := mulV c23 iw03
        if isPureW (mulV b23 b32) then some (b23, b32) else none
    sol1.all fun p1 =>
      sol2.all fun p2 =>
        !(sumV (mulV (mulV b12 p2.1) p1.2) == 4 &&
          sumV (mulV (mulV p1.1 p2.2) b21) == 4 &&
          sumV (mulV p1.1 p2.2) == 4 &&
          sumV (mulV p2.1 p1.2) == 4)

private theorem checkPureCherry_4444_4444 : checkPureCherry (4, 4, 4, 4) (4, 4, 4, 4) = true := by decide
private theorem checkPureCherry_4444_1244 : checkPureCherry (4, 4, 4, 4) (1, 2, 4, 4) = true := by decide
private theorem checkPureCherry_1244_4444 : checkPureCherry (1, 2, 4, 4) (4, 4, 4, 4) = true := by decide
private theorem checkPureCherry_1244_4412 : checkPureCherry (1, 2, 4, 4) (4, 4, 1, 2) = true := by decide

private lemma checkPureCherry_sound {w12 w03 b12 b31 c13 b32 c23 : V4}
    (hcheck : checkPureCherry w12 w03 = true)
    (hb12 : b12 ∈ allSum1) (hb21_sum : sumV (mulV w12 (invV b12)) = 1)
    (hb31 : b31 ∈ allSum1) (hb31_dot : sumV (mulV b12 b31) = 4)
    (hc13 : c13 ∈ allSum4) (hc13_dot : sumV (mulV (mulV w12 (invV b12)) c13) = 1)
    (hw13 : isPureW (mulV (mulV c13 (invV w03)) b31) = true)
    (hb32 : b32 ∈ allSum1) (hb32_dot : sumV (mulV (mulV w12 (invV b12)) b32) = 4)
    (hc23 : c23 ∈ allSum4) (hc23_dot : sumV (mulV b12 c23) = 1)
    (hw23 : isPureW (mulV (mulV c23 (invV w03)) b32) = true)
    (hc_123 : sumV (mulV (mulV b12 (mulV c23 (invV w03))) b31) = 4)
    (hc_132 : sumV (mulV (mulV (mulV c13 (invV w03)) b32) (mulV w12 (invV b12))) = 4)
    (hq_132 : sumV (mulV (mulV c13 (invV w03)) b32) = 4)
    (hq_231 : sumV (mulV (mulV c23 (invV w03)) b31) = 4) : False := by
  unfold checkPureCherry at hcheck; dsimp only at hcheck
  rw [List.all_eq_true] at hcheck
  have h1 := hcheck b12 (List.mem_filter.mpr ⟨hb12, by simp [hb21_sum]⟩)
  rw [List.all_eq_true] at h1
  set p1 : V4 × V4 := (mulV c13 (invV w03), b31)
  set p2 : V4 × V4 := (mulV c23 (invV w03), b32)
  have hp1 : p1 ∈ (allSum1.filter fun x => sumV (mulV b12 x) == 4).flatMap fun x =>
      (allSum4.filter fun y => sumV (mulV (mulV w12 (invV b12)) y) == 1).filterMap fun y =>
        let b13 := mulV y (invV w03)
        if isPureW (mulV b13 x) then some (b13, x) else none := by
    refine List.mem_flatMap.mpr ⟨b31, List.mem_filter.mpr ⟨hb31, by simp [hb31_dot]⟩, ?_⟩
    refine List.mem_filterMap.mpr ⟨c13, List.mem_filter.mpr ⟨hc13, by simp [hc13_dot]⟩, ?_⟩
    simp [hw13, p1]
  have hp2 : p2 ∈ (allSum1.filter fun x => sumV (mulV (mulV w12 (invV b12)) x) == 4).flatMap fun x =>
      (allSum4.filter fun y => sumV (mulV b12 y) == 1).filterMap fun y =>
        let b23 := mulV y (invV w03)
        if isPureW (mulV b23 x) then some (b23, x) else none := by
    refine List.mem_flatMap.mpr ⟨b32, List.mem_filter.mpr ⟨hb32, by simp [hb32_dot]⟩, ?_⟩
    refine List.mem_filterMap.mpr ⟨c23, List.mem_filter.mpr ⟨hc23, by simp [hc23_dot]⟩, ?_⟩
    simp [hw23, p2]
  have h2 := h1 p1 hp1; rw [List.all_eq_true] at h2
  have h3 := h2 p2 hp2
  simp [p1, p2, hc_123, hc_132, hq_132, hq_231] at h3

private lemma mem_allSum1_kernel : ∀ a b c d : ZMod 5,
    a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → a + b + c + d = 1 → (a.val, b.val, c.val, d.val) ∈ allSum1 := by decide
private lemma mem_allSum4_kernel : ∀ a b c d : ZMod 5,
    a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → a + b + c + d = 4 → (a.val, b.val, c.val, d.val) ∈ allSum4 := by decide
private lemma isPureW_of_pure_kernel : ∀ a b c d : ZMod 5,
    (![a + 1, b + 1, c + 1, d + 1] = (0 : Fin 4 → ZMod 5) ∨
      IsOrbit0023 ![a + 1, b + 1, c + 1, d + 1]) → isPureW (a.val, b.val, c.val, d.val) = true := by decide

private lemma toV4_mem_allSum1 {f : Fin 4 → ZMod 5} (hnz : ∀ k, f k ≠ 0) (hs : ∑ k, f k = 1) :
    toV4 f ∈ allSum1 := by
  rw [Fin.sum_univ_four] at hs; exact mem_allSum1_kernel _ _ _ _ (hnz 0) (hnz 1) (hnz 2) (hnz 3) hs

private lemma toV4_mem_allSum4 {f : Fin 4 → ZMod 5} (hnz : ∀ k, f k ≠ 0) (hs : ∑ k, f k = 4) :
    toV4 f ∈ allSum4 := by
  rw [Fin.sum_univ_four] at hs; exact mem_allSum4_kernel _ _ _ _ (hnz 0) (hnz 1) (hnz 2) (hnz 3) hs

private lemma isPureW_toV4_edgeW {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hP : PureRegime B)
    {i j : Fin 5} (hij : i ≠ j) : isPureW (toV4 (edgeW B i j)) = true := by
  have hp := hP i j hij
  have heq : edgeV B i j = ![edgeW B i j 0 + 1, edgeW B i j 1 + 1,
      edgeW B i j 2 + 1, edgeW B i j 3 + 1] := by funext k; fin_cases k <;> rfl
  rw [heq] at hp; exact isPureW_of_pure_kernel _ _ _ _ hp

private lemma starGauge_pure_cherry_contradiction {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5}
    (hB : IsNormalizedZMod5 B) (hP : PureRegime B)
    (hrow0 : ∀ k j, B k 0 j = 1) (hcol0 : ∀ k i, B k i 0 = edgeW B 0 i k)
    (hw01 : ∀ k, edgeW B 0 1 k = 4) (hw02 : ∀ k, edgeW B 0 2 k = 4)
    (hcheck : checkPureCherry (toV4 (edgeW B 1 2)) (toV4 (edgeW B 0 3)) = true) : False := by
  have mul4_4 : ∀ x : ZMod 5, 4 * x = 4 → x = 1 := by decide
  have mul4_1 : ∀ x : ZMod 5, 4 * x = 1 → x = 4 := by decide
  have hb10 : ∀ k, B k 1 0 = 4 := fun k => (hcol0 k 1).trans (hw01 k)
  have hb20 : ∀ k, B k 2 0 = 4 := fun k => (hcol0 k 2).trans (hw02 k)
  have hb30 : ∀ k, B k 3 0 = edgeW B 0 3 k := fun k => hcol0 k 3
  have h21_eq : (fun k => edgeW B 1 2 k * B k 1 2 ^ 3) = (fun k => B k 2 1) := by
    funext k; unfold edgeW
    calc B k 1 2 * B k 2 1 * B k 1 2 ^ 3 = (B k 1 2 * B k 1 2 ^ 3) * B k 2 1 := by ring
      _ = B k 2 1 := by rw [zmod5_mul_cube _ (hB.nonzero k 1 2), one_mul]
  have h13_eq : (fun k => (B k 1 3 * edgeW B 0 3 k) * edgeW B 0 3 k ^ 3) = (fun k => B k 1 3) := by
    funext k
    calc B k 1 3 * edgeW B 0 3 k * edgeW B 0 3 k ^ 3 = B k 1 3 * (edgeW B 0 3 k * edgeW B 0 3 k ^ 3) := by ring
      _ = B k 1 3 := by rw [zmod5_mul_cube _ (edgeW_ne_zero hB 0 3 k), mul_one]
  have h23_eq : (fun k => (B k 2 3 * edgeW B 0 3 k) * edgeW B 0 3 k ^ 3) = (fun k => B k 2 3) := by
    funext k
    calc B k 2 3 * edgeW B 0 3 k * edgeW B 0 3 k ^ 3 = B k 2 3 * (edgeW B 0 3 k * edgeW B 0 3 k ^ 3) := by ring
      _ = B k 2 3 := by rw [zmod5_mul_cube _ (edgeW_ne_zero hB 0 3 k), mul_one]
  have hs_b12 : ∑ k : Fin 4, B k 1 2 = 1 := by
    have h := sum_permProd_cycle3 hB (r := 0) (s := 1) (t := 2) (by decide) (by decide) (by decide)
    simp_rw [hrow0 _ 1, hb20, one_mul, mul_comm _ (4 : ZMod 5), ← Finset.mul_sum] at h; exact mul4_4 _ h
  have hs_b21 : ∑ k : Fin 4, B k 2 1 = 1 := by
    have h := sum_permProd_cycle3 hB (r := 0) (s := 2) (t := 1) (by decide) (by decide) (by decide)
    simp_rw [hrow0 _ 2, hb10, one_mul, mul_comm _ (4 : ZMod 5), ← Finset.mul_sum] at h; exact mul4_4 _ h
  have hs_b31 : ∑ k : Fin 4, B k 3 1 = 1 := by
    have h := sum_permProd_cycle3 hB (r := 0) (s := 3) (t := 1) (by decide) (by decide) (by decide)
    simp_rw [hrow0 _ 3, hb10, one_mul, mul_comm _ (4 : ZMod 5), ← Finset.mul_sum] at h; exact mul4_4 _ h
  have hs_b32 : ∑ k : Fin 4, B k 3 2 = 1 := by
    have h := sum_permProd_cycle3 hB (r := 0) (s := 3) (t := 2) (by decide) (by decide) (by decide)
    simp_rw [hrow0 _ 3, hb20, one_mul, mul_comm _ (4 : ZMod 5), ← Finset.mul_sum] at h; exact mul4_4 _ h
  have hs_c13 : ∑ k : Fin 4, B k 1 3 * edgeW B 0 3 k = 4 := by
    have h := sum_permProd_cycle3 hB (r := 0) (s := 1) (t := 3) (by decide) (by decide) (by decide)
    simp_rw [hrow0 _ 1, hb30, one_mul] at h; exact h
  have hs_c23 : ∑ k : Fin 4, B k 2 3 * edgeW B 0 3 k = 4 := by
    have h := sum_permProd_cycle3 hB (r := 0) (s := 2) (t := 3) (by decide) (by decide) (by decide)
    simp_rw [hrow0 _ 2, hb30, one_mul] at h; exact h
  have h4_312 : ∑ k : Fin 4, B k 1 2 * B k 3 1 = 4 := by
    have h := sum_permProd_cycle4 hB (a := 0) (b := 3) (c := 1) (d := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    apply mul4_1; rw [Finset.mul_sum, ← h]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [hrow0 k 3, hb20 k]; ring
  have h4_213 : ∑ k : Fin 4, B k 2 1 * (B k 1 3 * edgeW B 0 3 k) = 1 := by
    have h := sum_permProd_cycle4 hB (a := 0) (b := 2) (c := 1) (d := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [← h]; refine Finset.sum_congr rfl fun k _ => ?_; rw [hrow0 k 2, hb30 k]; ring
  have h4_321 : ∑ k : Fin 4, B k 2 1 * B k 3 2 = 4 := by
    have h := sum_permProd_cycle4 hB (a := 0) (b := 3) (c := 2) (d := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    apply mul4_1; rw [Finset.mul_sum, ← h]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [hrow0 k 3, hb10 k]; ring
  have h4_123 : ∑ k : Fin 4, B k 1 2 * (B k 2 3 * edgeW B 0 3 k) = 1 := by
    have h := sum_permProd_cycle4 hB (a := 0) (b := 1) (c := 2) (d := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [← h]; refine Finset.sum_congr rfl fun k _ => ?_; rw [hrow0 k 1, hb30 k]; ring
  have h4_132 : ∑ k : Fin 4, B k 1 3 * B k 3 2 = 4 := by
    have h := sum_permProd_cycle4 hB (a := 0) (b := 1) (c := 3) (d := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    apply mul4_1; rw [Finset.mul_sum, ← h]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [hrow0 k 1, hb20 k]; ring
  have h4_231 : ∑ k : Fin 4, B k 2 3 * B k 3 1 = 4 := by
    have h := sum_permProd_cycle4 hB (a := 0) (b := 2) (c := 3) (d := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    apply mul4_1; rw [Finset.mul_sum, ← h]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [hrow0 k 2, hb10 k]; ring
  have h3_123 : ∑ k : Fin 4, B k 1 2 * B k 2 3 * B k 3 1 = 4 :=
    sum_permProd_cycle3 hB (r := 1) (s := 2) (t := 3) (by decide) (by decide) (by decide)
  have h3_132 : ∑ k : Fin 4, B k 1 3 * B k 3 2 * B k 2 1 = 4 :=
    sum_permProd_cycle3 hB (r := 1) (s := 3) (t := 2) (by decide) (by decide) (by decide)
  have hm21 : mulV (toV4 (edgeW B 1 2)) (invV (toV4 (fun k => B k 1 2))) = toV4 (fun k => B k 2 1) := by
    rw [invV_toV4, mulV_toV4, h21_eq]
  have hm13 : mulV (toV4 (fun k => B k 1 3 * edgeW B 0 3 k)) (invV (toV4 (edgeW B 0 3))) = toV4 (fun k => B k 1 3) := by
    rw [invV_toV4, mulV_toV4, h13_eq]
  have hm23 : mulV (toV4 (fun k => B k 2 3 * edgeW B 0 3 k)) (invV (toV4 (edgeW B 0 3))) = toV4 (fun k => B k 2 3) := by
    rw [invV_toV4, mulV_toV4, h23_eq]
  exact checkPureCherry_sound hcheck
    (toV4_mem_allSum1 (fun k => hB.nonzero k 1 2) hs_b12)
    (by rw [hm21, sumV_toV4, hs_b21]; rfl)
    (toV4_mem_allSum1 (fun k => hB.nonzero k 3 1) hs_b31)
    (by rw [mulV_toV4, sumV_toV4, h4_312]; rfl)
    (toV4_mem_allSum4 (fun k => mul_ne_zero (hB.nonzero k 1 3) (edgeW_ne_zero hB 0 3 k)) hs_c13)
    (by rw [hm21, mulV_toV4, sumV_toV4, h4_213]; rfl)
    (by rw [hm13, mulV_toV4]; exact isPureW_toV4_edgeW hP (by decide))
    (toV4_mem_allSum1 (fun k => hB.nonzero k 3 2) hs_b32)
    (by rw [hm21, mulV_toV4, sumV_toV4, h4_321]; rfl)
    (toV4_mem_allSum4 (fun k => mul_ne_zero (hB.nonzero k 2 3) (edgeW_ne_zero hB 0 3 k)) hs_c23)
    (by rw [mulV_toV4, sumV_toV4, h4_123]; rfl)
    (by rw [hm23, mulV_toV4]; exact isPureW_toV4_edgeW hP (by decide))
    (by rw [hm23, mulV_toV4, mulV_toV4, sumV_toV4, h3_123]; rfl)
    (by rw [hm13, hm21, mulV_toV4, mulV_toV4, sumV_toV4, h3_132]; rfl)
    (by rw [hm13, mulV_toV4, sumV_toV4, h4_132]; rfl)
    (by rw [hm23, mulV_toV4, sumV_toV4, h4_231]; rfl)

private lemma exists_perm_0023_kernel : ∀ a b c d : ZMod 5, IsOrbit0023 ![a, b, c, d] →
    ∃ π : Equiv.Perm (Fin 4), (fun k => (![a, b, c, d] : Fin 4 → ZMod 5) (π k)) = ![2, 3, 0, 0] := by decide

private lemma compl_2300_0023_kernel : ∀ a b c d : ZMod 5, IsOrbit0023 ![a, b, c, d] →
    Compl ![2, 3, 0, 0] ![a, b, c, d] →
    ![a, b, c, d] = (![0, 0, 2, 3] : Fin 4 → ZMod 5) ∨
    ![a, b, c, d] = (![0, 0, 3, 2] : Fin 4 → ZMod 5) := by decide

private lemma edgeW_of_edgeV_zero {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} {i j : Fin 5}
    (h : edgeV B i j = 0) : ∀ k, edgeW B i j k = 4 := fun k => by
  have hk : edgeW B i j k + 1 = 0 := congrFun h k
  exact (by decide : ∀ x : ZMod 5, x + 1 = 0 → x = 4) _ hk

private lemma toV4_of_edgeV_zero {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} {i j : Fin 5}
    (h : edgeV B i j = 0) : toV4 (edgeW B i j) = (4, 4, 4, 4) := by
  have hw := edgeW_of_edgeV_zero h; simp [toV4, hw]; rfl

private lemma toV4_of_edgeV_2300 {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} {i j : Fin 5}
    (h : edgeV B i j = ![2, 3, 0, 0]) : toV4 (edgeW B i j) = (1, 2, 4, 4) := by
  have hw := edgeW_eq_of_edgeV h
  unfold toV4; rw [hw.1, hw.2.1, hw.2.2.1, hw.2.2.2]; decide

private lemma toV4_of_edgeV_0023 {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} {i j : Fin 5}
    (h : edgeV B i j = ![0, 0, 2, 3]) : toV4 (edgeW B i j) = (4, 4, 1, 2) := by
  have hw := edgeW_eq_of_edgeV h
  unfold toV4; rw [hw.1, hw.2.1, hw.2.2.1, hw.2.2.2]; decide

private lemma no_pure_cherry_012 {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5}
    (hB : IsNormalizedZMod5 B) (hP : PureRegime B)
    (h01 : edgeV B 0 1 = 0) (h02 : edgeV B 0 2 = 0) : False := by
  let S := starGauge B
  have hS := starGauge_isNormalized hB
  have hPS := starGauge_pureRegime hB hP
  have hS01 : edgeV S 0 1 = 0 := by dsimp only [S]; rw [starGauge_edgeV hB]; exact h01
  have hS02 : edgeV S 0 2 = 0 := by dsimp only [S]; rw [starGauge_edgeV hB]; exact h02
  have run : ∀ (π : Equiv.Perm (Fin 4)),
      checkPureCherry (toV4 (edgeW (reindexB S π) 1 2)) (toV4 (edgeW (reindexB S π) 0 3)) = true → False :=
    fun π hc => starGauge_pure_cherry_contradiction (hS.reindex π) (hPS.reindex π)
      (fun k j => starGauge_row_zero hB (π k) j)
      (fun k i => by
        dsimp only [reindexB, S]
        rw [starGauge_col_zero hB]
        change edgeW B 0 i (π k) = edgeW (starGauge B) 0 i (π k)
        rw [starGauge_edgeW hB])
      (fun k => edgeW_of_edgeV_zero hS01 (π k)) (fun k => edgeW_of_edgeV_zero hS02 (π k)) hc
  rcases hPS 1 2 (by decide) with h12 | h12 <;> rcases hPS 0 3 (by decide) with h03 | h03
  · exact run (Equiv.refl _) (by
      change checkPureCherry (toV4 (edgeW S 1 2)) (toV4 (edgeW S 0 3)) = true
      rw [toV4_of_edgeV_zero h12, toV4_of_edgeV_zero h03]; exact checkPureCherry_4444_4444)
  · obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin 4), (fun k => edgeV S 0 3 (π k)) = ![2, 3, 0, 0] := by
      rw [fin4_eta (edgeV S 0 3)] at h03 ⊢; exact exists_perm_0023_kernel _ _ _ _ h03
    have h03' : edgeV (reindexB S π) 0 3 = ![2, 3, 0, 0] := hπ
    exact run π (by
      rw [toV4_of_edgeV_zero (by funext k; exact congrFun h12 (π k)), toV4_of_edgeV_2300 h03']
      exact checkPureCherry_4444_1244)
  · obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin 4), (fun k => edgeV S 1 2 (π k)) = ![2, 3, 0, 0] := by
      rw [fin4_eta (edgeV S 1 2)] at h12 ⊢; exact exists_perm_0023_kernel _ _ _ _ h12
    have h12' : edgeV (reindexB S π) 1 2 = ![2, 3, 0, 0] := hπ
    exact run π (by
      rw [toV4_of_edgeV_2300 h12', toV4_of_edgeV_zero (by funext k; exact congrFun h03 (π k))]
      exact checkPureCherry_1244_4444)
  · obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin 4), (fun k => edgeV S 1 2 (π k)) = ![2, 3, 0, 0] := by
      rw [fin4_eta (edgeV S 1 2)] at h12 ⊢; exact exists_perm_0023_kernel _ _ _ _ h12
    let T := reindexB S π
    have hT := hS.reindex π
    have hT12 : edgeV T 1 2 = ![2, 3, 0, 0] := hπ
    have hT03_orb : IsOrbit0023 (edgeV T 0 3) := (IsOrbit0023.reindex_iff _ π).mpr h03
    have hcompl := disjoint_0023_complement hT (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) ((IsOrbit0023.reindex_iff _ π).mpr h12) hT03_orb
    rw [hT12] at hcompl
    have hor : edgeV T 0 3 = ![0, 0, 2, 3] ∨ edgeV T 0 3 = ![0, 0, 3, 2] := by
      rw [fin4_eta (edgeV T 0 3)] at hT03_orb hcompl ⊢
      exact compl_2300_0023_kernel _ _ _ _ hT03_orb hcompl
    rcases hor with h0023 | h0032
    · exact run π (by rw [toV4_of_edgeV_2300 hT12, toV4_of_edgeV_0023 h0023]; exact checkPureCherry_1244_4412)
    · let π' : Equiv.Perm (Fin 4) := Equiv.swap 2 3
      have h12'' : edgeV (reindexB S (π'.trans π)) 1 2 = ![2, 3, 0, 0] := by
        funext k; change edgeV T 1 2 (π' k) = _; rw [hT12]; fin_cases k <;> decide
      have h03'' : edgeV (reindexB S (π'.trans π)) 0 3 = ![0, 0, 2, 3] := by
        funext k; change edgeV T 0 3 (π' k) = _; rw [h0032]; fin_cases k <;> decide
      exact run (π'.trans π) (by rw [toV4_of_edgeV_2300 h12'', toV4_of_edgeV_0023 h03'']; exact checkPureCherry_1244_4412)

private lemma exists_perm_fin5_triple {a b c : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ τ : Equiv.Perm (Fin 5), τ 0 = a ∧ τ 1 = b ∧ τ 2 = c := by
  let τ1 : Equiv.Perm (Fin 5) := Equiv.swap 0 a
  let b' : Fin 5 := τ1.symm b
  have hb'0 : b' ≠ 0 := fun h => hab (by have := congrArg τ1 h; simp [b', τ1] at this; exact this.symm)
  let τ2 : Equiv.Perm (Fin 5) := τ1 * Equiv.swap 1 b'
  have hτ2_0 : τ2 0 = a := by
    simp [τ2, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 5) ≠ 1) hb'0.symm, τ1]
  have hτ2_1 : τ2 1 = b := by simp [τ2, Equiv.Perm.mul_apply, b']
  let c' : Fin 5 := τ2.symm c
  have hc'0 : c' ≠ 0 := fun h => hac (by have := congrArg τ2 h; simp [c', hτ2_0] at this; exact this.symm)
  have hc'1 : c' ≠ 1 := fun h => hbc (by have := congrArg τ2 h; simp [c', hτ2_1] at this; exact this.symm)
  let τ3 : Equiv.Perm (Fin 5) := τ2 * Equiv.swap 2 c'
  refine ⟨τ3, ?_, ?_, ?_⟩
  · simp [τ3, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 5) ≠ 2) hc'0.symm, hτ2_0]
  · simp [τ3, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 5) ≠ 2) hc'1.symm, hτ2_1]
  · simp [τ3, Equiv.Perm.mul_apply, c']

private lemma no_pure_adjacent_zero_edges {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5}
    (hB : IsNormalizedZMod5 B) (hP : PureRegime B)
    {a b c : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : edgeV B a b = 0) (h2 : edgeV B a c = 0) : False := by
  obtain ⟨τ, hτ0, hτ1, hτ2⟩ := exists_perm_fin5_triple hab hac hbc
  exact no_pure_cherry_012 (hB.permVerts τ) (hP.permVerts τ)
    (by change edgeV B (τ 0) (τ 1) = 0; rw [hτ0, hτ1]; exact h1)
    (by change edgeV B (τ 0) (τ 2) = 0; rw [hτ0, hτ2]; exact h2)

private lemma k4_no_cherry_le_two :
    ∀ e01 e02 e03 e12 e13 e23 : Bool,
      (!e01 && !e02) = false → (!e01 && !e03) = false → (!e02 && !e03) = false →
      (!e01 && !e12) = false → (!e01 && !e13) = false → (!e12 && !e13) = false →
      (!e02 && !e12) = false → (!e02 && !e23) = false → (!e12 && !e23) = false →
      (!e03 && !e13) = false → (!e03 && !e23) = false → (!e13 && !e23) = false →
      z e01 + z e02 + z e03 + z e12 + z e13 + z e23 ≤ 2 := by decide

private lemma no_g0023_false_cherry {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5}
    (hB : IsNormalizedZMod5 B) (hP : PureRegime B)
    {a b c : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (!g0023 B a b && !g0023 B a c) = false := by
  by_contra h
  simp only [Bool.not_eq_false, Bool.and_eq_true, Bool.not_eq_true'] at h
  have hz1 : edgeV B a b = 0 := by
    rcases hP a b hab with hz | ho; exact hz; simp [g0023, hab, ho] at h
  have hz2 : edgeV B a c = 0 := by
    rcases hP a c hac with hz | ho; exact hz; simp [g0023, hac, ho] at h
  exact no_pure_adjacent_zero_edges hB hP hab hac hbc hz1 hz2

/-- Pure-regime refutation (`2ns`, self-contained): no normalized pure-regime family exists. -/
theorem pureRegime_false {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5}
    (hB : IsNormalizedZMod5 B) (hP : PureRegime B) : False := by
  obtain ⟨v, hv⟩ := exists_K4_three_non0023 hB
  have hle : zerosAvoiding (g0023 B) v ≤ 2 := by
    rw [g0023_eq_mkG B]
    obtain ⟨h0, h1, h2, h3, h4⟩ := zerosAvoiding_mkG (g0023 B 0 1) (g0023 B 0 2) (g0023 B 0 3)
        (g0023 B 0 4) (g0023 B 1 2) (g0023 B 1 3) (g0023 B 1 4) (g0023 B 2 3) (g0023 B 2 4)
        (g0023 B 3 4)
    have nc := fun a b c hab hac hbc => no_g0023_false_cherry hB hP (a := a) (b := b) (c := c) hab hac hbc
    have nc_l : ∀ a b c : Fin 5, a ≠ b → b ≠ c → a ≠ c → (!g0023 B a b && !g0023 B b c) = false :=
      fun a b c hab hbc hac => by rw [g0023_comm B a b]; exact nc b a c hab.symm hbc hac
    have nc_r : ∀ a b c : Fin 5, a ≠ c → b ≠ c → a ≠ b → (!g0023 B a c && !g0023 B b c) = false :=
      fun a b c hac hbc hab => by rw [g0023_comm B a c, g0023_comm B b c]; exact nc c a b hac.symm hbc.symm hab
    fin_cases v
    · change zerosAvoiding _ 0 ≤ 2; rw [h0]
      exact k4_no_cherry_le_two _ _ _ _ _ _
        (nc 1 2 3 (by decide) (by decide) (by decide)) (nc 1 2 4 (by decide) (by decide) (by decide))
        (nc 1 3 4 (by decide) (by decide) (by decide)) (nc_l 1 2 3 (by decide) (by decide) (by decide))
        (nc_l 1 2 4 (by decide) (by decide) (by decide)) (nc 2 3 4 (by decide) (by decide) (by decide))
        (nc_r 1 2 3 (by decide) (by decide) (by decide)) (nc_l 1 3 4 (by decide) (by decide) (by decide))
        (nc_l 2 3 4 (by decide) (by decide) (by decide)) (nc_r 1 2 4 (by decide) (by decide) (by decide))
        (nc_r 1 3 4 (by decide) (by decide) (by decide)) (nc_r 2 3 4 (by decide) (by decide) (by decide))
    · change zerosAvoiding _ 1 ≤ 2; rw [h1]
      exact k4_no_cherry_le_two _ _ _ _ _ _
        (nc 0 2 3 (by decide) (by decide) (by decide)) (nc 0 2 4 (by decide) (by decide) (by decide))
        (nc 0 3 4 (by decide) (by decide) (by decide)) (nc_l 0 2 3 (by decide) (by decide) (by decide))
        (nc_l 0 2 4 (by decide) (by decide) (by decide)) (nc 2 3 4 (by decide) (by decide) (by decide))
        (nc_r 0 2 3 (by decide) (by decide) (by decide)) (nc_l 0 3 4 (by decide) (by decide) (by decide))
        (nc_l 2 3 4 (by decide) (by decide) (by decide)) (nc_r 0 2 4 (by decide) (by decide) (by decide))
        (nc_r 0 3 4 (by decide) (by decide) (by decide)) (nc_r 2 3 4 (by decide) (by decide) (by decide))
    · change zerosAvoiding _ 2 ≤ 2; rw [h2]
      exact k4_no_cherry_le_two _ _ _ _ _ _
        (nc 0 1 3 (by decide) (by decide) (by decide)) (nc 0 1 4 (by decide) (by decide) (by decide))
        (nc 0 3 4 (by decide) (by decide) (by decide)) (nc_l 0 1 3 (by decide) (by decide) (by decide))
        (nc_l 0 1 4 (by decide) (by decide) (by decide)) (nc 1 3 4 (by decide) (by decide) (by decide))
        (nc_r 0 1 3 (by decide) (by decide) (by decide)) (nc_l 0 3 4 (by decide) (by decide) (by decide))
        (nc_l 1 3 4 (by decide) (by decide) (by decide)) (nc_r 0 1 4 (by decide) (by decide) (by decide))
        (nc_r 0 3 4 (by decide) (by decide) (by decide)) (nc_r 1 3 4 (by decide) (by decide) (by decide))
    · change zerosAvoiding _ 3 ≤ 2; rw [h3]
      exact k4_no_cherry_le_two _ _ _ _ _ _
        (nc 0 1 2 (by decide) (by decide) (by decide)) (nc 0 1 4 (by decide) (by decide) (by decide))
        (nc 0 2 4 (by decide) (by decide) (by decide)) (nc_l 0 1 2 (by decide) (by decide) (by decide))
        (nc_l 0 1 4 (by decide) (by decide) (by decide)) (nc 1 2 4 (by decide) (by decide) (by decide))
        (nc_r 0 1 2 (by decide) (by decide) (by decide)) (nc_l 0 2 4 (by decide) (by decide) (by decide))
        (nc_l 1 2 4 (by decide) (by decide) (by decide)) (nc_r 0 1 4 (by decide) (by decide) (by decide))
        (nc_r 0 2 4 (by decide) (by decide) (by decide)) (nc_r 1 2 4 (by decide) (by decide) (by decide))
    · change zerosAvoiding _ 4 ≤ 2; rw [h4]
      exact k4_no_cherry_le_two _ _ _ _ _ _
        (nc 0 1 2 (by decide) (by decide) (by decide)) (nc 0 1 3 (by decide) (by decide) (by decide))
        (nc 0 2 3 (by decide) (by decide) (by decide)) (nc_l 0 1 2 (by decide) (by decide) (by decide))
        (nc_l 0 1 3 (by decide) (by decide) (by decide)) (nc 1 2 3 (by decide) (by decide) (by decide))
        (nc_r 0 1 2 (by decide) (by decide) (by decide)) (nc_l 0 2 3 (by decide) (by decide) (by decide))
        (nc_l 1 2 3 (by decide) (by decide) (by decide)) (nc_r 0 1 3 (by decide) (by decide) (by decide))
        (nc_r 0 2 3 (by decide) (by decide) (by decide)) (nc_r 1 2 3 (by decide) (by decide) (by decide))
  omega

/-- **Main Theorem (G1):** No normalized 4-term full-support `Fin 5` family over `ZMod 5`
    exists. Closes the normalized case of row `74a155dd9008`. -/
theorem normalized_false {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5}
    (hB : IsNormalizedZMod5 B) : False :=
  pureRegime_false hB (normalized_implies_pureRegime hB)

/-! ## Section 8: Sharpness BREAK Witnesses -/

/-- `S_4`-normalized 4-term full-support `4 × 4` family over `ZMod 5`. -/
structure IsNormalizedK4ZMod5 (M : Fin 4 → Fin 4 → Fin 4 → ZMod 5) : Prop where
  diag : ∀ k i, M k i i = 1
  nonzero : ∀ k i j, M k i j ≠ 0
  sum_eq : ∀ σ : Equiv.Perm (Fin 4),
    (∑ k : Fin 4, ∏ i : Fin 4, M k i (σ i)) = -(((Equiv.Perm.sign σ : ℤ)) : ZMod 5)

private def swapSign4 (x y : Fin 4) : ZMod 5 := if x = y then 1 else 4

private lemma sign_swap_zmod5 (x y : Fin 4) :
    (((Equiv.Perm.sign (Equiv.swap x y) : ℤ)) : ZMod 5) = swapSign4 x y := by
  by_cases h : x = y
  · subst h; simp [swapSign4]
  · rw [Equiv.Perm.sign_swap h]; simp [swapSign4, h]; decide

private lemma perm_fin4_sign_zmod5 (σ : Equiv.Perm (Fin 4)) :
    let a := σ 0
    let b := Equiv.swap (0 : Fin 4) a (σ 1)
    let c := Equiv.swap (1 : Fin 4) b (Equiv.swap (0 : Fin 4) a (σ 2))
    (((Equiv.Perm.sign σ : ℤ)) : ZMod 5) = swapSign4 0 a * swapSign4 1 b * swapSign4 2 c := by
  intro a b c
  let σ1 : Equiv.Perm (Fin 4) := Equiv.swap 0 a * σ
  have hσ1_0 : σ1 0 = 0 := by simp [σ1, a, Equiv.Perm.mul_apply]
  have hb0 : b ≠ 0 := fun h => absurd (σ1.injective (h.trans hσ1_0.symm)) (by decide)
  let σ2 : Equiv.Perm (Fin 4) := Equiv.swap 1 b * σ1
  have hσ2_0 : σ2 0 = 0 := by
    simp [σ2, Equiv.Perm.mul_apply, hσ1_0,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) hb0.symm]
  have hσ2_1 : σ2 1 = 1 := by simp [σ2, Equiv.Perm.mul_apply, b, σ1]
  have hc0 : c ≠ 0 := fun h => absurd (σ2.injective (h.trans hσ2_0.symm)) (by decide)
  have hc1 : c ≠ 1 := fun h => absurd (σ2.injective (h.trans hσ2_1.symm)) (by decide)
  let σ3 : Equiv.Perm (Fin 4) := Equiv.swap 2 c * σ2
  have hσ3_0 : σ3 0 = 0 := by
    simp [σ3, Equiv.Perm.mul_apply, hσ2_0,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 2) hc0.symm]
  have hσ3_1 : σ3 1 = 1 := by
    simp [σ3, Equiv.Perm.mul_apply, hσ2_1,
      Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 2) hc1.symm]
  have hσ3_2 : σ3 2 = 2 := by simp [σ3, Equiv.Perm.mul_apply, c, σ2, σ1]
  have hσ3_3 : σ3 3 = 3 := by
    have h0 : σ3 3 ≠ 0 := fun h => absurd (σ3.injective (h.trans hσ3_0.symm)) (by decide)
    have h1 : σ3 3 ≠ 1 := fun h => absurd (σ3.injective (h.trans hσ3_1.symm)) (by decide)
    have h2 : σ3 3 ≠ 2 := fun h => absurd (σ3.injective (h.trans hσ3_2.symm)) (by decide)
    generalize σ3 3 = x at h0 h1 h2; fin_cases x <;> first | rfl | contradiction
  have hσ3_one : σ3 = 1 := Equiv.ext fun i => by fin_cases i <;> assumption
  have hdecomp : σ = Equiv.swap 0 a * Equiv.swap 1 b * Equiv.swap 2 c := by
    have h : Equiv.swap 2 c * (Equiv.swap 1 b * (Equiv.swap 0 a * σ)) = 1 := hσ3_one
    calc σ = Equiv.swap 0 a * (Equiv.swap 1 b * (Equiv.swap 2 c *
            (Equiv.swap 2 c * (Equiv.swap 1 b * (Equiv.swap 0 a * σ))))) := by simp [← mul_assoc]
      _ = Equiv.swap 0 a * (Equiv.swap 1 b * (Equiv.swap 2 c * 1)) := by rw [h]
      _ = Equiv.swap 0 a * Equiv.swap 1 b * Equiv.swap 2 c := by simp [mul_assoc]
  rw [hdecomp, map_mul, map_mul]; push_cast
  rw [sign_swap_zmod5, sign_swap_zmod5, sign_swap_zmod5]

private lemma isNormalizedK4_of_kernel (M : Fin 4 → Fin 4 → Fin 4 → ZMod 5)
    (hdiag : ∀ k i, M k i i = 1) (hnz : ∀ k i j, M k i j ≠ 0)
    (hker : ∀ x0 x1 x2 x3 : Fin 4,
      x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 →
      let b := Equiv.swap (0 : Fin 4) x0 x1
      let c := Equiv.swap (1 : Fin 4) b (Equiv.swap (0 : Fin 4) x0 x2)
      (M 0 0 x0 * M 0 1 x1 * M 0 2 x2 * M 0 3 x3 +
       M 1 0 x0 * M 1 1 x1 * M 1 2 x2 * M 1 3 x3 +
       M 2 0 x0 * M 2 1 x1 * M 2 2 x2 * M 2 3 x3 +
       M 3 0 x0 * M 3 1 x1 * M 3 2 x2 * M 3 3 x3) =
      -(swapSign4 0 x0 * swapSign4 1 b * swapSign4 2 c)) :
    IsNormalizedK4ZMod5 M := by
  refine ⟨hdiag, hnz, fun σ => ?_⟩
  rw [perm_fin4_sign_zmod5 σ, Fin.sum_univ_four]
  simp only [Fin.prod_univ_four]
  have h := hker (σ 0) (σ 1) (σ 2) (σ 3)
    (fun h => absurd (σ.injective h) (by decide))
    (fun h => absurd (σ.injective h) (by decide))
    (fun h => absurd (σ.injective h) (by decide))
    (fun h => absurd (σ.injective h) (by decide))
    (fun h => absurd (σ.injective h) (by decide))
    (fun h => absurd (σ.injective h) (by decide))
  simpa [mul_assoc] using h

def breakK4Disjoint2233 : Fin 4 → Fin 4 → Fin 4 → ZMod 5 :=
  ![ ![![1, 1, 1, 1], ![1, 1, 2, 2], ![4, 3, 1, 4], ![4, 1, 4, 1]],
     ![![1, 1, 1, 1], ![1, 1, 1, 4], ![4, 2, 1, 2], ![4, 2, 1, 1]],
     ![![1, 1, 1, 1], ![2, 1, 2, 1], ![4, 1, 1, 4], ![4, 2, 4, 1]],
     ![![1, 1, 1, 1], ![2, 1, 1, 4], ![4, 1, 1, 1], ![4, 1, 2, 1]] ]

/-- BREAK 1: An `S_4`-normalized `K_4` (all edges in `InVRem`) CAN realize two disjoint
    `IsOrbit2233` edges `![2, 2, 3, 3]` and `![2, 3, 2, 3]`, proving `no_edge_2233`
    genuinely requires the `K_5` 3-cycle pinning (not `S_4` alone). -/
theorem break_K4_disjoint_2233_realized :
    IsNormalizedK4ZMod5 breakK4Disjoint2233 ∧
    (∀ i j : Fin 4, i ≠ j → InVRem (fun k => breakK4Disjoint2233 k i j * breakK4Disjoint2233 k j i + 1)) ∧
    (fun k => breakK4Disjoint2233 k 0 1 * breakK4Disjoint2233 k 1 0 + 1) = ![2, 2, 3, 3] ∧
    (fun k => breakK4Disjoint2233 k 2 3 * breakK4Disjoint2233 k 3 2 + 1) = ![2, 3, 2, 3] := by
  refine ⟨isNormalizedK4_of_kernel _ (by decide) (by decide) (by decide),
          by decide, by decide, by decide⟩

def breakK4BranchB : Fin 4 → Fin 4 → Fin 4 → ZMod 5 :=
  ![ ![![1, 1, 1, 1], ![2, 1, 3, 1], ![2, 3, 1, 1], ![4, 4, 4, 1]],
     ![![1, 1, 1, 1], ![4, 1, 4, 4], ![2, 1, 1, 3], ![2, 1, 3, 1]],
     ![![1, 1, 1, 1], ![2, 1, 1, 3], ![4, 4, 1, 4], ![2, 3, 1, 1]],
     ![![1, 1, 1, 1], ![3, 1, 2, 2], ![3, 2, 1, 2], ![3, 2, 2, 1]] ]

/-- BREAK 2: A single `S_4`-normalized `K_4` (with all edges in `InVRem` and NO `IsOrbit2233`
    edge) CAN extend a `0334`-Branch-B pinned triangle (`v01 = ![3,0,3,4]`, `v02 = ![3,3,0,4]`,
    `v12 = ![0,0,0,0]`, `c12 = ![1,3,4,1]`, `c21 = ![1,4,3,1]`), forcing `v13 = v23 = 0` and
    proving `no_branchB0` genuinely requires BOTH vertices of the `0334` edge plus `no_five_zero_K4`. -/
theorem break_K4_0334B_pinned_realized :
    IsNormalizedK4ZMod5 breakK4BranchB ∧
    (∀ i j : Fin 4, i ≠ j →
      InVRem (fun k => breakK4BranchB k i j * breakK4BranchB k j i + 1) ∧
      ¬ IsOrbit2233 (fun k => breakK4BranchB k i j * breakK4BranchB k j i + 1)) ∧
    (fun k => breakK4BranchB k 0 1 * breakK4BranchB k 1 0 + 1) = ![3, 0, 3, 4] ∧
    (fun k => breakK4BranchB k 0 2 * breakK4BranchB k 2 0 + 1) = ![3, 3, 0, 4] ∧
    (fun k => breakK4BranchB k 1 2 * breakK4BranchB k 2 1 + 1) = ![0, 0, 0, 0] ∧
    (fun k => breakK4BranchB k 0 1 * breakK4BranchB k 1 2 * breakK4BranchB k 2 0) = ![1, 3, 4, 1] ∧
    (fun k => breakK4BranchB k 0 2 * breakK4BranchB k 2 1 * breakK4BranchB k 1 0) = ![1, 4, 3, 1] := by
  refine ⟨isNormalizedK4_of_kernel _ (by decide) (by decide) (by decide),
          by decide, by decide, by decide, by decide, by decide, by decide⟩

end KBL.PermDetZMod5NonPure
