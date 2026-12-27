import Mathlib

/-!
# PermDetZMod5OrbitStruct — ZMod 5 Card-3 Profile for `66a0b99b197b` and
  Exact `S_3` Rigidity for Remaining Orbits `(2,2,3,3)` and `(0,2,4,4)` of `74a155dd9008`

## Verbose IM Frame (DMP / PDL)
- **COUNT:** 1 exact card-3 forcing theorem (`hub_66a0b99b197b_every_perm_card_three`) +
  even/odd missing-and-duplicated value profiles (`hub_66a0b99b197b_even_perm_profile`,
  `hub_66a0b99b197b_odd_perm_profile`) for `Hub_66a0b99b197b`; 1 algebraic `S_3`
  product-tuple bridge (`isS3Tuple_of_normalized`); 1 complete 5-orbit classification of
  `V_rem` (`vrem_orbit_classification`); 1 exact 6-solution 2-term `S_3` rigidity
  theorem (`two_term_S3_rigidity`) lifted to `IsNormalizedZMod5`
  (`orbit_2233_complementary_triangle`: equal 3-cycles in `{3, 4}`, at least one
  complementary edge in `(2,2,3,3)`, zero complementary edges with coordinate `4`);
  1 exact `(0,2,4,4)` rigidity theorem (`orbit_0244_P01_twelve_cases`,
  `orbit_0244_P01_survivor_rigidity`: eliminates 8 of 12 `(P_0, P_1)` solutions,
  forces at least one complementary edge with `(v_0, v_1) = (0, 0)`, and forbids both
  `(2,2,3,3)` and `(0,2,4,4)` on the complementary triangle); and 2 sharpness BREAK tests.
- **WHY-LINKS:**
  - Directly extends toolkit bricks `2nf` (`PermDetHadamardObs.lean`), `2nk`
    (`PermDetRankThreeObs.lean`), and `2nl` (`PermDetZMod5DiagObs.lean`) for the live
    open 30p certified-cut pieces `74a155dd9008` (piece 1 of 3) and `66a0b99b197b`
    (piece 3 of 3) of `4b71a43678c7` (`R_{F_5}(perm_5) >= 5` full-support half,
    question `4fa5e4a46e08`).
  - For `66a0b99b197b`: `1 + 2 + 3 + 4 = 0` in `ZMod 5`, so no 4-tuple of nonzero
    elements summing to `±1` can have 4 distinct values; hence `¬ ∃ p, card ≤ 2` forces
    `card = 3` at every `p ∈ S_5`, with exact missing/duplicated pair `(m, m ± 1)`.
  - For `74a155dd9008`: after `2nl` removes `(2,2,2,4)` and `(3,4,4,4)`, the remaining
    43 vectors of `V_rem` split into 5 orbits: `(0,0,0,0)`, `(0,0,2,3)`, `(0,2,4,4)`,
    `(0,3,3,4)`, and `(2,2,3,3)`.
  - If `edgeV B i j = ![2, 2, 3, 3]`, then on `S_3(Fin 5 \ {i, j})` both `P_0 + P_1`
    and `P_2 + P_3` equal `2 * sign(τ)`, which admits only 6 `S_3` pairs over `ZMod 5`,
    forcing equal 3-cycles in `{3, 4}`, exact `(0,0)`-edge counts, and at least one
    complementary edge in `(2,2,3,3)`.
  - If `edgeV B i j = ![0, 2, 4, 4]`, then `P_0 + 3 P_1 = -sign` and `P_2 + P_3 = 2 P_1`
    on `S_3(Fin 5 \ {i, j})`; imposing `V_rem` on the 3 complementary edges kills 8 of 12
    `(P_0, P_1)` solutions and forces every complementary edge into
    `{(0,0,0,0), (0,0,2,3)-orbit, (0,3,3,4)-orbit}`.
- **TICKS:** Algebraic ring/field reductions + fast `decide` over 4 scalar `ZMod 5`
  variables (625 cases) using Fermat inverse `x ^ 3`; zero `sorry`, no `native_decide`,
  standard axioms only.
- **BREAK:**
  1. `break_card_four_sum_zero`: `![1, 2, 3, 4]` has 4 distinct nonzero entries over
     `ZMod 5` (sum `0`), proving `sum = ±1` is sharp for `card ≠ 4`.
  2. `break_two_term_S3_exists`: explicit `S_3` pair `(1,1,4,3,3)` and `(2,2,4,4,4)`
     realizes `P_0 + P_1 = 2 * sign` over `ZMod 5`, proving `(2,2,3,3)` is not killed by
     `S_3` alone.

Created with AI assistance (pnp/2026-12-27-0832).
-/

namespace KBL.PermDetZMod5OrbitStruct

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

open Equiv Finset

set_option synthInstance.maxSize 1024

/-- Eta expansion for `Fin 4 → ZMod 5`. -/
lemma fin4_eta (v : Fin 4 → ZMod 5) : v = ![v 0, v 1, v 2, v 3] := by
  ext k; fin_cases k <;> rfl

/-- Fermat inverse in `ZMod 5`: for `x ≠ 0`, `x * x ^ 3 = 1`. -/
lemma zmod5_mul_cube : ∀ x : ZMod 5, x ≠ 0 → x * x ^ 3 = 1 := by
  decide

/-! ## Section 1: Exact Card-3 Forcing and Multiset Profiles for `66a0b99b197b` -/

/-- Exact formal statement of OpenGoat pnp 30p certified-cut piece 3 of 3 `66a0b99b197b`
    (parent `4b71a43678c7`, question `4fa5e4a46e08`). -/
def Hub_66a0b99b197b : Prop :=
  ∀ A : Fin 4 → Fin 5 → Fin 5 → ZMod 5,
    (∀ k : Fin 4, ∀ i j : Fin 5, A k i j ≠ 0) →
    (∀ σ : Equiv.Perm (Fin 5),
      (∑ k : Fin 4, ∏ i : Fin 5, A k i (σ i)) = (((Equiv.Perm.sign σ : ℤ)) : ZMod 5)) →
    ¬ (∃ p : Equiv.Perm (Fin 5),
      (Finset.univ.image (fun k : Fin 4 => ∏ i : Fin 5, A k i (p i))).card ≤ 2) →
    False

private lemma card_image_ne_four_kernel :
    ∀ t0 t1 t2 t3 : ZMod 5,
      let t : Fin 4 → ZMod 5 := ![t0, t1, t2, t3]
      (∀ k, t k ≠ 0) →
      (∑ k, t k = 1 ∨ ∑ k, t k = 4) →
      (Finset.univ.image t).card ≠ 4 := by
  decide

/-- Over `ZMod 5`, no 4-tuple of nonzero elements summing to `1` or `4` has 4 distinct values
    (since `1 + 2 + 3 + 4 = 0`). -/
theorem card_image_ne_four_of_sum_sign (t : Fin 4 → ZMod 5)
    (ht : ∀ k, t k ≠ 0) (hs : ∑ k, t k = 1 ∨ ∑ k, t k = 4) :
    (Finset.univ.image t).card ≠ 4 := by
  rw [fin4_eta t] at ht hs ⊢
  exact card_image_ne_four_kernel (t 0) (t 1) (t 2) (t 3) ht hs

private lemma card_image_eq_three_kernel :
    ∀ t0 t1 t2 t3 : ZMod 5,
      let t : Fin 4 → ZMod 5 := ![t0, t1, t2, t3]
      (∀ k, t k ≠ 0) →
      (∑ k, t k = 1 ∨ ∑ k, t k = 4) →
      ¬ ((Finset.univ.image t).card ≤ 2) →
      (Finset.univ.image t).card = 3 := by
  decide

/-- Over `ZMod 5`, any 4-tuple of nonzero elements summing to `1` or `4` with image card `> 2`
    must have image card strictly equal to `3`. -/
theorem card_image_eq_three_of_gt_two (t : Fin 4 → ZMod 5)
    (ht : ∀ k, t k ≠ 0) (hs : ∑ k, t k = 1 ∨ ∑ k, t k = 4)
    (hgt : ¬ ((Finset.univ.image t).card ≤ 2)) :
    (Finset.univ.image t).card = 3 := by
  rw [fin4_eta t] at ht hs hgt ⊢
  exact card_image_eq_three_kernel (t 0) (t 1) (t 2) (t 3) ht hs hgt

private lemma card_three_sum_one_kernel :
    ∀ t0 t1 t2 t3 : ZMod 5,
      let t : Fin 4 → ZMod 5 := ![t0, t1, t2, t3]
      (∀ k, t k ≠ 0) →
      ∑ k, t k = 1 →
      (Finset.univ.image t).card = 3 →
      ∃ m : ZMod 5, (m = 1 ∨ m = 2 ∨ m = 3) ∧
        (∀ k, t k ≠ m) ∧
        (Finset.univ.filter (fun k => t k = m + 1)).card = 2 := by
  decide

/-- Exact missing/duplicated profile for nonzero 4-tuples over `ZMod 5` with `card = 3` and
    `sum = 1`: one value `m ∈ {1, 2, 3}` is omitted and `m + 1` appears twice. -/
theorem card_three_sum_one_profile (t : Fin 4 → ZMod 5)
    (ht : ∀ k, t k ≠ 0) (hs : ∑ k, t k = 1) (hc : (Finset.univ.image t).card = 3) :
    ∃ m : ZMod 5, (m = 1 ∨ m = 2 ∨ m = 3) ∧
      (∀ k, t k ≠ m) ∧
      (Finset.univ.filter (fun k => t k = m + 1)).card = 2 := by
  rw [fin4_eta t] at ht hs hc ⊢
  exact card_three_sum_one_kernel (t 0) (t 1) (t 2) (t 3) ht hs hc

private lemma card_three_sum_four_kernel :
    ∀ t0 t1 t2 t3 : ZMod 5,
      let t : Fin 4 → ZMod 5 := ![t0, t1, t2, t3]
      (∀ k, t k ≠ 0) →
      ∑ k, t k = 4 →
      (Finset.univ.image t).card = 3 →
      ∃ m : ZMod 5, (m = 2 ∨ m = 3 ∨ m = 4) ∧
        (∀ k, t k ≠ m) ∧
        (Finset.univ.filter (fun k => t k = m - 1)).card = 2 := by
  decide

/-- Exact missing/duplicated profile for nonzero 4-tuples over `ZMod 5` with `card = 3` and
    `sum = 4`: one value `m ∈ {2, 3, 4}` is omitted and `m - 1` appears twice. -/
theorem card_three_sum_four_profile (t : Fin 4 → ZMod 5)
    (ht : ∀ k, t k ≠ 0) (hs : ∑ k, t k = 4) (hc : (Finset.univ.image t).card = 3) :
    ∃ m : ZMod 5, (m = 2 ∨ m = 3 ∨ m = 4) ∧
      (∀ k, t k ≠ m) ∧
      (Finset.univ.filter (fun k => t k = m - 1)).card = 2 := by
  rw [fin4_eta t] at ht hs hc ⊢
  exact card_three_sum_four_kernel (t 0) (t 1) (t 2) (t 3) ht hs hc

/-- Helper: the `ZMod 5` cast of `Equiv.Perm.sign p` is either `1` or `4`. -/
lemma sign_zmod5_eq_one_or_four (p : Equiv.Perm (Fin 5)) :
    (((Equiv.Perm.sign p : ℤ)) : ZMod 5) = 1 ∨
    (((Equiv.Perm.sign p : ℤ)) : ZMod 5) = 4 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h
  · left; simp [h]
  · right; simp [h]; decide

/-- Under the hypotheses of `Hub_66a0b99b197b`, every permutation `p ∈ S_5` has image card
    strictly equal to `3`. -/
theorem hub_66a0b99b197b_every_perm_card_three
    (A : Fin 4 → Fin 5 → Fin 5 → ZMod 5)
    (hA : ∀ k : Fin 4, ∀ i j : Fin 5, A k i j ≠ 0)
    (hsum : ∀ σ : Equiv.Perm (Fin 5),
      (∑ k : Fin 4, ∏ i : Fin 5, A k i (σ i)) = (((Equiv.Perm.sign σ : ℤ)) : ZMod 5))
    (hgt2 : ¬ (∃ p : Equiv.Perm (Fin 5),
      (Finset.univ.image (fun k : Fin 4 => ∏ i : Fin 5, A k i (p i))).card ≤ 2))
    (p : Equiv.Perm (Fin 5)) :
    (Finset.univ.image (fun k : Fin 4 => ∏ i : Fin 5, A k i (p i))).card = 3 := by
  refine card_image_eq_three_of_gt_two _ ?_ ?_ ?_
  · intro k
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hA k i (p i))
  · rw [hsum p]
    exact sign_zmod5_eq_one_or_four p
  · intro hle
    exact hgt2 ⟨p, hle⟩

/-- Under `Hub_66a0b99b197b`, every even permutation `p` omits some `m ∈ {1, 2, 3}`
    and duplicates `m + 1`. -/
theorem hub_66a0b99b197b_even_perm_profile
    (A : Fin 4 → Fin 5 → Fin 5 → ZMod 5)
    (hA : ∀ k : Fin 4, ∀ i j : Fin 5, A k i j ≠ 0)
    (hsum : ∀ σ : Equiv.Perm (Fin 5),
      (∑ k : Fin 4, ∏ i : Fin 5, A k i (σ i)) = (((Equiv.Perm.sign σ : ℤ)) : ZMod 5))
    (hgt2 : ¬ (∃ p : Equiv.Perm (Fin 5),
      (Finset.univ.image (fun k : Fin 4 => ∏ i : Fin 5, A k i (p i))).card ≤ 2))
    (p : Equiv.Perm (Fin 5)) (heven : Equiv.Perm.sign p = 1) :
    ∃ m : ZMod 5, (m = 1 ∨ m = 2 ∨ m = 3) ∧
      (∀ k : Fin 4, (∏ i : Fin 5, A k i (p i)) ≠ m) ∧
      (Finset.univ.filter (fun k : Fin 4 => (∏ i : Fin 5, A k i (p i)) = m + 1)).card = 2 := by
  refine card_three_sum_one_profile _ ?_ ?_
    (hub_66a0b99b197b_every_perm_card_three A hA hsum hgt2 p)
  · intro k; exact Finset.prod_ne_zero_iff.mpr (fun i _ => hA k i (p i))
  · rw [hsum p, heven]; simp

/-- Under `Hub_66a0b99b197b`, every odd permutation `p` omits some `m ∈ {2, 3, 4}`
    and duplicates `m - 1`. -/
theorem hub_66a0b99b197b_odd_perm_profile
    (A : Fin 4 → Fin 5 → Fin 5 → ZMod 5)
    (hA : ∀ k : Fin 4, ∀ i j : Fin 5, A k i j ≠ 0)
    (hsum : ∀ σ : Equiv.Perm (Fin 5),
      (∑ k : Fin 4, ∏ i : Fin 5, A k i (σ i)) = (((Equiv.Perm.sign σ : ℤ)) : ZMod 5))
    (hgt2 : ¬ (∃ p : Equiv.Perm (Fin 5),
      (Finset.univ.image (fun k : Fin 4 => ∏ i : Fin 5, A k i (p i))).card ≤ 2))
    (p : Equiv.Perm (Fin 5)) (hodd : Equiv.Perm.sign p = -1) :
    ∃ m : ZMod 5, (m = 2 ∨ m = 3 ∨ m = 4) ∧
      (∀ k : Fin 4, (∏ i : Fin 5, A k i (p i)) ≠ m) ∧
      (Finset.univ.filter (fun k : Fin 4 => (∏ i : Fin 5, A k i (p i)) = m - 1)).card = 2 := by
  refine card_three_sum_four_profile _ ?_ ?_
    (hub_66a0b99b197b_every_perm_card_three A hA hsum hgt2 p)
  · intro k; exact Finset.prod_ne_zero_iff.mpr (fun i _ => hA k i (p i))
  · rw [hsum p, hodd]; simp; decide

/-! ## Section 2: Normalized `ZMod 5` Families, `V_rem`, and the `S_3` Product-Tuple Bridge -/

/-- Normalized 4-term full-support `Fin 5` family over `ZMod 5` with unit diagonal
    and negated sign sum `-sign(σ)` (matching brick `2nl`). -/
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

/-- The remaining 43-vector subspace `V_rem ⊂ V ⊂ e^⊥` after brick `2nl` eliminates the
    `(2,2,2,4)` and `(3,4,4,4)` orbits. -/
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

private lemma vrem_orbit_classification_kernel :
    ∀ v0 v1 v2 v3 : ZMod 5,
      let v : Fin 4 → ZMod 5 := ![v0, v1, v2, v3]
      InVRem v →
      (∀ k, v k = 0) ∨ IsOrbit0023 v ∨ IsOrbit0244 v ∨ IsOrbit0334 v ∨ IsOrbit2233 v := by
  decide

/-- Complete 5-orbit classification of `V_rem`. -/
theorem vrem_orbit_classification (v : Fin 4 → ZMod 5) (hv : InVRem v) :
    (∀ k, v k = 0) ∨ IsOrbit0023 v ∨ IsOrbit0244 v ∨ IsOrbit0334 v ∨ IsOrbit2233 v := by
  rw [fin4_eta v] at hv ⊢
  exact vrem_orbit_classification_kernel (v 0) (v 1) (v 2) (v 3) hv

/-- An `S_3` product 5-tuple `(t01, t02, t12, c1, c2)` over `(ZMod 5)^×` satisfies
    `t01 * t02 * t12 = c1 * c2`. -/
abbrev IsS3Tuple (t01 t02 t12 c1 c2 : ZMod 5) : Prop :=
  t01 ≠ 0 ∧ t02 ≠ 0 ∧ t12 ≠ 0 ∧ c1 ≠ 0 ∧ c2 ≠ 0 ∧ t01 * t02 * t12 = c1 * c2

/-- For any `IsNormalizedZMod5 B`, any `k : Fin 4`, and any three vertices `r, s, t`,
    the 3 edge weights and 2 3-cycle products form an `IsS3Tuple`. -/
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

/-- Product of `B k` along a swap `Equiv.swap r s` equals `edgeW B r s k`. -/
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

/-- Product of `B k` along the 3-cycle `(swap r s) * (swap s t)` (mapping `r ↦ s ↦ t ↦ r`)
    equals `B k r s * B k s t * B k t r`. -/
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

/-- Product factorization: for disjoint `swap i j` and `τ` fixing `i, j`,
    `permProd B k (swap i j * τ) = edgeW B i j k * permProd B k τ`. -/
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
    _ = (((Equiv.Perm.sign τ : ℤ)) : ZMod 5) + (-(((Equiv.Perm.sign τ : ℤ)) : ZMod 5)) := by
          rw [h1, h2, h3]
    _ = 0 := add_neg_cancel _

/-! ## Section 3: Exact 6-Solution `S_3` Rigidity for Orbit `(2, 2, 3, 3)` -/

/-- Two `S_3` product tuples over `ZMod 5` summing to `2 * sign(τ)`
    (`3` on transpositions, `2` on 3-cycles). -/
abbrev IsTwoTermS3Pair (a01 a02 a12 ac1 ac2 b01 b02 b12 bc1 bc2 : ZMod 5) : Prop :=
  IsS3Tuple a01 a02 a12 ac1 ac2 ∧
  IsS3Tuple b01 b02 b12 bc1 bc2 ∧
  a01 + b01 = 3 ∧ a02 + b02 = 3 ∧ a12 + b12 = 3 ∧
  ac1 + bc1 = 2 ∧ ac2 + bc2 = 2

/-- Finite `(ZMod 5)^4` kernel: if `a, b` form a 2-term `S_3` pair over `ZMod 5`,
    then (1) both 3-cycles are equal and `{ac1, bc1} = {3, 4}`;
    (2) every edge pair `(a_e, b_e)` lies in `{(1,2), (2,1), (4,4)}`;
    (3) exactly one of the three edges has `(a_e, b_e) = (4, 4)`. -/
theorem two_term_S3_rigidity_kernel :
    ∀ a01 a02 a12 ac1 : ZMod 5,
      IsTwoTermS3Pair a01 a02 a12 ac1 (a01 * a02 * a12 * ac1 ^ 3)
        (3 - a01) (3 - a02) (3 - a12) (2 - ac1) (2 - a01 * a02 * a12 * ac1 ^ 3) →
      (ac1 = a01 * a02 * a12 * ac1 ^ 3 ∧
        (2 - ac1) = (2 - a01 * a02 * a12 * ac1 ^ 3) ∧
        ((ac1 = 3 ∧ (2 - ac1) = 4) ∨ (ac1 = 4 ∧ (2 - ac1) = 3))) ∧
      ((a01 = 1 ∧ 3 - a01 = 2) ∨ (a01 = 2 ∧ 3 - a01 = 1) ∨ (a01 = 4 ∧ 3 - a01 = 4)) ∧
      ((a02 = 1 ∧ 3 - a02 = 2) ∨ (a02 = 2 ∧ 3 - a02 = 1) ∨ (a02 = 4 ∧ 3 - a02 = 4)) ∧
      ((a12 = 1 ∧ 3 - a12 = 2) ∨ (a12 = 2 ∧ 3 - a12 = 1) ∨ (a12 = 4 ∧ 3 - a12 = 4)) ∧
      ((a01 = 4 ∧ a02 ≠ 4 ∧ a12 ≠ 4) ∨
       (a02 = 4 ∧ a01 ≠ 4 ∧ a12 ≠ 4) ∨
       (a12 = 4 ∧ a01 ≠ 4 ∧ a02 ≠ 4)) := by
  decide

/-- Lifted 2-term `S_3` rigidity theorem for arbitrary `(a, b)` satisfying `IsTwoTermS3Pair`. -/
theorem two_term_S3_rigidity
    {a01 a02 a12 ac1 ac2 b01 b02 b12 bc1 bc2 : ZMod 5}
    (h : IsTwoTermS3Pair a01 a02 a12 ac1 ac2 b01 b02 b12 bc1 bc2) :
    (ac1 = ac2 ∧ bc1 = bc2 ∧ ((ac1 = 3 ∧ bc1 = 4) ∨ (ac1 = 4 ∧ bc1 = 3))) ∧
    ((a01 = 1 ∧ b01 = 2) ∨ (a01 = 2 ∧ b01 = 1) ∨ (a01 = 4 ∧ b01 = 4)) ∧
    ((a02 = 1 ∧ b02 = 2) ∨ (a02 = 2 ∧ b02 = 1) ∨ (a02 = 4 ∧ b02 = 4)) ∧
    ((a12 = 1 ∧ b12 = 2) ∨ (a12 = 2 ∧ b12 = 1) ∨ (a12 = 4 ∧ b12 = 4)) ∧
    ((a01 = 4 ∧ a02 ≠ 4 ∧ a12 ≠ 4) ∨
     (a02 = 4 ∧ a01 ≠ 4 ∧ a12 ≠ 4) ∨
     (a12 = 4 ∧ a01 ≠ 4 ∧ a02 ≠ 4)) := by
  rcases h with ⟨ha, hb, h01, h02, h12, hc1, hc2⟩
  have hac2 : ac2 = a01 * a02 * a12 * ac1 ^ 3 := by
    have hmul : ac2 * ac1 = a01 * a02 * a12 := by rw [mul_comm]; exact ha.2.2.2.2.2.symm
    calc ac2 = ac2 * (ac1 * ac1 ^ 3) := by rw [zmod5_mul_cube ac1 ha.2.2.2.1, mul_one]
      _ = (ac2 * ac1) * ac1 ^ 3 := by ring
      _ = a01 * a02 * a12 * ac1 ^ 3 := by rw [hmul]
  have hb01 : b01 = 3 - a01 := eq_sub_of_add_eq' h01
  have hb02 : b02 = 3 - a02 := eq_sub_of_add_eq' h02
  have hb12 : b12 = 3 - a12 := eq_sub_of_add_eq' h12
  have hbc1 : bc1 = 2 - ac1 := eq_sub_of_add_eq' hc1
  have hbc2 : bc2 = 2 - ac2 := eq_sub_of_add_eq' hc2
  subst hac2 hb01 hb02 hb12 hbc1 hbc2
  exact two_term_S3_rigidity_kernel a01 a02 a12 ac1 ⟨ha, hb, h01, h02, h12, hc1, hc2⟩

/-- Helper: from `2(p0 + p1) + 3(p2 + p3) = 0` and `p0 + p1 + p2 + p3 = -s` over `ZMod 5`,
    both `p0 + p1 = 2 * s` and `p2 + p3 = 2 * s`. -/
lemma split_2233_sums (p0 p1 p2 p3 s : ZMod 5)
    (hdot : 2 * p0 + 2 * p1 + 3 * p2 + 3 * p3 = 0)
    (hsum : p0 + p1 + p2 + p3 = -s) :
    p0 + p1 = 2 * s ∧ p2 + p3 = 2 * s := by
  have h5 : (5 : ZMod 5) = 0 := rfl
  have hp01 : p0 + p1 = 2 * s := by
    calc p0 + p1
        = 3 * (p0 + p1 + p2 + p3) - (2 * p0 + 2 * p1 + 3 * p2 + 3 * p3) := by ring
      _ = 3 * (-s) - 0 := by rw [hsum, hdot]
      _ = 2 * s := by
          have : (-3 : ZMod 5) = 2 := by decide
          calc 3 * (-s) - 0 = (-3 : ZMod 5) * s := by ring
            _ = 2 * s := by rw [this]
  have hp23 : p2 + p3 = 2 * s := by
    have : (-1 : ZMod 5) - 2 = 2 := by decide
    calc p2 + p3 = (p0 + p1 + p2 + p3) - (p0 + p1) := by ring
      _ = (-s) - 2 * s := by rw [hsum, hp01]
      _ = ((-1 : ZMod 5) - 2) * s := by ring
      _ = 2 * s := by rw [this]
  exact ⟨hp01, hp23⟩

/-- Main `(2, 2, 3, 3)` structural theorem for `IsNormalizedZMod5`:
    if `edgeV B i j = ![2, 2, 3, 3]`, then on any complementary triangle `{r, s, t}`
    disjoint from `{i, j}`:
    (1) for every `k : Fin 4`, the two 3-cycles on `{r, s, t}` are equal and lie in `{3, 4}`;
    (2) no complementary edge has any coordinate of `edgeV` equal to `4` (hence none is in
        `(0,2,4,4)` or `(0,3,3,4)`);
    (3) at least one of the three complementary edges lies in the `(2, 2, 3, 3)` orbit. -/
theorem orbit_2233_complementary_triangle
    {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    {i j r s t : Fin 5}
    (hij : i ≠ j) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (hri : r ≠ i) (hrj : r ≠ j) (hsi : s ≠ i) (hsj : s ≠ j) (hti : t ≠ i) (htj : t ≠ j)
    (hv : edgeV B i j = ![2, 2, 3, 3]) :
    (∀ k : Fin 4,
      B k r s * B k s t * B k t r = B k r t * B k t s * B k s r ∧
      (B k r s * B k s t * B k t r = 3 ∨ B k r s * B k s t * B k t r = 4)) ∧
    (∀ k : Fin 4, edgeV B r s k ≠ 4 ∧ edgeV B r t k ≠ 4 ∧ edgeV B s t k ≠ 4) ∧
    (IsOrbit2233 (edgeV B r s) ∨ IsOrbit2233 (edgeV B r t) ∨ IsOrbit2233 (edgeV B s t)) := by
  have hpair_eq : ∀ (τ : Equiv.Perm (Fin 5)), τ i = i → τ j = j →
      permProd B 0 τ + permProd B 1 τ = 2 * (((Equiv.Perm.sign τ : ℤ)) : ZMod 5) ∧
      permProd B 2 τ + permProd B 3 τ = 2 * (((Equiv.Perm.sign τ : ℤ)) : ZMod 5) := by
    intro τ hτi hτj
    have hdot := edgeV_dot_perm_fixing hB hij hτi hτj
    rw [hv, Fin.sum_univ_four] at hdot
    have hv0 : (![2, 2, 3, 3] : Fin 4 → ZMod 5) 0 = 2 := rfl
    have hv1 : (![2, 2, 3, 3] : Fin 4 → ZMod 5) 1 = 2 := rfl
    have hv2 : (![2, 2, 3, 3] : Fin 4 → ZMod 5) 2 = 3 := rfl
    have hv3 : (![2, 2, 3, 3] : Fin 4 → ZMod 5) 3 = 3 := rfl
    rw [hv0, hv1, hv2, hv3] at hdot
    have hsum := hB.sum_eq τ
    change ∑ k : Fin 4, permProd B k τ = _ at hsum
    rw [Fin.sum_univ_four] at hsum
    exact split_2233_sums _ _ _ _ _ hdot hsum
  have hsw_rs := hpair_eq (Equiv.swap r s)
    (Equiv.swap_apply_of_ne_of_ne hri.symm hsi.symm)
    (Equiv.swap_apply_of_ne_of_ne hrj.symm hsj.symm)
  have hsw_rt := hpair_eq (Equiv.swap r t)
    (Equiv.swap_apply_of_ne_of_ne hri.symm hti.symm)
    (Equiv.swap_apply_of_ne_of_ne hrj.symm htj.symm)
  have hsw_st := hpair_eq (Equiv.swap s t)
    (Equiv.swap_apply_of_ne_of_ne hsi.symm hti.symm)
    (Equiv.swap_apply_of_ne_of_ne hsj.symm htj.symm)
  have hcyc1_i : (Equiv.swap r s * Equiv.swap s t) i = i := by
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hsi.symm hti.symm,
          Equiv.swap_apply_of_ne_of_ne hri.symm hsi.symm]
  have hcyc1_j : (Equiv.swap r s * Equiv.swap s t) j = j := by
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hsj.symm htj.symm,
          Equiv.swap_apply_of_ne_of_ne hrj.symm hsj.symm]
  have hcyc2_i : (Equiv.swap r t * Equiv.swap t s) i = i := by
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hti.symm hsi.symm,
          Equiv.swap_apply_of_ne_of_ne hri.symm hti.symm]
  have hcyc2_j : (Equiv.swap r t * Equiv.swap t s) j = j := by
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne htj.symm hsj.symm,
          Equiv.swap_apply_of_ne_of_ne hrj.symm htj.symm]
  have hc1 := hpair_eq (Equiv.swap r s * Equiv.swap s t) hcyc1_i hcyc1_j
  have hc2 := hpair_eq (Equiv.swap r t * Equiv.swap t s) hcyc2_i hcyc2_j
  have hs_swap : ∀ {u v : Fin 5}, u ≠ v →
      (2 : ZMod 5) * (((Equiv.Perm.sign (Equiv.swap u v) : ℤ)) : ZMod 5) = 3 := by
    intro u v huv; rw [Equiv.Perm.sign_swap huv]; simp; decide
  have hs_cyc : ∀ {u v w : Fin 5}, u ≠ v → v ≠ w →
      (2 : ZMod 5) * (((Equiv.Perm.sign (Equiv.swap u v * Equiv.swap v w) : ℤ)) : ZMod 5) = 2 := by
    intro u v w huv hvw; rw [map_mul, Equiv.Perm.sign_swap huv, Equiv.Perm.sign_swap hvw]; simp
  rw [permProd_swap hB 0 hrs, permProd_swap hB 1 hrs,
      permProd_swap hB 2 hrs, permProd_swap hB 3 hrs, hs_swap hrs] at hsw_rs
  rw [permProd_swap hB 0 hrt, permProd_swap hB 1 hrt,
      permProd_swap hB 2 hrt, permProd_swap hB 3 hrt, hs_swap hrt] at hsw_rt
  rw [permProd_swap hB 0 hst, permProd_swap hB 1 hst,
      permProd_swap hB 2 hst, permProd_swap hB 3 hst, hs_swap hst] at hsw_st
  rw [permProd_cycle3 hB 0 hrs hrt hst, permProd_cycle3 hB 1 hrs hrt hst,
      permProd_cycle3 hB 2 hrs hrt hst, permProd_cycle3 hB 3 hrs hrt hst,
      hs_cyc hrs hst] at hc1
  rw [permProd_cycle3 hB 0 hrt hrs hst.symm, permProd_cycle3 hB 1 hrt hrs hst.symm,
      permProd_cycle3 hB 2 hrt hrs hst.symm, permProd_cycle3 hB 3 hrt hrs hst.symm,
      hs_cyc hrt hst.symm] at hc2
  have h01 : IsTwoTermS3Pair
      (edgeW B r s 0) (edgeW B r t 0) (edgeW B s t 0)
      (B 0 r s * B 0 s t * B 0 t r) (B 0 r t * B 0 t s * B 0 s r)
      (edgeW B r s 1) (edgeW B r t 1) (edgeW B s t 1)
      (B 1 r s * B 1 s t * B 1 t r) (B 1 r t * B 1 t s * B 1 s r) :=
    ⟨isS3Tuple_of_normalized hB 0 r s t, isS3Tuple_of_normalized hB 1 r s t,
     hsw_rs.1, hsw_rt.1, hsw_st.1, hc1.1, hc2.1⟩
  have h23 : IsTwoTermS3Pair
      (edgeW B r s 2) (edgeW B r t 2) (edgeW B s t 2)
      (B 2 r s * B 2 s t * B 2 t r) (B 2 r t * B 2 t s * B 2 s r)
      (edgeW B r s 3) (edgeW B r t 3) (edgeW B s t 3)
      (B 3 r s * B 3 s t * B 3 t r) (B 3 r t * B 3 t s * B 3 s r) :=
    ⟨isS3Tuple_of_normalized hB 2 r s t, isS3Tuple_of_normalized hB 3 r s t,
     hsw_rs.2, hsw_rt.2, hsw_st.2, hc1.2, hc2.2⟩
  have r01 := two_term_S3_rigidity h01
  have r23 := two_term_S3_rigidity h23
  refine ⟨?_, ?_, ?_⟩
  · intro k
    fin_cases k
    · exact ⟨r01.1.1, r01.1.2.2.imp And.left And.left⟩
    · exact ⟨r01.1.2.1, r01.1.2.2.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)⟩
    · exact ⟨r23.1.1, r23.1.2.2.imp And.left And.left⟩
    · exact ⟨r23.1.2.1, r23.1.2.2.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)⟩
  · have hno4_fst : ∀ a b : ZMod 5,
        ((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨ (a = 4 ∧ b = 4)) → a + 1 ≠ 4 := by decide
    have hno4_snd : ∀ a b : ZMod 5,
        ((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨ (a = 4 ∧ b = 4)) → b + 1 ≠ 4 := by decide
    intro k
    unfold edgeV
    fin_cases k
    · exact ⟨hno4_fst _ _ r01.2.1, hno4_fst _ _ r01.2.2.1, hno4_fst _ _ r01.2.2.2.1⟩
    · exact ⟨hno4_snd _ _ r01.2.1, hno4_snd _ _ r01.2.2.1, hno4_snd _ _ r01.2.2.2.1⟩
    · exact ⟨hno4_fst _ _ r23.2.1, hno4_fst _ _ r23.2.2.1, hno4_fst _ _ r23.2.2.2.1⟩
    · exact ⟨hno4_snd _ _ r23.2.1, hno4_snd _ _ r23.2.2.1, hno4_snd _ _ r23.2.2.2.1⟩
  · have hmk_k : ∀ v0 v1 v2 v3 : ZMod 5,
        ((v0 = 2 ∧ v1 = 3) ∨ (v0 = 3 ∧ v1 = 2)) →
        ((v2 = 2 ∧ v3 = 3) ∨ (v2 = 3 ∧ v3 = 2)) →
        IsOrbit2233 ![v0, v1, v2, v3] := by
      decide
    have hmk : ∀ v : Fin 4 → ZMod 5,
        ((v 0 = 2 ∧ v 1 = 3) ∨ (v 0 = 3 ∧ v 1 = 2)) →
        ((v 2 = 2 ∧ v 3 = 3) ∨ (v 2 = 3 ∧ v 3 = 2)) →
        IsOrbit2233 v := by
      intro v h1 h2; rw [fin4_eta v]; exact hmk_k (v 0) (v 1) (v 2) (v 3) h1 h2
    have hshift : ∀ a b : ZMod 5,
        ((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨ (a = 4 ∧ b = 4)) → a ≠ 4 →
        ((a + 1 = 2 ∧ b + 1 = 3) ∨ (a + 1 = 3 ∧ b + 1 = 2)) := by
      decide
    rcases r01.2.2.2.2 with ⟨_, h01_rt, h01_st⟩ | ⟨_, h01_rs, h01_st⟩ | ⟨_, h01_rs, h01_rt⟩ <;>
    rcases r23.2.2.2.2 with ⟨_, h23_rt, h23_st⟩ | ⟨_, h23_rs, h23_st⟩ | ⟨_, h23_rs, h23_rt⟩
    · exact Or.inr (Or.inl (hmk _ (hshift _ _ r01.2.2.1 h01_rt) (hshift _ _ r23.2.2.1 h23_rt)))
    · exact Or.inr (Or.inr (hmk _ (hshift _ _ r01.2.2.2.1 h01_st) (hshift _ _ r23.2.2.2.1 h23_st)))
    · exact Or.inr (Or.inl (hmk _ (hshift _ _ r01.2.2.1 h01_rt) (hshift _ _ r23.2.2.1 h23_rt)))
    · exact Or.inr (Or.inr (hmk _ (hshift _ _ r01.2.2.2.1 h01_st) (hshift _ _ r23.2.2.2.1 h23_st)))
    · exact Or.inl (hmk _ (hshift _ _ r01.2.1 h01_rs) (hshift _ _ r23.2.1 h23_rs))
    · exact Or.inl (hmk _ (hshift _ _ r01.2.1 h01_rs) (hshift _ _ r23.2.1 h23_rs))
    · exact Or.inr (Or.inl (hmk _ (hshift _ _ r01.2.2.1 h01_rt) (hshift _ _ r23.2.2.1 h23_rt)))
    · exact Or.inl (hmk _ (hshift _ _ r01.2.1 h01_rs) (hshift _ _ r23.2.1 h23_rs))
    · exact Or.inl (hmk _ (hshift _ _ r01.2.1 h01_rs) (hshift _ _ r23.2.1 h23_rs))

/-! ## Section 4: Exact `(0, 2, 4, 4)` Rigidity (8 of 12 `(P_0, P_1)` Solutions Killed) -/

private lemma orth_0244_no_orbit_2233_kernel :
    ∀ v0 v1 v2 v3 : ZMod 5,
      let v : Fin 4 → ZMod 5 := ![v0, v1, v2, v3]
      InVRem v →
      (∑ k : Fin 4, (![0, 2, 4, 4] : Fin 4 → ZMod 5) k * v k) = 0 →
      ¬ IsOrbit2233 v := by
  decide

/-- Vectors in `V_rem` orthogonal to `![0, 2, 4, 4]` never lie in `IsOrbit2233`. -/
theorem orth_0244_no_orbit_2233 (v : Fin 4 → ZMod 5) (hv : InVRem v)
    (horth : (∑ k : Fin 4, (![0, 2, 4, 4] : Fin 4 → ZMod 5) k * v k) = 0) :
    ¬ IsOrbit2233 v := by
  rw [fin4_eta v] at hv horth ⊢
  exact orth_0244_no_orbit_2233_kernel (v 0) (v 1) (v 2) (v 3) hv horth

/-- `S_3` equation `P_0 + 3 * P_1 = -sign` forced by `edgeV B i j = ![0, 2, 4, 4]`. -/
abbrev IsOrbit0244P01 (a01 a02 a12 ac1 ac2 b01 b02 b12 bc1 bc2 : ZMod 5) : Prop :=
  IsS3Tuple a01 a02 a12 ac1 ac2 ∧
  IsS3Tuple b01 b02 b12 bc1 bc2 ∧
  a01 + 3 * b01 = 1 ∧ a02 + 3 * b02 = 1 ∧ a12 + 3 * b12 = 1 ∧
  ac1 + 3 * bc1 = 4 ∧ ac2 + 3 * bc2 = 4

/-- Exact 12-solution classification of `IsOrbit0244P01` over `ZMod 5`. -/
theorem orbit_0244_P01_twelve_cases :
    ∀ b01 b02 b12 bc1 : ZMod 5,
      IsOrbit0244P01 (1 - 3 * b01) (1 - 3 * b02) (1 - 3 * b12) (4 - 3 * bc1)
        (4 - 3 * (b01 * b02 * b12 * bc1 ^ 3)) b01 b02 b12 bc1 (b01 * b02 * b12 * bc1 ^ 3) →
      (b01, b02, b12, bc1) ∈
        ([(1, 3, 3, 1), (1, 3, 3, 4), (3, 1, 3, 1), (3, 1, 3, 4),
          (3, 3, 1, 1), (3, 3, 1, 4), (3, 3, 3, 1), (3, 3, 3, 2),
          (3, 3, 4, 1), (3, 4, 3, 1), (4, 3, 3, 1), (4, 4, 4, 2)] :
          List (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5)) := by
  decide

/-- Predicate that `(b01, b02, b12, bc1)` extends to a `(P_2, P_3)` pair with
    `P_2 + P_3 = 2 * P_1` and all three complementary edges in `V_rem`. -/
abbrev HasVRemExtension0244 (b01 b02 b12 bc1 : ZMod 5) : Prop :=
  ∃ c01 c02 c12 cc1 : ZMod 5,
    IsS3Tuple c01 c02 c12 cc1 (c01 * c02 * c12 * cc1 ^ 3) ∧
    IsS3Tuple (2 * b01 - c01) (2 * b02 - c02) (2 * b12 - c12) (2 * bc1 - cc1)
      (2 * (b01 * b02 * b12 * bc1 ^ 3) - c01 * c02 * c12 * cc1 ^ 3) ∧
    InVRem ![1 - 3 * b01 + 1, b01 + 1, c01 + 1, 2 * b01 - c01 + 1] ∧
    InVRem ![1 - 3 * b02 + 1, b02 + 1, c02 + 1, 2 * b02 - c02 + 1] ∧
    InVRem ![1 - 3 * b12 + 1, b12 + 1, c12 + 1, 2 * b12 - c12 + 1]

/-- Eight of the twelve `(P_0, P_1)` solutions for orbit `(0, 2, 4, 4)` have ZERO `V_rem`
    extensions `(P_2, P_3)` on the complementary triangle. -/
theorem orbit_0244_kill_eight_dead_cases :
    ¬ HasVRemExtension0244 1 3 3 1 ∧
    ¬ HasVRemExtension0244 1 3 3 4 ∧
    ¬ HasVRemExtension0244 3 1 3 1 ∧
    ¬ HasVRemExtension0244 3 1 3 4 ∧
    ¬ HasVRemExtension0244 3 3 1 1 ∧
    ¬ HasVRemExtension0244 3 3 1 4 ∧
    ¬ HasVRemExtension0244 3 3 3 1 ∧
    ¬ HasVRemExtension0244 3 3 3 2 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Combined `(0, 2, 4, 4)` survivor rigidity theorem: any `(P_0, P_1)` solving
    `IsOrbit0244P01` with a `V_rem` extension `(P_2, P_3)` must be one of the 4 surviving
    tuples, so every edge pair `(w_0, w_1)` is `(4, 4)` or `(2, 3)`, and at least one
    edge has `(w_0, w_1) = (4, 4)` (i.e. `(v_0, v_1) = (0, 0)`). -/
theorem orbit_0244_P01_survivor_rigidity
    (b01 b02 b12 bc1 : ZMod 5)
    (h12 : IsOrbit0244P01 (1 - 3 * b01) (1 - 3 * b02) (1 - 3 * b12) (4 - 3 * bc1)
             (4 - 3 * (b01 * b02 * b12 * bc1 ^ 3)) b01 b02 b12 bc1 (b01 * b02 * b12 * bc1 ^ 3))
    (hext : HasVRemExtension0244 b01 b02 b12 bc1) :
    (b01, b02, b12, bc1) ∈
      ([(3, 3, 4, 1), (3, 4, 3, 1), (4, 3, 3, 1), (4, 4, 4, 2)] :
        List (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5)) := by
  have hmem := orbit_0244_P01_twelve_cases b01 b02 b12 bc1 h12
  have hkill := orbit_0244_kill_eight_dead_cases
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem ⊢
  rcases hmem with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
                   ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
                   ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
                   ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact absurd hext hkill.1
  · exact absurd hext hkill.2.1
  · exact absurd hext hkill.2.2.1
  · exact absurd hext hkill.2.2.2.1
  · exact absurd hext hkill.2.2.2.2.1
  · exact absurd hext hkill.2.2.2.2.2.1
  · exact absurd hext hkill.2.2.2.2.2.2.1
  · exact absurd hext hkill.2.2.2.2.2.2.2
  · left; exact ⟨rfl, rfl, rfl, rfl⟩
  · right; left; exact ⟨rfl, rfl, rfl, rfl⟩
  · right; right; left; exact ⟨rfl, rfl, rfl, rfl⟩
  · right; right; right; exact ⟨rfl, rfl, rfl, rfl⟩

private lemma vrem_pair_00_or_34_kernel :
    ∀ v0 v1 v2 v3 : ZMod 5,
      let v : Fin 4 → ZMod 5 := ![v0, v1, v2, v3]
      InVRem v →
      ((v0 = 0 ∧ v1 = 0) ∨ (v0 = 3 ∧ v1 = 4)) →
      ¬ IsOrbit0244 v ∧ ¬ IsOrbit2233 v := by
  decide

/-- Any vector `v ∈ V_rem` with `(v 0, v 1) ∈ {(0, 0), (3, 4)}` cannot lie in `IsOrbit0244`
    or `IsOrbit2233`. -/
theorem vrem_pair_00_or_34_excludes_0244_and_2233 (v : Fin 4 → ZMod 5) (hv : InVRem v)
    (hp : (v 0 = 0 ∧ v 1 = 0) ∨ (v 0 = 3 ∧ v 1 = 4)) :
    ¬ IsOrbit0244 v ∧ ¬ IsOrbit2233 v := by
  rw [fin4_eta v] at hv ⊢
  exact vrem_pair_00_or_34_kernel (v 0) (v 1) (v 2) (v 3) hv hp

/-! ## Section 5: Sharpness BREAK Witnesses -/

/-- BREAK 1: `![1, 2, 3, 4]` has 4 distinct nonzero entries over `ZMod 5` (sum `0`),
    proving the `sum = ±1` hypothesis is sharp in `card_image_ne_four_of_sum_sign`. -/
theorem break_card_four_sum_zero :
    let t : Fin 4 → ZMod 5 := ![1, 2, 3, 4]
    (∀ k, t k ≠ 0) ∧ (∑ k, t k) = 0 ∧ (Finset.univ.image t).card = 4 := by
  decide

/-- BREAK 2: Explicit 2-term `S_3` solution `(1, 1, 4, 3, 3)` + `(2, 2, 4, 4, 4)` over `ZMod 5`,
    proving orbit `(2, 2, 3, 3)` is not eliminated by `S_3` alone (unlike `(2,2,2,4)` and
    `(3,4,4,4)` in brick `2nl`). -/
theorem break_two_term_S3_exists :
    IsTwoTermS3Pair 1 1 4 3 3 2 2 4 4 4 := by
  decide

end KBL.PermDetZMod5OrbitStruct
