import Mathlib

/-!
# PermDetZMod5PureRegime — Star-gauge normalization, 4-cycle identities, and the
  5-cycle-free law of the pure `{0000, 0023}` regime on `K_5` for `74a155dd9008`

Row that needs it: `74a155dd9008` (open 30p, piece 1 of 3 of `4b71a43678c7`), whose ask reads
"Scale rows to normalize first; proof or certified split."

## Verbose IM Frame (DMP / PDL)
- **COUNT:** 1 star-gauge normalization (`starGauge`, `starGauge_permProd`,
  `starGauge_isNormalized`, `starGauge_row_zero`); 3 four-cycle identities
  (`permProd_cycle4`, `sum_permProd_cycle4`, `cycle4_eq_two_cycle3`); 3 pure-regime laws
  (`disjoint_0023_complement`, `no_0023_five_cycle`, `pureRegime_exists_K4_three_zeros`);
  2 sharpness BREAK witnesses.
- **WHY-LINKS:**
  - Extends `2nl` (`PermDetZMod5DiagObs.lean`), `2nn` (`PermDetZMod5OrbitCollapse.lean`) and
    `2no` (`PermDetZMod5TriangleLaws.lean`).
  - The exploratory search of hunt/2026-12-27-1150 fixed the first row of every matrix to 1
    and reported that "In the regime where every edge is 0000 or 0023, every surviving K4 has
    exactly one 0000 edge". This file formalizes the gauge that search assumes, the 4-cycle
    checks it uses, and the `K_5`-level consequence of the disjoint-support law. It does NOT
    formalize the search's claim that a surviving `K_4` has exactly one zero edge.
  - Disjoint `0023` edges have complementary supports. On a 5-cycle of `0023` edges, an edge
    and the cross edge joining it to a disjoint edge cannot both be complementary to the same
    spoke. Hence no 5-cycle of `0023` edges exists.
  - A graph on 5 vertices with no 5-cycle has a 4-vertex subset with at least 3 non-edges.
- **TICKS:** algebraic identities over `ZMod 5`, a 625-case kernel for `0023` vectors, and a
  1024-case Boolean kernel over the ten edges of `K_5`.
- **BREAK:**
  1. `break_K23_three_zeros`: `K_{2,3}` has no 5-cycle and its best `K_4` has exactly 3
     non-edges, so the bound 3 is sharp for the graph statement.
  2. `break_0023_adjacent_same_support`: two equal `0023` vectors are not complementary, so
     the disjointness hypothesis is needed.

Created with AI assistance (pnp/2026-12-27-1158).
-/

namespace KBL.PermDetZMod5PureRegime

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

open Equiv Finset

set_option synthInstance.maxSize 1024

lemma fin4_eta (v : Fin 4 → ZMod 5) : v = ![v 0, v 1, v 2, v 3] := by
  funext k; fin_cases k <;> rfl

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

abbrev IsOrbit0023 (v : Fin 4 → ZMod 5) : Prop :=
  (Finset.univ.filter (fun k => v k = 0)).card = 2 ∧
  (Finset.univ.filter (fun k => v k = 2)).card = 1 ∧
  (Finset.univ.filter (fun k => v k = 3)).card = 1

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
  simp [hij.symm]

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

lemma edgeW_comm (B : Fin 4 → Fin 5 → Fin 5 → ZMod 5) (i j : Fin 5) :
    edgeW B i j = edgeW B j i := by
  funext k; exact mul_comm _ _

lemma edgeV_comm (B : Fin 4 → Fin 5 → Fin 5 → ZMod 5) (i j : Fin 5) :
    edgeV B i j = edgeV B j i := by
  funext k; unfold edgeV; rw [edgeW_comm]

/-! ## Section 1: Star gauge -/

/-- Diagonal conjugation fixing row `0` to ones: `C i j = B 0 i * B i j * (B 0 j)^3`. -/
def starGauge (B : Fin 4 → Fin 5 → Fin 5 → ZMod 5) (k : Fin 4) (i j : Fin 5) : ZMod 5 :=
  B k 0 i * B k i j * B k 0 j ^ 3

private lemma zmod5_mul_cube : ∀ x : ZMod 5, x ≠ 0 → x * x ^ 3 = 1 := by decide

theorem starGauge_row_zero {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    (k : Fin 4) (j : Fin 5) : starGauge B k 0 j = 1 := by
  unfold starGauge
  rw [hB.diag k 0, one_mul]
  exact zmod5_mul_cube _ (hB.nonzero k 0 j)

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
    unfold starGauge
    rw [hB.diag k i, mul_one]
    exact zmod5_mul_cube _ (hB.nonzero k 0 i)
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

/-- In star gauge the first column is the edge weight itself. -/
theorem starGauge_col_zero {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    (k : Fin 4) (i : Fin 5) : starGauge B k i 0 = edgeW B 0 i k := by
  unfold starGauge edgeW
  rw [hB.diag k 0]; ring

/-! ## Section 2: Four-cycles -/

/-- The 4-cycle `a → b → c → d → a`. -/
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
  have hd : σ d = a := by
    simp [σ, cycle4, Equiv.Perm.mul_apply]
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
  rw [hcongr] at h
  simpa using h

/-- A 4-cycle times its diagonal edge weight is the product of the two 3-cycles on that diagonal. -/
theorem cycle4_eq_two_cycle3 (B : Fin 4 → Fin 5 → Fin 5 → ZMod 5) (k : Fin 4) (a b c d : Fin 5) :
    (B k a b * B k b c * B k c d * B k d a) * edgeW B a c k =
      (B k a b * B k b c * B k c a) * (B k a c * B k c d * B k d a) := by
  unfold edgeW; ring

/-- The two orientations of a 4-cycle multiply to the product of its four edge weights. -/
theorem cycle4_mul_reverse (B : Fin 4 → Fin 5 → Fin 5 → ZMod 5) (k : Fin 4) (a b c d : Fin 5) :
    (B k a b * B k b c * B k c d * B k d a) * (B k a d * B k d c * B k c b * B k b a) =
      edgeW B a b k * edgeW B b c k * edgeW B c d k * edgeW B d a k := by
  unfold edgeW; ring

/-! ## Section 3: The pure `{0000, 0023}` regime -/

/-- Two vectors have complementary supports. -/
def Compl (u v : Fin 4 → ZMod 5) : Prop := ∀ k, (u k = 0) ↔ (v k ≠ 0)

instance (u v : Fin 4 → ZMod 5) : Decidable (Compl u v) := by unfold Compl; infer_instance

lemma Compl.symm {u v : Fin 4 → ZMod 5} (h : Compl u v) : Compl v u := by
  intro k; have := h k; tauto

lemma Compl.trans {u v w : Fin 4 → ZMod 5} (h1 : Compl u v) (h2 : Compl v w) :
    ∀ k, (u k = 0) ↔ (w k = 0) := by
  intro k; have := h1 k; have := h2 k; tauto

lemma Compl.not_same {u v : Fin 4 → ZMod 5} (h : Compl u v)
    (hs : ∀ k, (u k = 0) ↔ (v k = 0)) : False := by
  have a := h 0; have b := hs 0; tauto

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

lemma orbit0023_sum {u : Fin 4 → ZMod 5} (hu : IsOrbit0023 u) : ∑ k, u k = 0 := by
  rw [Fin.sum_univ_four]
  rw [fin4_eta u] at hu
  exact orbit0023_sum_kernel _ _ _ _ hu

/-- Orthogonal `0023` vectors have complementary supports. -/
theorem orth_0023_compl {u v : Fin 4 → ZMod 5} (hu : IsOrbit0023 u) (hv : IsOrbit0023 v)
    (horth : ∑ k, u k * v k = 0) : Compl u v := by
  obtain ⟨p, q, hp, hq, hr⟩ : ∃ p q : Fin 4, u p = 2 ∧ u q = 3 ∧ ∀ k, k ≠ p → k ≠ q → u k = 0 := by
    have hu' := hu; rw [fin4_eta u] at hu'
    have := orbit0023_coords_kernel _ _ _ _ hu'
    rwa [← fin4_eta u] at this
  have hpq : p ≠ q := by rintro rfl; rw [hp] at hq; exact absurd hq (by decide)
  have hsum : ∑ k, u k * v k = u p * v p + u q * v q := by
    rw [← Finset.sum_subset (Finset.subset_univ ({p, q} : Finset (Fin 4)))]
    · exact Finset.sum_pair hpq
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [hr k hk.1 hk.2, zero_mul]
  rw [hsum, hp, hq] at horth
  have heq : v p = v q := by
    have key : ∀ x y : ZMod 5, 2 * x + 3 * y = 0 → x = y := by decide
    exact key _ _ horth
  have hz : v p = 0 ∧ ∀ k, k ≠ p → k ≠ q → v k ≠ 0 := by
    have hv' := hv; rw [fin4_eta v] at hv'
    have := orbit0023_eq_zero_kernel _ _ _ _ hv' p q hpq
    rw [← fin4_eta v] at this
    exact this heq
  intro k
  by_cases hkp : k = p
  · subst hkp; rw [hp, hz.1]; decide
  by_cases hkq : k = q
  · subst hkq; rw [hq, ← heq, hz.1]; decide
  rw [hr k hkp hkq]
  exact ⟨fun _ => hz.2 k hkp hkq, fun _ => rfl⟩

theorem disjoint_0023_complement {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    {i j r s : Fin 5} (hij : i ≠ j) (hrs : r ≠ s)
    (hir : i ≠ r) (his : i ≠ s) (hjr : j ≠ r) (hjs : j ≠ s)
    (hu : IsOrbit0023 (edgeV B i j)) (hv : IsOrbit0023 (edgeV B r s)) :
    Compl (edgeV B i j) (edgeV B r s) := by
  have h := edgeV_dot_permProd_eq_zero hB hij (Equiv.swap r s)
    (Equiv.swap_apply_of_ne_of_ne hir his) (Equiv.swap_apply_of_ne_of_ne hjr hjs)
  simp_rw [permProd_swap hB _ hrs] at h
  apply orth_0023_compl hu hv
  have : ∑ k, edgeV B i j k * edgeV B r s k =
      (∑ k, edgeV B i j k * edgeW B r s k) + ∑ k, edgeV B i j k := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold edgeV; ring
  rw [this, h, orbit0023_sum hu, add_zero]

/-- No 5-cycle `a b c d e` of `0023` edges. -/
theorem no_0023_five_cycle {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    {a b c d e : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hbc : b ≠ c)
    (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (h1 : IsOrbit0023 (edgeV B a b)) (h2 : IsOrbit0023 (edgeV B b c))
    (h3 : IsOrbit0023 (edgeV B c d)) (h4 : IsOrbit0023 (edgeV B d e))
    (h5 : IsOrbit0023 (edgeV B e a)) : False := by
  -- ab ~ cd ~ ea ~ bc ~ de ~ ab : an odd cycle of complementations
  have c13 := disjoint_0023_complement hB hab hcd hac had hbc hbd h1 h3
  have c35 := disjoint_0023_complement hB hcd hae.symm hce hac.symm hde had.symm h3 h5
  have c52 := disjoint_0023_complement hB hae.symm hbc hbe.symm hce.symm hab hac h5 h2
  have c24 := disjoint_0023_complement hB hbc hde hbd hbe hcd hce h2 h4
  have c41 := disjoint_0023_complement hB hde hab had.symm hbd.symm hae.symm hbe.symm h4 h1
  have s1 := Compl.trans c13 c35
  have s2 := Compl.trans c52 c24
  exact Compl.not_same c41 (fun k => ((s1 k).trans (s2 k)).symm)

/-! ## Section 4: The `K_5` graph consequence -/

/-- Every edge of `K_5` is zero or `0023`. -/
def PureRegime (B : Fin 4 → Fin 5 → Fin 5 → ZMod 5) : Prop :=
  ∀ i j : Fin 5, i ≠ j → edgeV B i j = 0 ∨ IsOrbit0023 (edgeV B i j)

/-- Number of non-edges among the six pairs avoiding `v`. -/
def zerosAvoiding (g : Fin 5 → Fin 5 → Bool) (v : Fin 5) : ℕ :=
  ((Finset.univ : Finset (Fin 5 × Fin 5)).filter
    (fun p => p.1 < p.2 ∧ p.1 ≠ v ∧ p.2 ≠ v ∧ g p.1 p.2 = false)).card

/-- Boolean graph on `K_5` from its ten edges. -/
def mkG (e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool) : Fin 5 → Fin 5 → Bool :=
  ![![false, e01, e02, e03, e04], ![e01, false, e12, e13, e14], ![e02, e12, false, e23, e24],
    ![e03, e13, e23, false, e34], ![e04, e14, e24, e34, false]]

private def z (b : Bool) : ℕ := if b then 0 else 1

private lemma graph_kernel : ∀ e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool,
    -- the twelve 5-cycles of K_5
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
     3 ≤ z e01 + z e02 + z e03 + z e12 + z e13 + z e23) := by
  decide

lemma zerosAvoiding_mkG (e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool) :
    let g := mkG e01 e02 e03 e04 e12 e13 e14 e23 e24 e34
    zerosAvoiding g 0 = z e12 + z e13 + z e14 + z e23 + z e24 + z e34 ∧
    zerosAvoiding g 1 = z e02 + z e03 + z e04 + z e23 + z e24 + z e34 ∧
    zerosAvoiding g 2 = z e01 + z e03 + z e04 + z e13 + z e14 + z e34 ∧
    zerosAvoiding g 3 = z e01 + z e02 + z e04 + z e12 + z e14 + z e24 ∧
    zerosAvoiding g 4 = z e01 + z e02 + z e03 + z e12 + z e13 + z e23 := by
  decide +revert

/-- The `0023`-edge graph of `B`. -/
def g0023 (B : Fin 4 → Fin 5 → Fin 5 → ZMod 5) (i j : Fin 5) : Bool :=
  decide (i ≠ j ∧ IsOrbit0023 (edgeV B i j))

lemma g0023_comm (B : Fin 4 → Fin 5 → Fin 5 → ZMod 5) (i j : Fin 5) :
    g0023 B i j = g0023 B j i := by
  unfold g0023; rw [edgeV_comm]; simp [ne_comm]

lemma g0023_eq_mkG (B : Fin 4 → Fin 5 → Fin 5 → ZMod 5) :
    g0023 B = mkG (g0023 B 0 1) (g0023 B 0 2) (g0023 B 0 3) (g0023 B 0 4) (g0023 B 1 2)
      (g0023 B 1 3) (g0023 B 1 4) (g0023 B 2 3) (g0023 B 2 4) (g0023 B 3 4) := by
  funext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact g0023_comm B _ _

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

/-- In any normalized family some `K_4` has at least three edges outside `0023`. -/
theorem exists_K4_three_non0023 {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B) :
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

/-- Number of zero edges among the six pairs avoiding `v`. -/
def zeroEdgesAvoiding (B : Fin 4 → Fin 5 → Fin 5 → ZMod 5) (v : Fin 5) : ℕ :=
  ((Finset.univ : Finset (Fin 5 × Fin 5)).filter
    (fun p => p.1 < p.2 ∧ p.1 ≠ v ∧ p.2 ≠ v ∧ edgeV B p.1 p.2 = 0)).card

/-- In the pure `{0000, 0023}` regime some `K_4` carries at least three zero edges. -/
theorem pureRegime_exists_K4_three_zeros {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5}
    (hB : IsNormalizedZMod5 B) (hP : PureRegime B) :
    ∃ v : Fin 5, 3 ≤ zeroEdgesAvoiding B v := by
  obtain ⟨v, hv⟩ := exists_K4_three_non0023 hB
  refine ⟨v, ?_⟩
  have : zeroEdgesAvoiding B v = zerosAvoiding (g0023 B) v := by
    unfold zeroEdgesAvoiding zerosAvoiding
    congr 1
    apply Finset.filter_congr
    intro p _
    constructor
    · rintro ⟨hlt, h1, h2, hz⟩
      refine ⟨hlt, h1, h2, ?_⟩
      unfold g0023; rw [hz]; simp [IsOrbit0023]
    · rintro ⟨hlt, h1, h2, hf⟩
      refine ⟨hlt, h1, h2, ?_⟩
      have hne := ne_of_lt hlt
      rcases hP p.1 p.2 hne with h | h
      · exact h
      · simp [g0023, hne, h] at hf
  rw [this]; exact hv

/-! ## Section 5: BREAK witnesses -/

/-- `K_{2,3}` with sides `{0,1}` and `{2,3,4}`: no 5-cycle, and at most 3 non-edges per `K_4`. -/
theorem break_K23_three_zeros :
    let g := mkG false true true true true true true false false false
    (∀ v, zerosAvoiding g v ≤ 3) ∧ zerosAvoiding g 0 = 3 := by
  decide

/-- Equal `0023` vectors are not complementary. -/
theorem break_0023_adjacent_same_support :
    IsOrbit0023 ![0, 0, 2, 3] ∧ ¬ Compl ![0, 0, 2, 3] ![0, 0, 2, 3] := by
  decide

end KBL.PermDetZMod5PureRegime
