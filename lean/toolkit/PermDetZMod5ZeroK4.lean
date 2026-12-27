import Mathlib

/-!
# PermDetZMod5ZeroK4 — Pure-Regime `K_4` Cherry Exclusion and Full Refutation of
  the Pure `{0000, 0023}` Regime on `K_5` for `74a155dd9008`

Row that needs it: `74a155dd9008` (open step after brick `2np`).

## Verbose IM Frame (DMP / PDL)
- **COUNT:**
  - 1 vertex/index symmetry & star-gauge layer (`IsNormalizedZMod5.reindex`,
    `IsNormalizedZMod5.permVerts`, `starGauge`, `starGauge_isNormalized`,
    `starGauge_row_zero`, `starGauge_col_zero`, `starGauge_edgeW`, `starGauge_pureRegime`);
  - 1 self-contained `2np` pure-regime `K_5` foundation (`disjoint_0023_complement`,
    `no_0023_five_cycle`, `exists_K4_three_non0023`, `pureRegime_exists_K4_three_zeros`);
  - 1 computational reflection soundness theorem (`checkCase_sound`) + 4 canonical pure-cherry
    kernel certificates (`checkCase_4444_4444`, `checkCase_4444_1244`, `checkCase_1244_4444`,
    `checkCase_1244_4412`);
  - 1 local pure-cherry exclusion (`no_pure_adjacent_zero_edges`) + 3 shape corollaries
    (`no_pure_zero_triangle`, `no_pure_zero_star`, `no_pure_zero_path`) + uniform `K_4`
    upper bound (`pureRegime_zeroEdgesAvoiding_le_two`);
  - 1 main G1 refutation theorem (`pureRegime_false`);
  - 2 sharpness BREAK witnesses (`break_nonpure_K4_four_zeros`, `break_pure_cherry_S3_realized`).
- **WHY-LINKS:**
  - Directly closes the open step after brick `2np` (`PermDetZMod5PureRegime.lean`) and uses
    the index-reindexing invariance pattern of brick `2no` (`PermDetZMod5TriangleLaws.lean`)
    for row `74a155dd9008`.
  - Brick `2np` established `pureRegime_exists_K4_three_zeros`: any normalized pure-regime
    family `B` on `K_5` has some `K_4` (avoiding a vertex `v`) carrying at least 3 zero edges
    (`edgeV = 0`, equivalently `edgeW = 4444`).
  - Every 3-edge subgraph of `K_4` (triangle, star, or path) contains two adjacent edges
    (a cherry). Thus ruling out two adjacent zero edges in a pure `K_4` gives
    `zeroEdgesAvoiding B v ≤ 2` for every `v : Fin 5`, immediately contradicting
    `pureRegime_exists_K4_three_zeros` and proving `pureRegime_false`.
  - In star gauge at the cherry apex `0` with `edgeW B 0 1 = edgeW B 0 2 = ![4, 4, 4, 4]`,
    the disjoint-support law (`disjoint_0023_complement`) on `(1, 2)` vs `(0, 3)` reduces
    `(edgeW B 1 2, edgeW B 0 3)` up to `Fin 4` reindexing to just 4 canonical pairs:
    `(4444, 4444)`, `(4444, 1244)`, `(1244, 4444)`, and `(1244, 4412)`.
  - In each of the 4 canonical cases, the `S_4` 3-cycle, 4-cycle, and pure-edge constraints
    factor into a small list-filtered search (12–16 candidates for `B 1 2`, ≤ 17 candidates
    each for `(B 1 3, B 3 1)` and `(B 2 3, B 3 2)`, and ≤ 1077 combined pairs per case),
    exhaustively verified by pure kernel `decide` (zero `native_decide`).
- **TICKS:** Algebraic gauge/symmetry reductions over `ZMod 5`, small 625-case `ZMod 5`
  bridge/reindexing kernels, a 64-case Boolean `K_4` matching-bound kernel, a 1024-case
  Boolean `K_5` 5-cycle-free kernel (from `2np`), and 4 reflected `Nat`-arithmetic `List.all`
  kernels (`checkCase`), all verified by standard kernel `decide` (zero `sorry`, no
  `native_decide`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only).
- **BREAK:**
  1. `break_nonpure_K4_four_zeros`: an explicit `S_4`-normalized `4 × 4` family over `ZMod 5`
     whose 4 zero edges `(0, 1), (0, 2), (0, 3), (2, 3)` simultaneously form a star, a
     triangle, and a path of 3 zero edges (with remaining edges `(1, 2)` and `(1, 3)` in
     `IsOrbit0244`, not pure). This refutes dropping `PureRegime` from any of the `K_4`
     zero-edge exclusions (star, triangle, path, or cherry).
  2. `break_pure_cherry_S3_realized`: an explicit `S_3`-normalized `3 × 3` family over `ZMod 5`
     with two adjacent zero edges `(0, 1), (0, 2)` and pure `0023` edge `(1, 2)`, showing the
     4th vertex (`S_4` constraints) is strictly necessary to rule out a pure cherry.
- **GG (Parts & Relations):**
  - *Parts:* (P1) `IsNormalizedZMod5` symmetries (`reindex`, `permVerts`, `starGauge`);
    (P2) `2np` global `K_5` forcing (`pureRegime_exists_K4_three_zeros`);
    (P3) 4-case canonical reduction of a pure cherry (`pure_cherry_canonical`);
    (P4) reflected `S_4` certificate (`checkCase`, `checkCase_sound`, 4 `decide` theorems);
    (P5) local-to-global closure (`no_pure_adjacent_zero_edges`,
    `pureRegime_zeroEdgesAvoiding_le_two`, `pureRegime_false`);
    (P6) sharpness witnesses (`break_nonpure_K4_four_zeros`, `break_pure_cherry_S3_realized`).
  - *Relations:* `P1 + P3 + P4 ⊢ no_pure_adjacent_zero_edges`;
    `no_pure_adjacent_zero_edges ⊢ pureRegime_zeroEdgesAvoiding_le_two` (and `triangle`/`star`/`path`);
    `P2 + pureRegime_zeroEdgesAvoiding_le_two ⊢ pureRegime_false`;
    `P6` bounds sharpness of `PureRegime` and `S_4` hypotheses in `P5`.

Created with AI assistance (hunt/2026-12-27-1559).
-/

namespace KBL.PermDetZMod5ZeroK4

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

open Equiv Finset

set_option synthInstance.maxSize 1024

lemma fin4_eta (v : Fin 4 → ZMod 5) : v = ![v 0, v 1, v 2, v 3] := by
  funext k; fin_cases k <;> rfl

/-! ## Section 1: Core Definitions, Symmetries, Star Gauge, and Cycle Identities -/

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

/-- Every edge of `K_5` is zero or `0023`. -/
def PureRegime (B : Fin 4 → Fin 5 → Fin 5 → ZMod 5) : Prop :=
  ∀ i j : Fin 5, i ≠ j → edgeV B i j = 0 ∨ IsOrbit0023 (edgeV B i j)

/-- Number of zero edges among the six pairs avoiding `v`. -/
def zeroEdgesAvoiding (B : Fin 4 → Fin 5 → Fin 5 → ZMod 5) (v : Fin 5) : ℕ :=
  ((Finset.univ : Finset (Fin 5 × Fin 5)).filter
    (fun p => p.1 < p.2 ∧ p.1 ≠ v ∧ p.2 ≠ v ∧ edgeV B p.1 p.2 = 0)).card

private lemma zmod5_mul_cube : ∀ x : ZMod 5, x ≠ 0 → x * x ^ 3 = 1 := by decide

lemma edgeW_comm (B : Fin 4 → Fin 5 → Fin 5 → ZMod 5) (i j : Fin 5) :
    edgeW B i j = edgeW B j i := by
  funext k; exact mul_comm _ _

lemma edgeV_comm (B : Fin 4 → Fin 5 → Fin 5 → ZMod 5) (i j : Fin 5) :
    edgeV B i j = edgeV B j i := by
  funext k; unfold edgeV; rw [edgeW_comm]

/-! ### Index reindexing (`Fin 4`) and vertex permutation (`Fin 5`) symmetries -/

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
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk
  · intro k₁ _ k₂ _ h; exact π.injective h
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨π.symm k, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
    exact hk

lemma IsOrbit0023.reindex_iff (v : Fin 4 → ZMod 5) (π : Equiv.Perm (Fin 4)) :
    IsOrbit0023 (fun k => v (π k)) ↔ IsOrbit0023 v := by
  simp [IsOrbit0023, card_filter_comp_perm]

lemma PureRegime.reindex {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5}
    (hP : PureRegime B) (π : Equiv.Perm (Fin 4)) :
    PureRegime (reindexB B π) := by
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
    (hP : PureRegime B) (τ : Equiv.Perm (Fin 5)) :
    PureRegime (permVertsB B τ) := by
  intro i j hij
  exact hP (τ i) (τ j) (fun h => hij (τ.injective h))

/-! ### Star gauge -/

def starGauge (B : Fin 4 → Fin 5 → Fin 5 → ZMod 5) (k : Fin 4) (i j : Fin 5) : ZMod 5 :=
  B k 0 i * B k i j * B k 0 j ^ 3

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

theorem starGauge_edgeV {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    (i j : Fin 5) : edgeV (starGauge B) i j = edgeV B i j := by
  funext k; unfold edgeV; rw [starGauge_edgeW hB]

theorem starGauge_pureRegime {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    (hP : PureRegime B) : PureRegime (starGauge B) := by
  intro i j hij; rw [starGauge_edgeV hB]; exact hP i j hij

theorem starGauge_col_zero {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
    (k : Fin 4) (i : Fin 5) : starGauge B k i 0 = edgeW B 0 i k := by
  unfold starGauge edgeW
  rw [hB.diag k 0]; ring

/-! ### Cycle product & sum identities -/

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
      ∑ k : Fin 4, permProd B k (Equiv.swap i j * τ) :=
    Finset.sum_congr rfl fun k _ => (permProd_mul_disjoint_swap hB k hij τ hτi hτj).symm
  rw [h2]
  change (∑ k : Fin 4, ∏ x : Fin 5, B k x ((Equiv.swap i j * τ) x)) +
      (∑ k : Fin 4, ∏ x : Fin 5, B k x (τ x)) = 0
  rw [hB.sum_eq (Equiv.swap i j * τ), hB.sum_eq τ, map_mul, Equiv.Perm.sign_swap hij]
  push_cast; ring

/-! ## Section 2: `2np` Pure-Regime `K_5` Forcing (Self-Contained) -/

def Compl (u v : Fin 4 → ZMod 5) : Prop := ∀ k, (u k = 0) ↔ (v k ≠ 0)

instance (u v : Fin 4 → ZMod 5) : Decidable (Compl u v) := by unfold Compl; infer_instance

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
  rw [Fin.sum_univ_four]; rw [fin4_eta u] at hu; exact orbit0023_sum_kernel _ _ _ _ hu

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

theorem no_0023_five_cycle {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} (hB : IsNormalizedZMod5 B)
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
  have s1 := Compl.trans c13 c35
  have s2 := Compl.trans c52 c24
  exact Compl.not_same c41 (fun k => ((s1 k).trans (s2 k)).symm)

def zerosAvoiding (g : Fin 5 → Fin 5 → Bool) (v : Fin 5) : ℕ :=
  ((Finset.univ : Finset (Fin 5 × Fin 5)).filter
    (fun p => p.1 < p.2 ∧ p.1 ≠ v ∧ p.2 ≠ v ∧ g p.1 p.2 = false)).card

def mkG (e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool) : Fin 5 → Fin 5 → Bool :=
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

lemma zeroEdgesAvoiding_eq_zerosAvoiding {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5}
    (hP : PureRegime B) (v : Fin 5) :
    zeroEdgesAvoiding B v = zerosAvoiding (g0023 B) v := by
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

theorem pureRegime_exists_K4_three_zeros {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5}
    (hB : IsNormalizedZMod5 B) (hP : PureRegime B) :
    ∃ v : Fin 5, 3 ≤ zeroEdgesAvoiding B v := by
  obtain ⟨v, hv⟩ := exists_K4_three_non0023 hB
  exact ⟨v, (zeroEdgesAvoiding_eq_zerosAvoiding hP v).symm ▸ hv⟩

/-! ## Section 3: Reflected `S_4` Pure-Cherry Certificate -/

abbrev V4 := Nat × Nat × Nat × Nat

def toV4 (f : Fin 4 → ZMod 5) : V4 :=
  ((f 0).val, (f 1).val, (f 2).val, (f 3).val)

def sumV (v : V4) : Nat := (v.1 + v.2.1 + v.2.2.1 + v.2.2.2) % 5

def mulV (a b : V4) : V4 :=
  ((a.1 * b.1) % 5, (a.2.1 * b.2.1) % 5, (a.2.2.1 * b.2.2.1) % 5, (a.2.2.2 * b.2.2.2) % 5)

def invN (x : Nat) : Nat := (x * x * x) % 5

def invV (a : V4) : V4 := (invN a.1, invN a.2.1, invN a.2.2.1, invN a.2.2.2)

def nz1 : List Nat := [1, 2, 3, 4]

def allNZ4 : List V4 :=
  nz1.flatMap fun a => nz1.flatMap fun b => nz1.flatMap fun c => nz1.map fun d => (a, b, c, d)

def allSum1 : List V4 := allNZ4.filter fun v => sumV v == 1
def allSum4 : List V4 := allNZ4.filter fun v => sumV v == 4

def isPureW (w : V4) : Bool :=
  (w.1 == 4 && w.2.1 == 4 && w.2.2.1 == 4 && w.2.2.2 == 4) ||
  (let c4 := (if w.1 == 4 then 1 else 0) + (if w.2.1 == 4 then 1 else 0) +
             (if w.2.2.1 == 4 then 1 else 0) + (if w.2.2.2 == 4 then 1 else 0)
   let c1 := (if w.1 == 1 then 1 else 0) + (if w.2.1 == 1 then 1 else 0) +
             (if w.2.2.1 == 1 then 1 else 0) + (if w.2.2.2 == 1 then 1 else 0)
   let c2 := (if w.1 == 2 then 1 else 0) + (if w.2.1 == 2 then 1 else 0) +
             (if w.2.2.1 == 2 then 1 else 0) + (if w.2.2.2 == 2 then 1 else 0)
   c4 == 2 && c1 == 1 && c2 == 1)

/-- Exhaustive pure-kernel check that no star-gauge `K_4` with zero cherry `(0,1),(0,2)`
    and fixed `(w12, w03)` satisfies all `S_4` 3-cycle, 4-cycle, and pure-edge equations. -/
def checkCase (w12 w03 : V4) : Bool :=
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

theorem checkCase_4444_4444 : checkCase (4, 4, 4, 4) (4, 4, 4, 4) = true := by decide
theorem checkCase_4444_1244 : checkCase (4, 4, 4, 4) (1, 2, 4, 4) = true := by decide
theorem checkCase_1244_4444 : checkCase (1, 2, 4, 4) (4, 4, 4, 4) = true := by decide
theorem checkCase_1244_4412 : checkCase (1, 2, 4, 4) (4, 4, 1, 2) = true := by decide

lemma checkCase_sound {w12 w03 b12 b31 c13 b32 c23 : V4}
    (hcheck : checkCase w12 w03 = true)
    (hb12 : b12 ∈ allSum1)
    (hb21_sum : sumV (mulV w12 (invV b12)) = 1)
    (hb31 : b31 ∈ allSum1)
    (hb31_dot : sumV (mulV b12 b31) = 4)
    (hc13 : c13 ∈ allSum4)
    (hc13_dot : sumV (mulV (mulV w12 (invV b12)) c13) = 1)
    (hw13 : isPureW (mulV (mulV c13 (invV w03)) b31) = true)
    (hb32 : b32 ∈ allSum1)
    (hb32_dot : sumV (mulV (mulV w12 (invV b12)) b32) = 4)
    (hc23 : c23 ∈ allSum4)
    (hc23_dot : sumV (mulV b12 c23) = 1)
    (hw23 : isPureW (mulV (mulV c23 (invV w03)) b32) = true)
    (hc_123 : sumV (mulV (mulV b12 (mulV c23 (invV w03))) b31) = 4)
    (hc_132 : sumV (mulV (mulV (mulV c13 (invV w03)) b32) (mulV w12 (invV b12))) = 4)
    (hq_132 : sumV (mulV (mulV c13 (invV w03)) b32) = 4)
    (hq_231 : sumV (mulV (mulV c23 (invV w03)) b31) = 4) : False := by
  unfold checkCase at hcheck
  dsimp only at hcheck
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
  have h2 := h1 p1 hp1
  rw [List.all_eq_true] at h2
  have h3 := h2 p2 hp2
  simp [p1, p2, hc_123, hc_132, hq_132, hq_231] at h3

/-! ### `ZMod 5` to `V4` reflection bridge -/

private lemma mem_allSum1_kernel : ∀ a b c d : ZMod 5,
    a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → a + b + c + d = 1 →
    (a.val, b.val, c.val, d.val) ∈ allSum1 := by decide

private lemma mem_allSum4_kernel : ∀ a b c d : ZMod 5,
    a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → a + b + c + d = 4 →
    (a.val, b.val, c.val, d.val) ∈ allSum4 := by decide

private lemma sumV_toV4_kernel : ∀ a b c d : ZMod 5,
    sumV (a.val, b.val, c.val, d.val) = (a + b + c + d).val := by decide

private lemma mul_val_mod5 : ∀ a b : ZMod 5, (a.val * b.val) % 5 = (a * b).val := by decide

private lemma invN_val : ∀ a : ZMod 5, invN a.val = (a ^ 3).val := by decide

private lemma isPureW_of_pure_kernel : ∀ a b c d : ZMod 5,
    (![a + 1, b + 1, c + 1, d + 1] = (0 : Fin 4 → ZMod 5) ∨
      IsOrbit0023 ![a + 1, b + 1, c + 1, d + 1]) →
    isPureW (a.val, b.val, c.val, d.val) = true := by decide

lemma toV4_mem_allSum1 {f : Fin 4 → ZMod 5} (hnz : ∀ k, f k ≠ 0) (hs : ∑ k, f k = 1) :
    toV4 f ∈ allSum1 := by
  rw [Fin.sum_univ_four] at hs
  exact mem_allSum1_kernel (f 0) (f 1) (f 2) (f 3) (hnz 0) (hnz 1) (hnz 2) (hnz 3) hs

lemma toV4_mem_allSum4 {f : Fin 4 → ZMod 5} (hnz : ∀ k, f k ≠ 0) (hs : ∑ k, f k = 4) :
    toV4 f ∈ allSum4 := by
  rw [Fin.sum_univ_four] at hs
  exact mem_allSum4_kernel (f 0) (f 1) (f 2) (f 3) (hnz 0) (hnz 1) (hnz 2) (hnz 3) hs

lemma sumV_toV4 (f : Fin 4 → ZMod 5) : sumV (toV4 f) = (∑ k : Fin 4, f k).val := by
  rw [Fin.sum_univ_four]; exact sumV_toV4_kernel (f 0) (f 1) (f 2) (f 3)

lemma mulV_toV4 (f g : Fin 4 → ZMod 5) :
    mulV (toV4 f) (toV4 g) = toV4 (fun k => f k * g k) := by
  simp [mulV, toV4, mul_val_mod5]

lemma invV_toV4 (f : Fin 4 → ZMod 5) :
    invV (toV4 f) = toV4 (fun k => f k ^ 3) := by
  simp [invV, toV4, invN_val]

lemma isPureW_toV4_edgeW {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5}
    (hP : PureRegime B) {i j : Fin 5} (hij : i ≠ j) :
    isPureW (toV4 (edgeW B i j)) = true := by
  have hp := hP i j hij
  have heq : edgeV B i j = ![edgeW B i j 0 + 1, edgeW B i j 1 + 1,
      edgeW B i j 2 + 1, edgeW B i j 3 + 1] := by
    funext k; fin_cases k <;> rfl
  rw [heq] at hp
  exact isPureW_of_pure_kernel _ _ _ _ hp

/-! ## Section 4: Pure-Regime Cherry Refutation and `pureRegime_false` -/

private lemma mul4_eq4_imp_eq1 : ∀ x : ZMod 5, 4 * x = 4 → x = 1 := by decide
private lemma mul4_eq1_imp_eq4 : ∀ x : ZMod 5, 4 * x = 1 → x = 4 := by decide

/-- Core star-gauge refutation: if `B` is normalized, pure, in star gauge at `0`, with
    `edgeW B 0 1 = 4444`, `edgeW B 0 2 = 4444`, and `checkCase (toV4 (edgeW B 1 2)) (toV4 (edgeW B 0 3)) = true`,
    then `False`. -/
lemma starGauge_pure_cherry_contradiction {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5}
    (hB : IsNormalizedZMod5 B) (hP : PureRegime B)
    (hrow0 : ∀ k j, B k 0 j = 1)
    (hcol0 : ∀ k i, B k i 0 = edgeW B 0 i k)
    (hw01 : ∀ k, edgeW B 0 1 k = 4)
    (hw02 : ∀ k, edgeW B 0 2 k = 4)
    (hcheck : checkCase (toV4 (edgeW B 1 2)) (toV4 (edgeW B 0 3)) = true) : False := by
  have hb10 : ∀ k, B k 1 0 = 4 := fun k => (hcol0 k 1).trans (hw01 k)
  have hb20 : ∀ k, B k 2 0 = 4 := fun k => (hcol0 k 2).trans (hw02 k)
  have hb30 : ∀ k, B k 3 0 = edgeW B 0 3 k := fun k => hcol0 k 3
  -- Algebraic factorizations via Fermat inverse
  have h21_eq : (fun k => edgeW B 1 2 k * B k 1 2 ^ 3) = (fun k => B k 2 1) := by
    funext k; unfold edgeW
    calc B k 1 2 * B k 2 1 * B k 1 2 ^ 3
        = (B k 1 2 * B k 1 2 ^ 3) * B k 2 1 := by ring
      _ = B k 2 1 := by rw [zmod5_mul_cube _ (hB.nonzero k 1 2), one_mul]
  have h13_eq : (fun k => (B k 1 3 * edgeW B 0 3 k) * edgeW B 0 3 k ^ 3) = (fun k => B k 1 3) := by
    funext k
    have hnz : edgeW B 0 3 k ≠ 0 := mul_ne_zero (hB.nonzero k 0 3) (hB.nonzero k 3 0)
    calc B k 1 3 * edgeW B 0 3 k * edgeW B 0 3 k ^ 3
        = B k 1 3 * (edgeW B 0 3 k * edgeW B 0 3 k ^ 3) := by ring
      _ = B k 1 3 := by rw [zmod5_mul_cube _ hnz, mul_one]
  have h23_eq : (fun k => (B k 2 3 * edgeW B 0 3 k) * edgeW B 0 3 k ^ 3) = (fun k => B k 2 3) := by
    funext k
    have hnz : edgeW B 0 3 k ≠ 0 := mul_ne_zero (hB.nonzero k 0 3) (hB.nonzero k 3 0)
    calc B k 2 3 * edgeW B 0 3 k * edgeW B 0 3 k ^ 3
        = B k 2 3 * (edgeW B 0 3 k * edgeW B 0 3 k ^ 3) := by ring
      _ = B k 2 3 := by rw [zmod5_mul_cube _ hnz, mul_one]
  -- 3-cycle sums through vertex 0
  have hs_b12 : ∑ k : Fin 4, B k 1 2 = 1 := by
    have h := sum_permProd_cycle3 hB (r := 0) (s := 1) (t := 2) (by decide) (by decide) (by decide)
    simp_rw [hrow0 _ 1, hb20, one_mul, mul_comm _ (4 : ZMod 5), ← Finset.mul_sum] at h
    exact mul4_eq4_imp_eq1 _ h
  have hs_b21 : ∑ k : Fin 4, B k 2 1 = 1 := by
    have h := sum_permProd_cycle3 hB (r := 0) (s := 2) (t := 1) (by decide) (by decide) (by decide)
    simp_rw [hrow0 _ 2, hb10, one_mul, mul_comm _ (4 : ZMod 5), ← Finset.mul_sum] at h
    exact mul4_eq4_imp_eq1 _ h
  have hs_b31 : ∑ k : Fin 4, B k 3 1 = 1 := by
    have h := sum_permProd_cycle3 hB (r := 0) (s := 3) (t := 1) (by decide) (by decide) (by decide)
    simp_rw [hrow0 _ 3, hb10, one_mul, mul_comm _ (4 : ZMod 5), ← Finset.mul_sum] at h
    exact mul4_eq4_imp_eq1 _ h
  have hs_b32 : ∑ k : Fin 4, B k 3 2 = 1 := by
    have h := sum_permProd_cycle3 hB (r := 0) (s := 3) (t := 2) (by decide) (by decide) (by decide)
    simp_rw [hrow0 _ 3, hb20, one_mul, mul_comm _ (4 : ZMod 5), ← Finset.mul_sum] at h
    exact mul4_eq4_imp_eq1 _ h
  have hs_c13 : ∑ k : Fin 4, B k 1 3 * edgeW B 0 3 k = 4 := by
    have h := sum_permProd_cycle3 hB (r := 0) (s := 1) (t := 3) (by decide) (by decide) (by decide)
    simp_rw [hrow0 _ 1, hb30, one_mul] at h; exact h
  have hs_c23 : ∑ k : Fin 4, B k 2 3 * edgeW B 0 3 k = 4 := by
    have h := sum_permProd_cycle3 hB (r := 0) (s := 2) (t := 3) (by decide) (by decide) (by decide)
    simp_rw [hrow0 _ 2, hb30, one_mul] at h; exact h
  -- Six 4-cycles on {0, 1, 2, 3}
  have h4_312 : ∑ k : Fin 4, B k 1 2 * B k 3 1 = 4 := by
    have h := sum_permProd_cycle4 hB (a := 0) (b := 3) (c := 1) (d := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h' : 4 * ∑ k : Fin 4, B k 1 2 * B k 3 1 = 1 := by
      rw [Finset.mul_sum, ← h]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hrow0 k 3, hb20 k]; ring
    exact mul4_eq1_imp_eq4 _ h'
  have h4_213 : ∑ k : Fin 4, B k 2 1 * (B k 1 3 * edgeW B 0 3 k) = 1 := by
    have h := sum_permProd_cycle4 hB (a := 0) (b := 2) (c := 1) (d := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [← h]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [hrow0 k 2, hb30 k]; ring
  have h4_321 : ∑ k : Fin 4, B k 2 1 * B k 3 2 = 4 := by
    have h := sum_permProd_cycle4 hB (a := 0) (b := 3) (c := 2) (d := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h' : 4 * ∑ k : Fin 4, B k 2 1 * B k 3 2 = 1 := by
      rw [Finset.mul_sum, ← h]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hrow0 k 3, hb10 k]; ring
    exact mul4_eq1_imp_eq4 _ h'
  have h4_123 : ∑ k : Fin 4, B k 1 2 * (B k 2 3 * edgeW B 0 3 k) = 1 := by
    have h := sum_permProd_cycle4 hB (a := 0) (b := 1) (c := 2) (d := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [← h]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [hrow0 k 1, hb30 k]; ring
  have h4_132 : ∑ k : Fin 4, B k 1 3 * B k 3 2 = 4 := by
    have h := sum_permProd_cycle4 hB (a := 0) (b := 1) (c := 3) (d := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h' : 4 * ∑ k : Fin 4, B k 1 3 * B k 3 2 = 1 := by
      rw [Finset.mul_sum, ← h]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hrow0 k 1, hb20 k]; ring
    exact mul4_eq1_imp_eq4 _ h'
  have h4_231 : ∑ k : Fin 4, B k 2 3 * B k 3 1 = 4 := by
    have h := sum_permProd_cycle4 hB (a := 0) (b := 2) (c := 3) (d := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h' : 4 * ∑ k : Fin 4, B k 2 3 * B k 3 1 = 1 := by
      rw [Finset.mul_sum, ← h]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hrow0 k 2, hb10 k]; ring
    exact mul4_eq1_imp_eq4 _ h'
  -- Two 3-cycles on {1, 2, 3}
  have h3_123 : ∑ k : Fin 4, B k 1 2 * B k 2 3 * B k 3 1 = 4 :=
    sum_permProd_cycle3 hB (r := 1) (s := 2) (t := 3) (by decide) (by decide) (by decide)
  have h3_132 : ∑ k : Fin 4, B k 1 3 * B k 3 2 * B k 2 1 = 4 :=
    sum_permProd_cycle3 hB (r := 1) (s := 3) (t := 2) (by decide) (by decide) (by decide)
  -- Apply reflected certificate
  have hnz_c13 : ∀ k, B k 1 3 * edgeW B 0 3 k ≠ 0 := fun k =>
    mul_ne_zero (hB.nonzero k 1 3) (mul_ne_zero (hB.nonzero k 0 3) (hB.nonzero k 3 0))
  have hnz_c23 : ∀ k, B k 2 3 * edgeW B 0 3 k ≠ 0 := fun k =>
    mul_ne_zero (hB.nonzero k 2 3) (mul_ne_zero (hB.nonzero k 0 3) (hB.nonzero k 3 0))
  have hm21 : mulV (toV4 (edgeW B 1 2)) (invV (toV4 (fun k => B k 1 2))) =
      toV4 (fun k => B k 2 1) := by
    rw [invV_toV4, mulV_toV4, h21_eq]
  have hm13 : mulV (toV4 (fun k => B k 1 3 * edgeW B 0 3 k)) (invV (toV4 (edgeW B 0 3))) =
      toV4 (fun k => B k 1 3) := by
    rw [invV_toV4, mulV_toV4, h13_eq]
  have hm23 : mulV (toV4 (fun k => B k 2 3 * edgeW B 0 3 k)) (invV (toV4 (edgeW B 0 3))) =
      toV4 (fun k => B k 2 3) := by
    rw [invV_toV4, mulV_toV4, h23_eq]
  exact checkCase_sound hcheck
    (toV4_mem_allSum1 (fun k => hB.nonzero k 1 2) hs_b12)
    (by rw [hm21, sumV_toV4, hs_b21]; rfl)
    (toV4_mem_allSum1 (fun k => hB.nonzero k 3 1) hs_b31)
    (by rw [mulV_toV4, sumV_toV4, h4_312]; rfl)
    (toV4_mem_allSum4 hnz_c13 hs_c13)
    (by rw [hm21, mulV_toV4, sumV_toV4, h4_213]; rfl)
    (by rw [hm13, mulV_toV4]; exact isPureW_toV4_edgeW hP (by decide))
    (toV4_mem_allSum1 (fun k => hB.nonzero k 3 2) hs_b32)
    (by rw [hm21, mulV_toV4, sumV_toV4, h4_321]; rfl)
    (toV4_mem_allSum4 hnz_c23 hs_c23)
    (by rw [mulV_toV4, sumV_toV4, h4_123]; rfl)
    (by rw [hm23, mulV_toV4]; exact isPureW_toV4_edgeW hP (by decide))
    (by rw [hm23, mulV_toV4, mulV_toV4, sumV_toV4, h3_123]; rfl)
    (by rw [hm13, hm21, mulV_toV4, mulV_toV4, sumV_toV4, h3_132]; rfl)
    (by rw [hm13, mulV_toV4, sumV_toV4, h4_132]; rfl)
    (by rw [hm23, mulV_toV4, sumV_toV4, h4_231]; rfl)

private lemma exists_perm_0023_kernel : ∀ a b c d : ZMod 5,
    IsOrbit0023 ![a, b, c, d] →
    ∃ π : Equiv.Perm (Fin 4),
      (fun k => (![a, b, c, d] : Fin 4 → ZMod 5) (π k)) = ![2, 3, 0, 0] := by
  decide

private lemma compl_2300_0023_kernel : ∀ a b c d : ZMod 5,
    IsOrbit0023 ![a, b, c, d] → Compl ![2, 3, 0, 0] ![a, b, c, d] →
    ![a, b, c, d] = (![0, 0, 2, 3] : Fin 4 → ZMod 5) ∨
    ![a, b, c, d] = (![0, 0, 3, 2] : Fin 4 → ZMod 5) := by
  decide

lemma exists_perm_of_isOrbit0023 {v : Fin 4 → ZMod 5} (hv : IsOrbit0023 v) :
    ∃ π : Equiv.Perm (Fin 4), (fun k => v (π k)) = ![2, 3, 0, 0] := by
  rw [fin4_eta v] at hv ⊢
  exact exists_perm_0023_kernel (v 0) (v 1) (v 2) (v 3) hv

private lemma edgeW_of_edgeV_zero {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} {i j : Fin 5}
    (h : edgeV B i j = 0) : ∀ k, edgeW B i j k = 4 := by
  intro k
  have hk : edgeW B i j k + 1 = 0 := congrFun h k
  have key : ∀ x : ZMod 5, x + 1 = 0 → x = 4 := by decide
  exact key _ hk

private lemma toV4_of_edgeV_zero {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} {i j : Fin 5}
    (h : edgeV B i j = 0) : toV4 (edgeW B i j) = (4, 4, 4, 4) := by
  have hw := edgeW_of_edgeV_zero h
  simp [toV4, hw]; rfl

private lemma toV4_of_edgeV_2300_kernel : ∀ w0 w1 w2 w3 : ZMod 5,
    (![w0 + 1, w1 + 1, w2 + 1, w3 + 1] : Fin 4 → ZMod 5) = ![2, 3, 0, 0] →
    (w0.val, w1.val, w2.val, w3.val) = (1, 2, 4, 4) := by decide

private lemma toV4_of_edgeV_0023_kernel : ∀ w0 w1 w2 w3 : ZMod 5,
    (![w0 + 1, w1 + 1, w2 + 1, w3 + 1] : Fin 4 → ZMod 5) = ![0, 0, 2, 3] →
    (w0.val, w1.val, w2.val, w3.val) = (4, 4, 1, 2) := by decide

private lemma toV4_of_edgeV_2300 {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} {i j : Fin 5}
    (h : edgeV B i j = ![2, 3, 0, 0]) : toV4 (edgeW B i j) = (1, 2, 4, 4) := by
  have heq : edgeV B i j = ![edgeW B i j 0 + 1, edgeW B i j 1 + 1,
      edgeW B i j 2 + 1, edgeW B i j 3 + 1] := by
    funext k; fin_cases k <;> rfl
  rw [heq] at h
  exact toV4_of_edgeV_2300_kernel _ _ _ _ h

private lemma toV4_of_edgeV_0023 {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5} {i j : Fin 5}
    (h : edgeV B i j = ![0, 0, 2, 3]) : toV4 (edgeW B i j) = (4, 4, 1, 2) := by
  have heq : edgeV B i j = ![edgeW B i j 0 + 1, edgeW B i j 1 + 1,
      edgeW B i j 2 + 1, edgeW B i j 3 + 1] := by
    funext k; fin_cases k <;> rfl
  rw [heq] at h
  exact toV4_of_edgeV_0023_kernel _ _ _ _ h

/-- No normalized pure-regime family has zero edges `(0, 1)` and `(0, 2)`. -/
lemma no_pure_cherry_012 {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5}
    (hB : IsNormalizedZMod5 B) (hP : PureRegime B)
    (h01 : edgeV B 0 1 = 0) (h02 : edgeV B 0 2 = 0) : False := by
  -- Pass to star gauge at 0
  let S := starGauge B
  have hS : IsNormalizedZMod5 S := starGauge_isNormalized hB
  have hPS : PureRegime S := starGauge_pureRegime hB hP
  have hrow : ∀ k j, S k 0 j = 1 := starGauge_row_zero hB
  have hcol : ∀ k i, S k i 0 = edgeW S 0 i k := fun k i => by
    dsimp only [S]
    rw [starGauge_col_zero hB, starGauge_edgeW hB]
  have hS01 : edgeV S 0 1 = 0 := by dsimp only [S]; rw [starGauge_edgeV hB]; exact h01
  have hS02 : edgeV S 0 2 = 0 := by dsimp only [S]; rw [starGauge_edgeV hB]; exact h02
  -- Helper to run starGauge_pure_cherry_contradiction after a Fin 4 reindex π
  have run : ∀ (π : Equiv.Perm (Fin 4)),
      checkCase (toV4 (edgeW (reindexB S π) 1 2)) (toV4 (edgeW (reindexB S π) 0 3)) = true →
      False := fun π hc =>
    starGauge_pure_cherry_contradiction (hS.reindex π) (hPS.reindex π)
      (fun k j => hrow (π k) j) (fun k i => hcol (π k) i)
      (fun k => edgeW_of_edgeV_zero hS01 (π k))
      (fun k => edgeW_of_edgeV_zero hS02 (π k)) hc
  -- Split into the 4 canonical (edgeV 1 2, edgeV 0 3) cases
  rcases hPS 1 2 (by decide) with h12 | h12 <;> rcases hPS 0 3 (by decide) with h03 | h03
  · -- Case 1: w12 = 4444, w03 = 4444
    exact run (Equiv.refl _) (by
      change checkCase (toV4 (edgeW S 1 2)) (toV4 (edgeW S 0 3)) = true
      rw [toV4_of_edgeV_zero h12, toV4_of_edgeV_zero h03]
      exact checkCase_4444_4444)
  · -- Case 2: w12 = 4444, w03 = 1244
    obtain ⟨π, hπ⟩ := exists_perm_of_isOrbit0023 h03
    have h12' : edgeV (reindexB S π) 1 2 = 0 := by funext k; exact congrFun h12 (π k)
    have h03' : edgeV (reindexB S π) 0 3 = ![2, 3, 0, 0] := hπ
    exact run π (by
      rw [toV4_of_edgeV_zero h12', toV4_of_edgeV_2300 h03']
      exact checkCase_4444_1244)
  · -- Case 3: w12 = 1244, w03 = 4444
    obtain ⟨π, hπ⟩ := exists_perm_of_isOrbit0023 h12
    have h12' : edgeV (reindexB S π) 1 2 = ![2, 3, 0, 0] := hπ
    have h03' : edgeV (reindexB S π) 0 3 = 0 := by funext k; exact congrFun h03 (π k)
    exact run π (by
      rw [toV4_of_edgeV_2300 h12', toV4_of_edgeV_zero h03']
      exact checkCase_1244_4444)
  · -- Case 4: w12 = 1244, w03 = 4412 (using disjoint_0023_complement!)
    obtain ⟨π, hπ⟩ := exists_perm_of_isOrbit0023 h12
    let T := reindexB S π
    have hT : IsNormalizedZMod5 T := hS.reindex π
    have hT12 : edgeV T 1 2 = ![2, 3, 0, 0] := hπ
    have hT12_orb : IsOrbit0023 (edgeV T 1 2) := (IsOrbit0023.reindex_iff _ π).mpr h12
    have hT03_orb : IsOrbit0023 (edgeV T 0 3) := (IsOrbit0023.reindex_iff _ π).mpr h03
    have hcompl : Compl (edgeV T 1 2) (edgeV T 0 3) :=
      disjoint_0023_complement hT (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) hT12_orb hT03_orb
    rw [hT12] at hcompl
    have hT03_eta := hT03_orb
    rw [fin4_eta (edgeV T 0 3)] at hT03_eta hcompl
    have hor := compl_2300_0023_kernel _ _ _ _ hT03_eta hcompl
    rw [← fin4_eta (edgeV T 0 3)] at hor
    rcases hor with h0023 | h0032
    · exact run π (by
        rw [toV4_of_edgeV_2300 hT12, toV4_of_edgeV_0023 h0023]
        exact checkCase_1244_4412)
    · let π' : Equiv.Perm (Fin 4) := Equiv.swap 2 3
      have h12'' : edgeV (reindexB S (π'.trans π)) 1 2 = ![2, 3, 0, 0] := by
        funext k
        change edgeV T 1 2 (π' k) = _
        rw [hT12]; fin_cases k <;> decide
      have h03'' : edgeV (reindexB S (π'.trans π)) 0 3 = ![0, 0, 2, 3] := by
        funext k
        change edgeV T 0 3 (π' k) = _
        rw [h0032]; fin_cases k <;> decide
      exact run (π'.trans π) (by
        rw [toV4_of_edgeV_2300 h12'', toV4_of_edgeV_0023 h03'']
        exact checkCase_1244_4412)

/-- Construct a permutation of `Fin 5` mapping `0 ↦ a`, `1 ↦ b`, `2 ↦ c` for distinct `a, b, c`. -/
lemma exists_perm_fin5_triple {a b c : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ τ : Equiv.Perm (Fin 5), τ 0 = a ∧ τ 1 = b ∧ τ 2 = c := by
  let τ1 : Equiv.Perm (Fin 5) := Equiv.swap 0 a
  let b' : Fin 5 := τ1.symm b
  have hb'0 : b' ≠ 0 := by
    intro h; apply hab
    have := congrArg τ1 h
    simp [b', τ1] at this
    exact this.symm
  let τ2 : Equiv.Perm (Fin 5) := τ1 * Equiv.swap 1 b'
  have hτ2_0 : τ2 0 = a := by
    simp [τ2, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 5) ≠ 1) hb'0.symm, τ1]
  have hτ2_1 : τ2 1 = b := by
    simp [τ2, Equiv.Perm.mul_apply, b']
  let c' : Fin 5 := τ2.symm c
  have hc'0 : c' ≠ 0 := by
    intro h; apply hac
    have := congrArg τ2 h
    simp [c', hτ2_0] at this
    exact this.symm
  have hc'1 : c' ≠ 1 := by
    intro h; apply hbc
    have := congrArg τ2 h
    simp [c', hτ2_1] at this
    exact this.symm
  let τ3 : Equiv.Perm (Fin 5) := τ2 * Equiv.swap 2 c'
  refine ⟨τ3, ?_, ?_, ?_⟩
  · simp [τ3, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 5) ≠ 2) hc'0.symm, hτ2_0]
  · simp [τ3, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 5) ≠ 2) hc'1.symm, hτ2_1]
  · simp [τ3, Equiv.Perm.mul_apply, c']

/-- **Local Pure-Cherry Exclusion:** In any normalized pure-regime family `B`, no two
    adjacent edges of `K_5` can both be zero edges. -/
theorem no_pure_adjacent_zero_edges {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5}
    (hB : IsNormalizedZMod5 B) (hP : PureRegime B)
    {a b c : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : edgeV B a b = 0) (h2 : edgeV B a c = 0) : False := by
  obtain ⟨τ, hτ0, hτ1, hτ2⟩ := exists_perm_fin5_triple hab hac hbc
  apply no_pure_cherry_012 (hB.permVerts τ) (hP.permVerts τ)
  · change edgeV B (τ 0) (τ 1) = 0; rw [hτ0, hτ1]; exact h1
  · change edgeV B (τ 0) (τ 2) = 0; rw [hτ0, hτ2]; exact h2

/-- Corollary (Triangle): No normalized pure-regime `B` has a triangle of three zero edges. -/
theorem no_pure_zero_triangle {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5}
    (hB : IsNormalizedZMod5 B) (hP : PureRegime B)
    {a b c : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : edgeV B a b = 0) (h2 : edgeV B a c = 0) (_h3 : edgeV B b c = 0) : False :=
  no_pure_adjacent_zero_edges hB hP hab hac hbc h1 h2

/-- Corollary (Star): No normalized pure-regime `B` has a star of three zero edges. -/
theorem no_pure_zero_star {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5}
    (hB : IsNormalizedZMod5 B) (hP : PureRegime B)
    {a b c d : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (_had : a ≠ d) (hbc : b ≠ c)
    (h1 : edgeV B a b = 0) (h2 : edgeV B a c = 0) (_h3 : edgeV B a d = 0) : False :=
  no_pure_adjacent_zero_edges hB hP hab hac hbc h1 h2

/-- Corollary (Path): No normalized pure-regime `B` has a path of three zero edges. -/
theorem no_pure_zero_path {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5}
    (hB : IsNormalizedZMod5 B) (hP : PureRegime B)
    {a b c d : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (_hcd : c ≠ d)
    (h1 : edgeV B a b = 0) (h2 : edgeV B b c = 0) (_h3 : edgeV B c d = 0) : False :=
  no_pure_adjacent_zero_edges hB hP hab.symm hbc hac (by rw [edgeV_comm]; exact h1) h2

private lemma k4_no_cherry_le_two :
    ∀ e01 e02 e03 e12 e13 e23 : Bool,
      (!e01 && !e02) = false → (!e01 && !e03) = false → (!e02 && !e03) = false →
      (!e01 && !e12) = false → (!e01 && !e13) = false → (!e12 && !e13) = false →
      (!e02 && !e12) = false → (!e02 && !e23) = false → (!e12 && !e23) = false →
      (!e03 && !e13) = false → (!e03 && !e23) = false → (!e13 && !e23) = false →
      z e01 + z e02 + z e03 + z e12 + z e13 + z e23 ≤ 2 := by
  decide

private lemma no_g0023_false_cherry {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5}
    (hB : IsNormalizedZMod5 B) (hP : PureRegime B)
    {a b c : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (!g0023 B a b && !g0023 B a c) = false := by
  by_contra h
  simp only [Bool.not_eq_false, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2⟩ := h
  have hz1 : edgeV B a b = 0 := by
    rcases hP a b hab with hz | ho
    · exact hz
    · simp [g0023, hab, ho] at h1
  have hz2 : edgeV B a c = 0 := by
    rcases hP a c hac with hz | ho
    · exact hz
    · simp [g0023, hac, ho] at h2
  exact no_pure_adjacent_zero_edges hB hP hab hac hbc hz1 hz2

/-- In the pure `{0000, 0023}` regime, every `K_4` carries at most 2 zero edges. -/
theorem pureRegime_zeroEdgesAvoiding_le_two {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5}
    (hB : IsNormalizedZMod5 B) (hP : PureRegime B) (v : Fin 5) :
    zeroEdgesAvoiding B v ≤ 2 := by
  rw [zeroEdgesAvoiding_eq_zerosAvoiding hP v, g0023_eq_mkG B]
  obtain ⟨h0, h1, h2, h3, h4⟩ := zerosAvoiding_mkG (g0023 B 0 1) (g0023 B 0 2) (g0023 B 0 3)
      (g0023 B 0 4) (g0023 B 1 2) (g0023 B 1 3) (g0023 B 1 4) (g0023 B 2 3) (g0023 B 2 4)
      (g0023 B 3 4)
  have nc : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
      (!g0023 B a b && !g0023 B a c) = false := fun a b c hab hac hbc =>
    no_g0023_false_cherry hB hP hab hac hbc
  have nc_l : ∀ a b c : Fin 5, a ≠ b → b ≠ c → a ≠ c →
      (!g0023 B a b && !g0023 B b c) = false := fun a b c hab hbc hac => by
    rw [g0023_comm B a b]; exact nc b a c hab.symm hbc hac
  have nc_r : ∀ a b c : Fin 5, a ≠ c → b ≠ c → a ≠ b →
      (!g0023 B a c && !g0023 B b c) = false := fun a b c hac hbc hab => by
    rw [g0023_comm B a c, g0023_comm B b c]; exact nc c a b hac.symm hbc.symm hab
  fin_cases v
  · change zerosAvoiding _ 0 ≤ 2; rw [h0]
    exact k4_no_cherry_le_two _ _ _ _ _ _
      (nc 1 2 3 (by decide) (by decide) (by decide))
      (nc 1 2 4 (by decide) (by decide) (by decide))
      (nc 1 3 4 (by decide) (by decide) (by decide))
      (nc_l 1 2 3 (by decide) (by decide) (by decide))
      (nc_l 1 2 4 (by decide) (by decide) (by decide))
      (nc 2 3 4 (by decide) (by decide) (by decide))
      (nc_r 1 2 3 (by decide) (by decide) (by decide))
      (nc_l 1 3 4 (by decide) (by decide) (by decide))
      (nc_l 2 3 4 (by decide) (by decide) (by decide))
      (nc_r 1 2 4 (by decide) (by decide) (by decide))
      (nc_r 1 3 4 (by decide) (by decide) (by decide))
      (nc_r 2 3 4 (by decide) (by decide) (by decide))
  · change zerosAvoiding _ 1 ≤ 2; rw [h1]
    exact k4_no_cherry_le_two _ _ _ _ _ _
      (nc 0 2 3 (by decide) (by decide) (by decide))
      (nc 0 2 4 (by decide) (by decide) (by decide))
      (nc 0 3 4 (by decide) (by decide) (by decide))
      (nc_l 0 2 3 (by decide) (by decide) (by decide))
      (nc_l 0 2 4 (by decide) (by decide) (by decide))
      (nc 2 3 4 (by decide) (by decide) (by decide))
      (nc_r 0 2 3 (by decide) (by decide) (by decide))
      (nc_l 0 3 4 (by decide) (by decide) (by decide))
      (nc_l 2 3 4 (by decide) (by decide) (by decide))
      (nc_r 0 2 4 (by decide) (by decide) (by decide))
      (nc_r 0 3 4 (by decide) (by decide) (by decide))
      (nc_r 2 3 4 (by decide) (by decide) (by decide))
  · change zerosAvoiding _ 2 ≤ 2; rw [h2]
    exact k4_no_cherry_le_two _ _ _ _ _ _
      (nc 0 1 3 (by decide) (by decide) (by decide))
      (nc 0 1 4 (by decide) (by decide) (by decide))
      (nc 0 3 4 (by decide) (by decide) (by decide))
      (nc_l 0 1 3 (by decide) (by decide) (by decide))
      (nc_l 0 1 4 (by decide) (by decide) (by decide))
      (nc 1 3 4 (by decide) (by decide) (by decide))
      (nc_r 0 1 3 (by decide) (by decide) (by decide))
      (nc_l 0 3 4 (by decide) (by decide) (by decide))
      (nc_l 1 3 4 (by decide) (by decide) (by decide))
      (nc_r 0 1 4 (by decide) (by decide) (by decide))
      (nc_r 0 3 4 (by decide) (by decide) (by decide))
      (nc_r 1 3 4 (by decide) (by decide) (by decide))
  · change zerosAvoiding _ 3 ≤ 2; rw [h3]
    exact k4_no_cherry_le_two _ _ _ _ _ _
      (nc 0 1 2 (by decide) (by decide) (by decide))
      (nc 0 1 4 (by decide) (by decide) (by decide))
      (nc 0 2 4 (by decide) (by decide) (by decide))
      (nc_l 0 1 2 (by decide) (by decide) (by decide))
      (nc_l 0 1 4 (by decide) (by decide) (by decide))
      (nc 1 2 4 (by decide) (by decide) (by decide))
      (nc_r 0 1 2 (by decide) (by decide) (by decide))
      (nc_l 0 2 4 (by decide) (by decide) (by decide))
      (nc_l 1 2 4 (by decide) (by decide) (by decide))
      (nc_r 0 1 4 (by decide) (by decide) (by decide))
      (nc_r 0 2 4 (by decide) (by decide) (by decide))
      (nc_r 1 2 4 (by decide) (by decide) (by decide))
  · change zerosAvoiding _ 4 ≤ 2; rw [h4]
    exact k4_no_cherry_le_two _ _ _ _ _ _
      (nc 0 1 2 (by decide) (by decide) (by decide))
      (nc 0 1 3 (by decide) (by decide) (by decide))
      (nc 0 2 3 (by decide) (by decide) (by decide))
      (nc_l 0 1 2 (by decide) (by decide) (by decide))
      (nc_l 0 1 3 (by decide) (by decide) (by decide))
      (nc 1 2 3 (by decide) (by decide) (by decide))
      (nc_r 0 1 2 (by decide) (by decide) (by decide))
      (nc_l 0 2 3 (by decide) (by decide) (by decide))
      (nc_l 1 2 3 (by decide) (by decide) (by decide))
      (nc_r 0 1 3 (by decide) (by decide) (by decide))
      (nc_r 0 2 3 (by decide) (by decide) (by decide))
      (nc_r 1 2 3 (by decide) (by decide) (by decide))

/-- **Main Theorem (G1):** The pure `{0000, 0023}` regime is impossible on `K_5`. -/
theorem pureRegime_false {B : Fin 4 → Fin 5 → Fin 5 → ZMod 5}
    (hB : IsNormalizedZMod5 B) (hP : PureRegime B) : False := by
  obtain ⟨v, hv⟩ := pureRegime_exists_K4_three_zeros hB hP
  have hle := pureRegime_zeroEdgesAvoiding_le_two hB hP v
  omega

/-! ## Section 5: Sharpness BREAK Witnesses -/

/-- `S_4`-normalized 4-term full-support `4 × 4` family over `ZMod 5`. -/
structure IsNormalizedK4ZMod5 (M : Fin 4 → Fin 4 → Fin 4 → ZMod 5) : Prop where
  diag : ∀ k i, M k i i = 1
  nonzero : ∀ k i j, M k i j ≠ 0
  sum_eq : ∀ σ : Equiv.Perm (Fin 4),
    (∑ k : Fin 4, ∏ i : Fin 4, M k i (σ i)) = -(((Equiv.Perm.sign σ : ℤ)) : ZMod 5)

def breakK4Mat (k i j : Fin 4) : ZMod 5 :=
  match k.val, i.val, j.val with
  | 0, 0, _ => 1 | 0, 1, 0 => 4 | 0, 1, 1 => 1 | 0, 1, 2 => 4 | 0, 1, _ => 3
  | 0, 2, 0 => 4 | 0, 2, 1 => 4 | 0, 2, 2 => 1 | 0, 2, _ => 3
  | 0, _, 0 => 4 | 0, _, 1 => 3 | 0, _, 2 => 3 | 0, _, _ => 1
  | 1, 0, _ => 1 | 1, 1, 0 => 4 | 1, 1, 1 => 1 | 1, 1, 2 => 3 | 1, 1, _ => 1
  | 1, 2, 0 => 4 | 1, 2, 1 => 1 | 1, 2, 2 => 1 | 1, 2, _ => 4
  | 1, _, 0 => 4 | 1, _, 1 => 3 | 1, _, 2 => 1 | 1, _, _ => 1
  | 2, 0, _ => 1 | 2, 1, 0 => 4 | 2, 1, 1 => 1 | 2, 1, 2 => 1 | 2, 1, _ => 3
  | 2, 2, 0 => 4 | 2, 2, 1 => 3 | 2, 2, 2 => 1 | 2, 2, _ => 1
  | 2, _, 0 => 4 | 2, _, 1 => 1 | 2, _, 2 => 4 | 2, _, _ => 1
  | _, 0, _ => 1 | _, 1, 0 => 4 | _, 1, 1 => 1 | _, 1, 2 => 3 | _, 1, _ => 4
  | _, 2, 0 => 4 | _, 2, 1 => 3 | _, 2, 2 => 1 | _, 2, _ => 3
  | _, _, 0 => 4 | _, _, 1 => 4 | _, _, 2 => 3 | _, _, _ => 1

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
  have hb_eq : σ1 1 = b := rfl
  have hb0 : b ≠ 0 := by
    intro h; have h1 : σ1 1 = σ1 0 := by rw [hb_eq, h, hσ1_0]
    exact absurd (σ1.injective h1) (by decide)
  let σ2 : Equiv.Perm (Fin 4) := Equiv.swap 1 b * σ1
  have hσ2_0 : σ2 0 = 0 := by
    simp [σ2, Equiv.Perm.mul_apply, hσ1_0,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) hb0.symm]
  have hσ2_1 : σ2 1 = 1 := by simp [σ2, Equiv.Perm.mul_apply, hb_eq]
  have hc_eq : σ2 2 = c := rfl
  have hc0 : c ≠ 0 := by
    intro h; have h2 : σ2 2 = σ2 0 := by rw [hc_eq, h, hσ2_0]
    exact absurd (σ2.injective h2) (by decide)
  have hc1 : c ≠ 1 := by
    intro h; have h2 : σ2 2 = σ2 1 := by rw [hc_eq, h, hσ2_1]
    exact absurd (σ2.injective h2) (by decide)
  let σ3 : Equiv.Perm (Fin 4) := Equiv.swap 2 c * σ2
  have hσ3_0 : σ3 0 = 0 := by
    simp [σ3, Equiv.Perm.mul_apply, hσ2_0,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 2) hc0.symm]
  have hσ3_1 : σ3 1 = 1 := by
    simp [σ3, Equiv.Perm.mul_apply, hσ2_1,
      Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 2) hc1.symm]
  have hσ3_2 : σ3 2 = 2 := by simp [σ3, Equiv.Perm.mul_apply, hc_eq]
  have hσ3_3 : σ3 3 = 3 := by
    have h0 : σ3 3 ≠ 0 := fun h => absurd (σ3.injective (h.trans hσ3_0.symm)) (by decide)
    have h1 : σ3 3 ≠ 1 := fun h => absurd (σ3.injective (h.trans hσ3_1.symm)) (by decide)
    have h2 : σ3 3 ≠ 2 := fun h => absurd (σ3.injective (h.trans hσ3_2.symm)) (by decide)
    generalize σ3 3 = x at h0 h1 h2; fin_cases x <;> first | rfl | contradiction
  have hσ3_one : σ3 = 1 := Equiv.ext fun i => by
    fin_cases i
    · exact hσ3_0
    · exact hσ3_1
    · exact hσ3_2
    · exact hσ3_3
  have hdecomp : σ = Equiv.swap 0 a * Equiv.swap 1 b * Equiv.swap 2 c := by
    have h : Equiv.swap 2 c * (Equiv.swap 1 b * (Equiv.swap 0 a * σ)) = 1 := hσ3_one
    calc σ = Equiv.swap 0 a * (Equiv.swap 1 b * (Equiv.swap 2 c *
            (Equiv.swap 2 c * (Equiv.swap 1 b * (Equiv.swap 0 a * σ))))) := by
            simp [← mul_assoc]
      _ = Equiv.swap 0 a * (Equiv.swap 1 b * (Equiv.swap 2 c * 1)) := by rw [h]
      _ = Equiv.swap 0 a * Equiv.swap 1 b * Equiv.swap 2 c := by simp [mul_assoc]
  rw [hdecomp, map_mul, map_mul]
  push_cast
  rw [sign_swap_zmod5, sign_swap_zmod5, sign_swap_zmod5]

private lemma breakK4Mat_sum_kernel :
    ∀ x0 x1 x2 x3 : Fin 4,
      x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 →
      let b := Equiv.swap (0 : Fin 4) x0 x1
      let c := Equiv.swap (1 : Fin 4) b (Equiv.swap (0 : Fin 4) x0 x2)
      (breakK4Mat 0 0 x0 * breakK4Mat 0 1 x1 * breakK4Mat 0 2 x2 * breakK4Mat 0 3 x3 +
       breakK4Mat 1 0 x0 * breakK4Mat 1 1 x1 * breakK4Mat 1 2 x2 * breakK4Mat 1 3 x3 +
       breakK4Mat 2 0 x0 * breakK4Mat 2 1 x1 * breakK4Mat 2 2 x2 * breakK4Mat 2 3 x3 +
       breakK4Mat 3 0 x0 * breakK4Mat 3 1 x1 * breakK4Mat 3 2 x2 * breakK4Mat 3 3 x3) =
      -(swapSign4 0 x0 * swapSign4 1 b * swapSign4 2 c) := by
  decide

private lemma breakK4Mat_sum_eq : ∀ σ : Equiv.Perm (Fin 4),
    (∑ k : Fin 4, ∏ i : Fin 4, breakK4Mat k i (σ i)) = -(((Equiv.Perm.sign σ : ℤ)) : ZMod 5) := by
  intro σ
  rw [perm_fin4_sign_zmod5 σ, Fin.sum_univ_four]
  simp only [Fin.prod_univ_four]
  have h := breakK4Mat_sum_kernel (σ 0) (σ 1) (σ 2) (σ 3)
    (fun h => absurd (σ.injective h) (by decide))
    (fun h => absurd (σ.injective h) (by decide))
    (fun h => absurd (σ.injective h) (by decide))
    (fun h => absurd (σ.injective h) (by decide))
    (fun h => absurd (σ.injective h) (by decide))
    (fun h => absurd (σ.injective h) (by decide))
  simpa [mul_assoc] using h

/-- BREAK 1: Without `PureRegime`, an `S_4`-normalized `K_4` CAN carry four zero edges
    `(0, 1), (0, 2), (0, 3), (2, 3)` — simultaneously containing a star, a triangle, and
    a path of three zero edges (with `(1, 2)` and `(1, 3)` in `IsOrbit0244`). -/
theorem break_nonpure_K4_four_zeros :
    IsNormalizedK4ZMod5 breakK4Mat ∧
    (∀ k, breakK4Mat k 0 1 * breakK4Mat k 1 0 + 1 = 0) ∧
    (∀ k, breakK4Mat k 0 2 * breakK4Mat k 2 0 + 1 = 0) ∧
    (∀ k, breakK4Mat k 0 3 * breakK4Mat k 3 0 + 1 = 0) ∧
    (∀ k, breakK4Mat k 2 3 * breakK4Mat k 3 2 + 1 = 0) := by
  refine ⟨⟨by decide, by decide, breakK4Mat_sum_eq⟩, by decide, by decide, by decide, by decide⟩

/-- `S_3`-normalized 4-term full-support `3 × 3` family over `ZMod 5`. -/
structure IsNormalizedK3ZMod5 (M : Fin 4 → Fin 3 → Fin 3 → ZMod 5) : Prop where
  diag : ∀ k i, M k i i = 1
  nonzero : ∀ k i j, M k i j ≠ 0
  sum_eq : ∀ σ : Equiv.Perm (Fin 3),
    (∑ k : Fin 4, ∏ i : Fin 3, M k i (σ i)) = -(((Equiv.Perm.sign σ : ℤ)) : ZMod 5)

def breakK3Mat : Fin 4 → Fin 3 → Fin 3 → ZMod 5 :=
  ![ ![![1, 1, 1], ![4, 1, 2], ![4, 3, 1]],
     ![![1, 1, 1], ![4, 1, 1], ![4, 2, 1]],
     ![![1, 1, 1], ![4, 1, 1], ![4, 4, 1]],
     ![![1, 1, 1], ![4, 1, 2], ![4, 2, 1]] ]

/-- BREAK 2: On `K_3` (`S_3` alone, without a 4th vertex), a pure cherry `(0, 1), (0, 2)`
    with third edge `(1, 2)` in `IsOrbit0023` IS realized. -/
theorem break_pure_cherry_S3_realized :
    IsNormalizedK3ZMod5 breakK3Mat ∧
    (∀ k, breakK3Mat k 0 1 * breakK3Mat k 1 0 + 1 = 0) ∧
    (∀ k, breakK3Mat k 0 2 * breakK3Mat k 2 0 + 1 = 0) ∧
    IsOrbit0023 (fun k => breakK3Mat k 1 2 * breakK3Mat k 2 1 + 1) := by
  refine ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide⟩

end KBL.PermDetZMod5ZeroK4
