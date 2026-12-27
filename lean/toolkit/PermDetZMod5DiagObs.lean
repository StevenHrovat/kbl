import Mathlib

/-!
# PermDetZMod5DiagObs — ZMod 5 Equal-Diagonal Normalization, Petersen Orthogonality,
  Isotropic-Free Shift Space, 1-Term S_3 Elimination, and w = -1 S_4 Obstruction

## Verbose IM Frame (DMP / PDL)
- **COUNT:** 1 exact normalization theorem (`normalize_of_card_le_one`: card <= 1 at p ->
  IsNormalizedZMod5), 1 shifted edge-vector space V subset e^perp subset (ZMod 5)^4,
  1 isotropic-free theorem (`isotropic_in_V_eq_zero`), 1 disjoint-permutation orthogonality
  law (`edgeV_orth_perm_fixing`) yielding Petersen-graph orthogonality on disjoint edges of
  K_5 (`edgeV_orth_disjoint_edges`), 1 sharp 1-term S_3 obstruction (`no_one_term_S3`)
  eliminating both the (2,2,2,4) and (3,4,4,4) orbits (`edgeV_no_orbit_2224`,
  `edgeV_no_orbit_3444`), 1 S_4 obstruction eliminating the uniform v(e) = 0 (w = -1)
  regime on any 4 vertices (`no_all_neg_one_S4`), and 2 sharpness BREAK witnesses.
- **WHY-LINKS:**
  - Directly targets the live open 30p certified-cut pieces 74a155dd9008 (piece 1 of 3:
    card <= 1 at some p) and 66a0b99b197b (piece 3 of 3) of 4b71a43678c7
    (R_{F_5}(perm_5) >= 5 full-support half, question 4fa5e4a46e08), extending
    toolkit bricks 2nf (PermDetHadamardObs.lean) and 2nk (PermDetRankThreeObs.lean).
  - Under card <= 1 at p, all 4 terms at p equal c = -sign(p); dividing each row by
    A k i (p i) and permuting columns by p yields B k i i = 1, B k i j != 0, and
    sum_k prod_i B k i (sigma i) = -sign(sigma).
  - For every edge {i, j}, w_k(i,j) = B k i j * B k j i satisfies sum w_k = 1, so
    v_k(i,j) = w_k(i,j) + 1 lies in V = {v in e^perp : forall k, v k != 1}.
  - Over ZMod 5, 0 is the ONLY isotropic vector in V, and every v(i, j) is orthogonal
    to P(tau) for every tau in S_3(Fin 5 \ {i, j}).
  - Orbits (2,2,2,4) and (3,4,4,4) force a single term P_{k0}(tau) = sign(tau) on S_3,
    contradicting P(a,b)*P(b,c)*P(a,c) = P(a,b,c)*P(a,c,b) (-1 = 1 in ZMod 5).
  - If all edges of {0,1,2,3} have v(e) = 0 (w = -1), diagonal conjugation reduces the
    3-cycles (0,1,2), (0,2,3) and 4-cycles (0,1,2,3), (0,3,2,1) to two vectors x, z in
    {1,2,3,4}^4 with sum u = 1 and sum u^{-1} = 4 (16 vectors), and ZERO pairs (x, z)
    satisfy sum(x*z) = 4 and sum(x^{-1}*z^{-1}) = 4.
- **TICKS:** Purely algebraic ring/field derivations + finite decide over (ZMod 5)^4
  and the 16-element good-vector list; zero sorry, no native_decide, standard axioms only.
- **BREAK:**
  1. `break_isotropic_outside_V`: v = (1, 2, 3, 4) in e^perp is nonzero and isotropic
     over ZMod 5, proving the full-support constraint v k != 1 is sharp.
  2. `break_neg_one_S3_exists`: over ZMod 5, x = (1, 3, 3, 4) satisfies sum x = 1 and
     sum x^{-1} = 4, proving the w = -1 obstruction genuinely requires S_4 rather than S_3.

Created with AI assistance (hunt/2026-12-27-0744).
-/

namespace KBL.PermDetZMod5DiagObs

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

open Equiv Finset

/-- Exact formal statement of OpenGoat pnp 30p certified-cut piece 1 of 3 `74a155dd9008`
    (parent `4b71a43678c7`, question `4fa5e4a46e08`). -/
def Hub_74a155dd9008 : Prop :=
  ∀ A : Fin 4 → Fin 5 → Fin 5 → ZMod 5,
    (∀ k : Fin 4, ∀ i j : Fin 5, A k i j ≠ 0) →
    (∀ σ : Equiv.Perm (Fin 5),
      (∑ k : Fin 4, ∏ i : Fin 5, A k i (σ i)) = (((Equiv.Perm.sign σ : ℤ)) : ZMod 5)) →
    (∃ p : Equiv.Perm (Fin 5),
      (Finset.univ.image (fun k : Fin 4 => ∏ i : Fin 5, A k i (p i))).card ≤ 1) →
    False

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

/-- Normalized 4-term full-support Fin 5 family over ZMod 5 with unit diagonal
    and negated sign sum `-sign(σ)`. -/
structure IsNormalizedZMod5 (B : Fin 4 → Fin 5 → Fin 5 → ZMod 5) : Prop where
  diag : ∀ k i, B k i i = 1
  nonzero : ∀ k i j, B k i j ≠ 0
  sum_eq : ∀ σ : Equiv.Perm (Fin 5),
    (∑ k : Fin 4, ∏ i : Fin 5, B k i (σ i)) = -(((Equiv.Perm.sign σ : ℤ)) : ZMod 5)

/-- Helper: `((sign p : ℤ) : ZMod 5) * ((sign p : ℤ) : ZMod 5) = 1`. -/
lemma sign_zmod5_mul_self (p : Equiv.Perm (Fin 5)) :
    (((Equiv.Perm.sign p : ℤ)) : ZMod 5) * (((Equiv.Perm.sign p : ℤ)) : ZMod 5) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> simp [h]

/-- Normalization theorem: if a full-support 4-term Hadamard-determinant family over ZMod 5
    has `card ≤ 1` at some permutation `p`, then scaling each row by `(A k i (p i))⁻¹` and
    permuting columns by `p` yields a family satisfying `IsNormalizedZMod5`. -/
theorem normalize_of_card_le_one
    (A : Fin 4 → Fin 5 → Fin 5 → ZMod 5)
    (hA : ∀ k : Fin 4, ∀ i j : Fin 5, A k i j ≠ 0)
    (hsum : ∀ σ : Equiv.Perm (Fin 5),
      (∑ k : Fin 4, ∏ i : Fin 5, A k i (σ i)) = (((Equiv.Perm.sign σ : ℤ)) : ZMod 5))
    (p : Equiv.Perm (Fin 5))
    (hcard : (Finset.univ.image (fun k : Fin 4 => ∏ i : Fin 5, A k i (p i))).card ≤ 1) :
    ∃ B : Fin 4 → Fin 5 → Fin 5 → ZMod 5, IsNormalizedZMod5 B := by
  set c : ZMod 5 := ∏ i : Fin 5, A 0 i (p i)
  have hconst : ∀ k : Fin 4, (∏ i : Fin 5, A k i (p i)) = c := by
    intro k
    have hk : (∏ i : Fin 5, A k i (p i)) ∈
        Finset.univ.image (fun k : Fin 4 => ∏ i : Fin 5, A k i (p i)) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ k)
    have h0 : c ∈ Finset.univ.image (fun k : Fin 4 => ∏ i : Fin 5, A k i (p i)) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ (0 : Fin 4))
    exact Finset.card_le_one.mp hcard _ hk _ h0
  have hc_eq : c = -(((Equiv.Perm.sign p : ℤ)) : ZMod 5) := by
    have hp := hsum p
    simp_rw [hconst] at hp
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hp
    have h4 : (4 : ZMod 5) = -1 := by decide
    rw [h4, neg_one_mul] at hp
    exact neg_eq_iff_eq_neg.mp hp
  have hc_mul : c * (-(((Equiv.Perm.sign p : ℤ)) : ZMod 5)) = 1 := by
    rw [hc_eq, neg_mul_neg]
    exact sign_zmod5_mul_self p
  have hc_inv : c⁻¹ = -(((Equiv.Perm.sign p : ℤ)) : ZMod 5) :=
    (eq_inv_of_mul_eq_one_right hc_mul).symm
  refine ⟨fun k i j => A k i (p j) * (A k i (p i))⁻¹, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro k i
    exact mul_inv_cancel₀ (hA k i (p i))
  · intro k i j
    exact mul_ne_zero (hA k i (p j)) (inv_ne_zero (hA k i (p i)))
  · intro σ
    have hprod : ∀ k : Fin 4,
        (∏ i : Fin 5, A k i (p (σ i)) * (A k i (p i))⁻¹) =
          (∏ i : Fin 5, A k i ((p * σ) i)) * c⁻¹ := by
      intro k
      rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, hconst k]
      rfl
    simp_rw [hprod, ← Finset.sum_mul, hsum (p * σ), hc_inv]
    have hsign : (((Equiv.Perm.sign (p * σ) : ℤ)) : ZMod 5) =
        (((Equiv.Perm.sign p : ℤ)) : ZMod 5) * (((Equiv.Perm.sign σ : ℤ)) : ZMod 5) := by
      rw [map_mul, Units.val_mul, Int.cast_mul]
    rw [hsign]
    calc
      (((Equiv.Perm.sign p : ℤ)) : ZMod 5) * (((Equiv.Perm.sign σ : ℤ)) : ZMod 5) *
          -(((Equiv.Perm.sign p : ℤ)) : ZMod 5)
          = -((((Equiv.Perm.sign p : ℤ)) : ZMod 5) * (((Equiv.Perm.sign p : ℤ)) : ZMod 5) *
              (((Equiv.Perm.sign σ : ℤ)) : ZMod 5)) := by ring
      _ = -(((Equiv.Perm.sign σ : ℤ)) : ZMod 5) := by rw [sign_zmod5_mul_self p, one_mul]

/-- Transposition weight vector `w_k(i, j) = B k i j * B k j i`. -/
def edgeW (B : Fin 4 → Fin 5 → Fin 5 → ZMod 5) (i j : Fin 5) : Fin 4 → ZMod 5 :=
  fun k => B k i j * B k j i

/-- Shifted edge vector `v_k(i, j) = w_k(i, j) + 1`. -/
def edgeV (B : Fin 4 → Fin 5 → Fin 5 → ZMod 5) (i j : Fin 5) : Fin 4 → ZMod 5 :=
  fun k => edgeW B i j k + 1

/-- Every entry of `edgeW` is nonzero. -/
lemma edgeW_ne_zero {B} (hB : IsNormalizedZMod5 B) (i j : Fin 5) (k : Fin 4) :
    edgeW B i j k ≠ 0 :=
  mul_ne_zero (hB.nonzero k i j) (hB.nonzero k j i)

/-- Every entry of `edgeV` is not equal to `1`. -/
lemma edgeV_ne_one {B} (hB : IsNormalizedZMod5 B) (i j : Fin 5) (k : Fin 4) :
    edgeV B i j k ≠ 1 := by
  intro h
  have : edgeW B i j k = 0 := by
    have h' : edgeW B i j k + 1 = 0 + 1 := by simpa [edgeV] using h
    exact add_right_cancel h'
  exact edgeW_ne_zero hB i j k this

/-- Product along a transposition `swap i j` equals `edgeW B i j k`. -/
lemma prod_swap_eq_edgeW {B} (hB : IsNormalizedZMod5 B) {i j : Fin 5} (hij : i ≠ j) (k : Fin 4) :
    (∏ m : Fin 5, B k m (Equiv.swap i j m)) = edgeW B i j k := by
  have hmem : ({i, j} : Finset (Fin 5)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.prod_subset hmem]
  · rw [Finset.prod_pair hij, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rfl
  · intro m _ hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    rw [Equiv.swap_apply_of_ne_of_ne hm.1 hm.2, hB.diag k m]

/-- For `i ≠ j`, the coordinates of `edgeW B i j` sum to `1` in `ZMod 5`. -/
lemma edgeW_sum {B} (hB : IsNormalizedZMod5 B) {i j : Fin 5} (hij : i ≠ j) :
    (∑ k : Fin 4, edgeW B i j k) = 1 := by
  have hs := hB.sum_eq (Equiv.swap i j)
  simp_rw [prod_swap_eq_edgeW hB hij] at hs
  rw [Equiv.Perm.sign_swap hij] at hs
  simpa using hs

/-- For `i ≠ j`, `edgeV B i j` lies in `e^⊥`: its coordinates sum to `0` in `ZMod 5`. -/
lemma edgeV_dot_ones {B} (hB : IsNormalizedZMod5 B) {i j : Fin 5} (hij : i ≠ j) :
    (∑ k : Fin 4, edgeV B i j k) = 0 := by
  simp only [edgeV, Finset.sum_add_distrib, edgeW_sum hB hij, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_one]
  decide

/-- Isotropic-free theorem in `V = {v ∈ e^⊥ : ∀ k, v k ≠ 1}` over `ZMod 5`:
    the ONLY isotropic vector in `V` is `0`. -/
private lemma isotropic_tuple_eq_zero :
    ∀ a b c d : ZMod 5,
      a ≠ 1 → b ≠ 1 → c ≠ 1 → d ≠ 1 →
      a + b + c + d = 0 →
      a * a + b * b + c * c + d * d = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  decide

theorem isotropic_in_V_eq_zero (v : Fin 4 → ZMod 5)
    (hne1 : ∀ k, v k ≠ 1)
    (hsum : (∑ k : Fin 4, v k) = 0)
    (hiso : (∑ k : Fin 4, v k * v k) = 0) :
    v = 0 := by
  rw [Fin.sum_univ_four] at hsum hiso
  obtain ⟨h0, h1, h2, h3⟩ :=
    isotropic_tuple_eq_zero (v 0) (v 1) (v 2) (v 3)
      (hne1 0) (hne1 1) (hne1 2) (hne1 3) hsum hiso
  ext k
  fin_cases k <;> assumption

/-- Product along `swap i j * τ` when `τ` fixes `i` and `j` factors as `edgeW * prod τ`. -/
lemma prod_swap_mul_eq {B} (hB : IsNormalizedZMod5 B) {i j : Fin 5} (hij : i ≠ j)
    (τ : Equiv.Perm (Fin 5)) (hi : τ i = i) (hj : τ j = j) (k : Fin 4) :
    (∏ m : Fin 5, B k m ((Equiv.swap i j * τ) m)) =
      edgeW B i j k * (∏ m : Fin 5, B k m (τ m)) := by
  have h1 : (∏ m : Fin 5, B k m ((Equiv.swap i j * τ) m)) =
      (B k i j * B k j i) * ∏ m ∈ (Finset.univ.erase i).erase j, B k m (τ m) := by
    have hi_mem : i ∈ (Finset.univ : Finset (Fin 5)) := Finset.mem_univ i
    have hj_mem : j ∈ (Finset.univ.erase i : Finset (Fin 5)) :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase _ _ hi_mem, ← Finset.mul_prod_erase _ _ hj_mem]
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, hi, hj, Equiv.swap_apply_left,
      Equiv.swap_apply_right, mul_assoc]
    congr 1
    congr 1
    apply Finset.prod_congr rfl
    intro m hm
    simp only [Finset.mem_erase] at hm
    have hτi : τ m ≠ i := by
      intro h; exact hm.2.1 (τ.injective (h.trans hi.symm))
    have hτj : τ m ≠ j := by
      intro h; exact hm.1 (τ.injective (h.trans hj.symm))
    rw [Equiv.swap_apply_of_ne_of_ne hτi hτj]
  have h2 : (∏ m : Fin 5, B k m (τ m)) = ∏ m ∈ (Finset.univ.erase i).erase j, B k m (τ m) := by
    have hi_mem : i ∈ (Finset.univ : Finset (Fin 5)) := Finset.mem_univ i
    have hj_mem : j ∈ (Finset.univ.erase i : Finset (Fin 5)) :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase _ _ hi_mem, ← Finset.mul_prod_erase _ _ hj_mem]
    rw [hi, hj, hB.diag k i, hB.diag k j, one_mul, one_mul]
  rw [h1, h2]
  rfl

/-- Fundamental orthogonality law: for any edge `{i, j}` and any permutation `τ` fixing `i` and `j`,
    `edgeV B i j` is orthogonal to the 4-term vector `(∏ m, B k m (τ m))_k`. -/
theorem edgeV_orth_perm_fixing {B} (hB : IsNormalizedZMod5 B) {i j : Fin 5} (hij : i ≠ j)
    (τ : Equiv.Perm (Fin 5)) (hi : τ i = i) (hj : τ j = j) :
    (∑ k : Fin 4, edgeV B i j k * (∏ m : Fin 5, B k m (τ m))) = 0 := by
  have h1 := hB.sum_eq (Equiv.swap i j * τ)
  have h2 := hB.sum_eq τ
  simp_rw [prod_swap_mul_eq hB hij τ hi hj] at h1
  have hsign : (((Equiv.Perm.sign (Equiv.swap i j * τ) : ℤ)) : ZMod 5) =
      -(((Equiv.Perm.sign τ : ℤ)) : ZMod 5) := by
    rw [map_mul, Equiv.Perm.sign_swap hij, Units.val_mul]
    simp
  rw [hsign, neg_neg] at h1
  calc
    (∑ k : Fin 4, edgeV B i j k * (∏ m : Fin 5, B k m (τ m)))
        = (∑ k : Fin 4, edgeW B i j k * (∏ m : Fin 5, B k m (τ m))) +
            (∑ k : Fin 4, ∏ m : Fin 5, B k m (τ m)) := by
          simp only [edgeV, add_mul, one_mul, Finset.sum_add_distrib]
    _ = (((Equiv.Perm.sign τ : ℤ)) : ZMod 5) + -(((Equiv.Perm.sign τ : ℤ)) : ZMod 5) := by
          rw [h1, h2]
    _ = 0 := add_neg_cancel _

/-- Petersen-graph orthogonality: any two vertex-disjoint edges of `K₅` have orthogonal
    shifted vectors `edgeV B i j · edgeV B a b = 0` in `e^⊥`. -/
theorem edgeV_orth_disjoint_edges {B} (hB : IsNormalizedZMod5 B)
    {i j a b : Fin 5} (hij : i ≠ j) (hab : a ≠ b)
    (hia : i ≠ a) (hib : i ≠ b) (hja : j ≠ a) (hjb : j ≠ b) :
    (∑ k : Fin 4, edgeV B i j k * edgeV B a b k) = 0 := by
  have hτ := edgeV_orth_perm_fixing hB hij (Equiv.swap a b)
    (Equiv.swap_apply_of_ne_of_ne hia hib)
    (Equiv.swap_apply_of_ne_of_ne hja hjb)
  simp_rw [prod_swap_eq_edgeW hB hab] at hτ
  calc
    (∑ k : Fin 4, edgeV B i j k * edgeV B a b k)
        = (∑ k : Fin 4, edgeV B i j k * edgeW B a b k) + (∑ k : Fin 4, edgeV B i j k) := by
          simp only [edgeV, mul_add, mul_one, Finset.sum_add_distrib]
    _ = 0 + 0 := by rw [hτ, edgeV_dot_ones hB hij]
    _ = 0 := zero_add 0

/-- 1-term `S₃` obstruction: no single matrix `M : Fin 5 → Fin 5 → ZMod 5` with unit diagonal
    can match `sign(τ)` on the 6 permutations of `{a, b, c}`. -/
theorem no_one_term_S3 (M : Fin 5 → Fin 5 → ZMod 5)
    (hdiag : ∀ m, M m m = 1)
    {a b c : Fin 5} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hM : ∀ τ : Equiv.Perm (Fin 5),
      (∀ m, m ≠ a → m ≠ b → m ≠ c → τ m = m) →
      (∏ m : Fin 5, M m (τ m)) = (((Equiv.Perm.sign τ : ℤ)) : ZMod 5)) :
    False := by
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
      have hmem : ({x, y} : Finset (Fin 5)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.prod_subset hmem]
      · rw [Finset.prod_pair hxy, Equiv.swap_apply_left, Equiv.swap_apply_right]
      · intro m _ hm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        rw [Equiv.swap_apply_of_ne_of_ne hm.1 hm.2, hdiag m]
    rw [hp] at hτ
    simpa using hτ
  have hwab : M a b * M b a = -1 := hprod_swap a b hab (Or.inl rfl) (Or.inr (Or.inl rfl))
  have hwbc : M b c * M c b = -1 := hprod_swap b c hbc (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
  have hwac : M a c * M c a = -1 := hprod_swap a c hac (Or.inl rfl) (Or.inr (Or.inr rfl))
  let cyc1 : Equiv.Perm (Fin 5) := Equiv.swap a b * Equiv.swap b c
  have hcyc1_fix : ∀ m, m ≠ a → m ≠ b → m ≠ c → cyc1 m = m := by
    intro m hma hmb hmc
    simp [cyc1, Equiv.swap_apply_of_ne_of_ne hmb hmc, Equiv.swap_apply_of_ne_of_ne hma hmb]
  have hcyc1_val : (∏ m : Fin 5, M m (cyc1 m)) = M a b * M b c * M c a := by
    have hmem : ({a, b, c} : Finset (Fin 5)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.prod_subset hmem]
    · have ha_not : a ∉ ({b, c} : Finset (Fin 5)) := by simp [hab, hac]
      rw [Finset.prod_insert ha_not, Finset.prod_pair hbc]
      have hca : cyc1 a = b := by simp [cyc1, Equiv.swap_apply_of_ne_of_ne hab hac]
      have hcb : cyc1 b = c := by simp [cyc1, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
      have hcc : cyc1 c = a := by simp [cyc1]
      rw [hca, hcb, hcc, mul_assoc]
    · intro m _ hm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      rw [hcyc1_fix m hm.1 hm.2.1 hm.2.2, hdiag m]
  have hcyc1_sign : (((Equiv.Perm.sign cyc1 : ℤ)) : ZMod 5) = 1 := by
    simp [cyc1, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hbc]
  have hc1 : M a b * M b c * M c a = 1 := by
    have := hM cyc1 hcyc1_fix
    rw [hcyc1_val, hcyc1_sign] at this
    exact this
  let cyc2 : Equiv.Perm (Fin 5) := Equiv.swap a c * Equiv.swap c b
  have hcyc2_fix : ∀ m, m ≠ a → m ≠ b → m ≠ c → cyc2 m = m := by
    intro m hma hmb hmc
    simp [cyc2, Equiv.swap_apply_of_ne_of_ne hmc hmb, Equiv.swap_apply_of_ne_of_ne hma hmc]
  have hcyc2_val : (∏ m : Fin 5, M m (cyc2 m)) = M a c * M c b * M b a := by
    have hmem : ({a, b, c} : Finset (Fin 5)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.prod_subset hmem]
    · have ha_not : a ∉ ({b, c} : Finset (Fin 5)) := by simp [hab, hac]
      rw [Finset.prod_insert ha_not, Finset.prod_pair hbc]
      have hca : cyc2 a = c := by simp [cyc2, Equiv.swap_apply_of_ne_of_ne hac hab]
      have hcb : cyc2 b = a := by simp [cyc2]
      have hcc : cyc2 c = b := by simp [cyc2, Equiv.swap_apply_of_ne_of_ne hab.symm hbc]
      rw [hca, hcb, hcc]
      ring
    · intro m _ hm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      rw [hcyc2_fix m hm.1 hm.2.1 hm.2.2, hdiag m]
  have hcyc2_sign : (((Equiv.Perm.sign cyc2 : ℤ)) : ZMod 5) = 1 := by
    simp [cyc2, Equiv.Perm.sign_swap hac, Equiv.Perm.sign_swap hbc.symm]
  have hc2 : M a c * M c b * M b a = 1 := by
    have := hM cyc2 hcyc2_fix
    rw [hcyc2_val, hcyc2_sign] at this
    exact this
  have hcontra : (-1 : ZMod 5) = 1 := by
    calc
      (-1 : ZMod 5) = (-1) * (-1) * (-1) := by decide
      _ = (M a b * M b a) * (M b c * M c b) * (M a c * M c a) := by rw [hwab, hwbc, hwac]
      _ = (M a b * M b c * M c a) * (M a c * M c b * M b a) := by ring
      _ = 1 * 1 := by rw [hc1, hc2]
      _ = 1 := one_mul 1
  exact absurd hcontra (by decide)

/-- Helper: given any two distinct vertices `i, j : Fin 5`, there exist three distinct
    vertices `a, b, c : Fin 5` disjoint from `{i, j}`. -/
lemma exists_three_compl_disjoint {i j : Fin 5} (hij : i ≠ j) :
    ∃ a b c : Fin 5, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      a ≠ i ∧ a ≠ j ∧ b ≠ i ∧ b ≠ j ∧ c ≠ i ∧ c ≠ j := by
  revert i j hij
  decide

/-- Orbit elimination 1: no edge can have `edgeV B i j` in the `(2, 2, 2, 4)` orbit. -/
theorem edgeV_no_orbit_2224 {B} (hB : IsNormalizedZMod5 B) {i j : Fin 5} (hij : i ≠ j)
    (k0 : Fin 4) (hk0 : edgeV B i j k0 = 4) (hrest : ∀ k ≠ k0, edgeV B i j k = 2) :
    False := by
  obtain ⟨a, b, c, hab, hbc, hac, hai, haj, hbi, hbj, hci, hcj⟩ := exists_three_compl_disjoint hij
  apply no_one_term_S3 (B k0) (hB.diag k0) hab hbc hac
  intro τ hfix
  have hi : τ i = i := hfix i hai.symm hbi.symm hci.symm
  have hj : τ j = j := hfix j haj.symm hbj.symm hcj.symm
  have horth := edgeV_orth_perm_fixing hB hij τ hi hj
  have hsum := hB.sum_eq τ
  let P : Fin 4 → ZMod 5 := fun k => ∏ m : Fin 5, B k m (τ m)
  have hdecomp : (∑ k : Fin 4, edgeV B i j k * P k) =
      2 * (∑ k : Fin 4, P k) + 2 * P k0 := by
    have hstep : ∀ k : Fin 4, edgeV B i j k * P k = 2 * P k + if k = k0 then 2 * P k0 else 0 := by
      intro k
      by_cases hk : k = k0
      · subst hk
        rw [if_pos rfl, hk0]
        ring
      · rw [if_neg hk, hrest k hk, add_zero]
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  change (∑ k : Fin 4, edgeV B i j k * P k) = 0 at horth
  change (∑ k : Fin 4, P k) = -(((Equiv.Perm.sign τ : ℤ)) : ZMod 5) at hsum
  rw [hdecomp, hsum] at horth
  have h2 : 2 * P k0 = 2 * (((Equiv.Perm.sign τ : ℤ)) : ZMod 5) := by
    calc
      2 * P k0 = (2 * -(((Equiv.Perm.sign τ : ℤ)) : ZMod 5) + 2 * P k0) +
          2 * (((Equiv.Perm.sign τ : ℤ)) : ZMod 5) := by ring
      _ = 0 + 2 * (((Equiv.Perm.sign τ : ℤ)) : ZMod 5) := by rw [horth]
      _ = 2 * (((Equiv.Perm.sign τ : ℤ)) : ZMod 5) := zero_add _
  have h2ne : (2 : ZMod 5) ≠ 0 := by decide
  exact mul_left_cancel₀ h2ne h2

/-- Orbit elimination 2: no edge can have `edgeV B i j` in the `(3, 4, 4, 4)` orbit. -/
theorem edgeV_no_orbit_3444 {B} (hB : IsNormalizedZMod5 B) {i j : Fin 5} (hij : i ≠ j)
    (k0 : Fin 4) (hk0 : edgeV B i j k0 = 3) (hrest : ∀ k ≠ k0, edgeV B i j k = 4) :
    False := by
  obtain ⟨a, b, c, hab, hbc, hac, hai, haj, hbi, hbj, hci, hcj⟩ := exists_three_compl_disjoint hij
  apply no_one_term_S3 (B k0) (hB.diag k0) hab hbc hac
  intro τ hfix
  have hi : τ i = i := hfix i hai.symm hbi.symm hci.symm
  have hj : τ j = j := hfix j haj.symm hbj.symm hcj.symm
  have horth := edgeV_orth_perm_fixing hB hij τ hi hj
  have hsum := hB.sum_eq τ
  let P : Fin 4 → ZMod 5 := fun k => ∏ m : Fin 5, B k m (τ m)
  have hdecomp : (∑ k : Fin 4, edgeV B i j k * P k) =
      4 * (∑ k : Fin 4, P k) + 4 * P k0 := by
    have hstep : ∀ k : Fin 4, edgeV B i j k * P k = 4 * P k + if k = k0 then 4 * P k0 else 0 := by
      intro k
      by_cases hk : k = k0
      · subst hk
        rw [if_pos rfl, hk0]
        have h3 : (3 : ZMod 5) = 4 + 4 := by decide
        rw [h3, add_mul]
      · rw [if_neg hk, hrest k hk, add_zero]
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  change (∑ k : Fin 4, edgeV B i j k * P k) = 0 at horth
  change (∑ k : Fin 4, P k) = -(((Equiv.Perm.sign τ : ℤ)) : ZMod 5) at hsum
  rw [hdecomp, hsum] at horth
  have h4 : 4 * P k0 = 4 * (((Equiv.Perm.sign τ : ℤ)) : ZMod 5) := by
    calc
      4 * P k0 = (4 * -(((Equiv.Perm.sign τ : ℤ)) : ZMod 5) + 4 * P k0) +
          4 * (((Equiv.Perm.sign τ : ℤ)) : ZMod 5) := by ring
      _ = 0 + 4 * (((Equiv.Perm.sign τ : ℤ)) : ZMod 5) := by rw [horth]
      _ = 4 * (((Equiv.Perm.sign τ : ℤ)) : ZMod 5) := zero_add _
  have h4ne : (4 : ZMod 5) ≠ 0 := by decide
  exact mul_left_cancel₀ h4ne h4

private lemma zmod5_inv_eq_cube (x : ZMod 5) : x⁻¹ = x * x * x := by
  by_cases h0 : x = 0
  · subst h0; simp
  · have h1 : x * (x * x * x) = 1 := by
      revert x h0; decide
    exact (eq_inv_of_mul_eq_one_right h1).symm

/-- The exact 16 four-tuples over `ZMod 5` compatible with `w = -1` on `S₃`. -/
private def goodNegOneList : List (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) :=
  [(1, 3, 3, 4), (1, 3, 4, 3), (1, 4, 3, 3), (2, 3, 3, 3), (3, 1, 3, 4), (3, 1, 4, 3), (3, 2, 3, 3), (3, 3, 1, 4), (3, 3, 2, 3), (3, 3, 3, 2), (3, 3, 4, 1), (3, 4, 1, 3), (3, 4, 3, 1), (4, 1, 3, 3), (4, 3, 1, 3), (4, 3, 3, 1)]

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

private lemma no_goodNegOne_pair_list :
    ∀ p ∈ goodNegOneList, ∀ q ∈ goodNegOneList,
      ¬ (p.1 * q.1 + p.2.1 * q.2.1 + p.2.2.1 * q.2.2.1 + p.2.2.2 * q.2.2.2 = 4 ∧
         (p.1 * p.1 * p.1) * (q.1 * q.1 * q.1) +
         (p.2.1 * p.2.1 * p.2.1) * (q.2.1 * q.2.1 * q.2.1) +
         (p.2.2.1 * p.2.2.1 * p.2.2.1) * (q.2.2.1 * q.2.2.1 * q.2.2.1) +
         (p.2.2.2 * p.2.2.2 * p.2.2.2) * (q.2.2.2 * q.2.2.2 * q.2.2.2) = 4) := by
  intro p hp q hq ⟨h1, h2⟩
  have hall := List.all_eq_true.mp all_goodNegOne_pairs_bad p hp
  have hbad := List.all_eq_true.mp hall q hq
  simp [badPairCheck, h1, h2] at hbad

/-- Predicate for 4-tuples `u : Fin 4 → ZMod 5` compatible with `w = -1` on `S₃`. -/
def IsGoodNegOneVec (u : Fin 4 → ZMod 5) : Prop :=
  (∀ k, u k ≠ 0) ∧ (∑ k : Fin 4, u k) = 1 ∧ (∑ k : Fin 4, (u k)⁻¹) = 4

/-- Finite `S₄` pair obstruction for `w = -1`: no pair `(x, z)` of `S₃`-good vectors
    satisfies `∑ x*z = 4` and `∑ x⁻¹*z⁻¹ = 4`. -/
theorem no_neg_one_S4_pair (x z : Fin 4 → ZMod 5)
    (hx : IsGoodNegOneVec x)
    (hz : IsGoodNegOneVec z)
    (hxz : (∑ k : Fin 4, x k * z k) = 4)
    (hxz_inv : (∑ k : Fin 4, (x k)⁻¹ * (z k)⁻¹) = 4) :
    False := by
  obtain ⟨hx0, hx1, hx2⟩ := hx
  obtain ⟨hz0, hz1, hz2⟩ := hz
  rw [Fin.sum_univ_four] at hx1 hx2 hz1 hz2 hxz hxz_inv
  simp only [zmod5_inv_eq_cube] at hx2 hz2 hxz_inv
  have hpx := mem_goodNegOneList (x 0) (x 1) (x 2) (x 3) (hx0 0) (hx0 1) (hx0 2) (hx0 3) hx1 hx2
  have hpz := mem_goodNegOneList (z 0) (z 1) (z 2) (z 3) (hz0 0) (hz0 1) (hz0 2) (hz0 3) hz1 hz2
  exact no_goodNegOne_pair_list _ hpx _ hpz ⟨hxz, hxz_inv⟩

/-- Algebraic `S₄` obstruction for the uniform `w = -1` (`edgeV = 0`) regime:
    if `B` satisfies `IsNormalizedZMod5` and `edgeW B i j k = -1` for all distinct
    `i, j ∈ {0, 1, 2, 3}` and all `k : Fin 4`, then `False`. -/
theorem no_all_neg_one_S4 {B} (hB : IsNormalizedZMod5 B)
    (hw : ∀ i j : Fin 5, i.val < 4 → j.val < 4 → i ≠ j → ∀ k : Fin 4, edgeW B i j k = -1) :
    False := by
  let x : Fin 4 → ZMod 5 := fun k => B k 0 1 * B k 1 2 * (B k 0 2)⁻¹
  let z : Fin 4 → ZMod 5 := fun k => B k 0 2 * B k 2 3 * (B k 0 3)⁻¹
  have hinv_entry : ∀ i j : Fin 5, i.val < 4 → j.val < 4 → i ≠ j → ∀ k : Fin 4,
      B k j i = -(B k i j)⁻¹ := by
    intro i j hi hj hij k
    have hne := hB.nonzero k i j
    have hwij : B k i j * B k j i = -1 := hw i j hi hj hij k
    calc
      B k j i = (B k i j)⁻¹ * (B k i j * B k j i) := by rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      _ = -(B k i j)⁻¹ := by rw [hwij]; ring
  have h3cyc : ∀ a b : Fin 5, a.val < 4 → b.val < 4 → a ≠ 0 → b ≠ 0 → a ≠ b →
      (∑ k : Fin 4, B k 0 a * B k a b * (B k 0 b)⁻¹) = 1 ∧
      (∑ k : Fin 4, (B k 0 a * B k a b * (B k 0 b)⁻¹)⁻¹) = 4 := by
    intro a b ha hb ha0 hb0 hab
    let cyc : Equiv.Perm (Fin 5) := Equiv.swap 0 a * Equiv.swap a b
    have hval1 : ∀ k : Fin 4, (∏ m : Fin 5, B k m (cyc m)) = -(B k 0 a * B k a b * (B k 0 b)⁻¹) := by
      intro k
      have hmem : ({0, a, b} : Finset (Fin 5)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.prod_subset hmem]
      · have h0_not : (0 : Fin 5) ∉ ({a, b} : Finset (Fin 5)) := by simp [ha0.symm, hb0.symm]
        rw [Finset.prod_insert h0_not, Finset.prod_pair hab]
        have hc0 : cyc 0 = a := by simp [cyc, Equiv.swap_apply_of_ne_of_ne ha0.symm hb0.symm]
        have hca : cyc a = b := by simp [cyc, Equiv.swap_apply_of_ne_of_ne hb0 hab.symm]
        have hcb : cyc b = 0 := by simp [cyc]
        rw [hc0, hca, hcb, hinv_entry 0 b (by decide) hb hb0.symm k]
        ring
      · intro m _ hm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        have : cyc m = m := by
          simp [cyc, Equiv.swap_apply_of_ne_of_ne hm.2.1 hm.2.2, Equiv.swap_apply_of_ne_of_ne hm.1 hm.2.1]
        rw [this, hB.diag k m]
    have hsign1 : (((Equiv.Perm.sign cyc : ℤ)) : ZMod 5) = 1 := by
      simp [cyc, Equiv.Perm.sign_swap ha0.symm, Equiv.Perm.sign_swap hab]
    have hs1 : (∑ k : Fin 4, B k 0 a * B k a b * (B k 0 b)⁻¹) = 1 := by
      have hs := hB.sum_eq cyc
      simp_rw [hval1, Finset.sum_neg_distrib, hsign1] at hs
      exact neg_inj.mp hs
    let cycR : Equiv.Perm (Fin 5) := Equiv.swap 0 b * Equiv.swap b a
    have hval2 : ∀ k : Fin 4, (∏ m : Fin 5, B k m (cycR m)) = (B k 0 a * B k a b * (B k 0 b)⁻¹)⁻¹ := by
      intro k
      have hmem : ({0, a, b} : Finset (Fin 5)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.prod_subset hmem]
      · have h0_not : (0 : Fin 5) ∉ ({a, b} : Finset (Fin 5)) := by simp [ha0.symm, hb0.symm]
        rw [Finset.prod_insert h0_not, Finset.prod_pair hab]
        have hc0 : cycR 0 = b := by simp [cycR, Equiv.swap_apply_of_ne_of_ne hb0.symm ha0.symm]
        have hca : cycR a = 0 := by simp [cycR]
        have hcb : cycR b = a := by simp [cycR, Equiv.swap_apply_of_ne_of_ne ha0 hab]
        rw [hc0, hca, hcb, hinv_entry 0 a (by decide) ha ha0.symm k,
            hinv_entry a b ha hb hab k, mul_inv, mul_inv, inv_inv]
        ring
      · intro m _ hm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        have : cycR m = m := by
          simp [cycR, Equiv.swap_apply_of_ne_of_ne hm.2.2 hm.2.1, Equiv.swap_apply_of_ne_of_ne hm.1 hm.2.2]
        rw [this, hB.diag k m]
    have hsign2 : (((Equiv.Perm.sign cycR : ℤ)) : ZMod 5) = 1 := by
      simp [cycR, Equiv.Perm.sign_swap hb0.symm, Equiv.Perm.sign_swap hab.symm]
    have hs2 : (∑ k : Fin 4, (B k 0 a * B k a b * (B k 0 b)⁻¹)⁻¹) = 4 := by
      have hs := hB.sum_eq cycR
      simp_rw [hval2, hsign2] at hs
      rw [hs]; decide
    exact ⟨hs1, hs2⟩
  have hx_good : IsGoodNegOneVec x := by
    have h := h3cyc 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hnz : ∀ k, x k ≠ 0 := fun k =>
      mul_ne_zero (mul_ne_zero (hB.nonzero k 0 1) (hB.nonzero k 1 2)) (inv_ne_zero (hB.nonzero k 0 2))
    exact ⟨hnz, h.1, h.2⟩
  have hz_good : IsGoodNegOneVec z := by
    have h := h3cyc 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hnz : ∀ k, z k ≠ 0 := fun k =>
      mul_ne_zero (mul_ne_zero (hB.nonzero k 0 2) (hB.nonzero k 2 3)) (inv_ne_zero (hB.nonzero k 0 3))
    exact ⟨hnz, h.1, h.2⟩
  -- 4-cycle (0 1 2 3): 0 -> 1 -> 2 -> 3 -> 0, fixing 4
  let cycF : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
  have hxz : (∑ k : Fin 4, x k * z k) = 4 := by
    have hval : ∀ k : Fin 4, (∏ m : Fin 5, B k m (cycF m)) = -(x k * z k) := by
      intro k
      rw [Fin.prod_univ_five]
      have hc0 : cycF 0 = 1 := by decide
      have hc1 : cycF 1 = 2 := by decide
      have hc2 : cycF 2 = 3 := by decide
      have hc3 : cycF 3 = 0 := by decide
      have hc4 : cycF 4 = 4 := by decide
      rw [hc0, hc1, hc2, hc3, hc4, hB.diag k 4, mul_one,
          hinv_entry 0 3 (by decide) (by decide) (by decide) k]
      have h02 := hB.nonzero k 0 2
      dsimp only [x, z]
      calc
        B k 0 1 * B k 1 2 * B k 2 3 * -(B k 0 3)⁻¹
            = -(B k 0 1 * B k 1 2 * ((B k 0 2)⁻¹ * B k 0 2) * B k 2 3 * (B k 0 3)⁻¹) := by
              rw [inv_mul_cancel₀ h02]; ring
        _ = -(B k 0 1 * B k 1 2 * (B k 0 2)⁻¹ * (B k 0 2 * B k 2 3 * (B k 0 3)⁻¹)) := by ring
    have hsign : (((Equiv.Perm.sign cycF : ℤ)) : ZMod 5) = -1 := by decide
    have hs := hB.sum_eq cycF
    simp_rw [hval, Finset.sum_neg_distrib, hsign, neg_neg] at hs
    have hneg : -(4 : ZMod 5) = 1 := by decide
    exact neg_inj.mp (hs.trans hneg.symm)
  -- Reverse 4-cycle (0 3 2 1): 0 -> 3 -> 2 -> 1 -> 0, fixing 4
  let cycB : Equiv.Perm (Fin 5) := Equiv.swap 0 3 * Equiv.swap 3 2 * Equiv.swap 2 1
  have hxz_inv : (∑ k : Fin 4, (x k)⁻¹ * (z k)⁻¹) = 4 := by
    have hval : ∀ k : Fin 4, (∏ m : Fin 5, B k m (cycB m)) = -((x k)⁻¹ * (z k)⁻¹) := by
      intro k
      rw [Fin.prod_univ_five]
      have hc0 : cycB 0 = 3 := by decide
      have hc1 : cycB 1 = 0 := by decide
      have hc2 : cycB 2 = 1 := by decide
      have hc3 : cycB 3 = 2 := by decide
      have hc4 : cycB 4 = 4 := by decide
      rw [hc0, hc1, hc2, hc3, hc4, hB.diag k 4, mul_one,
          hinv_entry 0 1 (by decide) (by decide) (by decide) k,
          hinv_entry 1 2 (by decide) (by decide) (by decide) k,
          hinv_entry 2 3 (by decide) (by decide) (by decide) k]
      have h02 := hB.nonzero k 0 2
      dsimp only [x, z]
      simp only [mul_inv, inv_inv]
      calc
        B k 0 3 * -(B k 0 1)⁻¹ * -(B k 1 2)⁻¹ * -(B k 2 3)⁻¹
            = -(B k 0 3 * (B k 0 1)⁻¹ * (B k 1 2)⁻¹ * ((B k 0 2)⁻¹ * B k 0 2) * (B k 2 3)⁻¹) := by
              rw [inv_mul_cancel₀ h02]; ring
        _ = -(((B k 0 1)⁻¹ * (B k 1 2)⁻¹ * B k 0 2) * ((B k 0 2)⁻¹ * (B k 2 3)⁻¹ * B k 0 3)) := by ring
    have hsign : (((Equiv.Perm.sign cycB : ℤ)) : ZMod 5) = -1 := by decide
    have hs := hB.sum_eq cycB
    simp_rw [hval, Finset.sum_neg_distrib, hsign, neg_neg] at hs
    have hneg : -(4 : ZMod 5) = 1 := by decide
    exact neg_inj.mp (hs.trans hneg.symm)
  exact no_neg_one_S4_pair x z hx_good hz_good hxz hxz_inv

/-- Sharpness BREAK 1: outside `V` (allowing `v k = 1`), `e^⊥` DOES contain a nonzero
    isotropic vector over `ZMod 5`, namely `(1, 2, 3, 4)`. -/
theorem break_isotropic_outside_V :
    ∃ v : Fin 4 → ZMod 5, v ≠ 0 ∧ (∑ k : Fin 4, v k) = 0 ∧ (∑ k : Fin 4, v k * v k) = 0 := by
  refine ⟨![1, 2, 3, 4], ?_, ?_, ?_⟩ <;> decide

/-- Sharpness BREAK 2: over `ZMod 5`, the `S₃` `w = -1` condition `∑ x = 1, ∑ x⁻¹ = 4`
    DOES have full-support solutions (e.g. `(1, 3, 3, 4)`), showing the `w = -1`
    obstruction genuinely requires `S₄`. -/
theorem break_neg_one_S3_exists :
    ∃ x : Fin 4 → ZMod 5, (∀ k, x k ≠ 0) ∧
      (∑ k : Fin 4, x k) = 1 ∧ (∑ k : Fin 4, (x k)⁻¹) = 4 := by
  refine ⟨![1, 3, 3, 4], ?_, ?_, ?_⟩
  · decide
  · decide
  · simp only [zmod5_inv_eq_cube]; decide

end KBL.PermDetZMod5DiagObs
