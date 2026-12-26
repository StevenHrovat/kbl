import Mathlib

/-!
# Brick 2lx: SymZeroDiagRankOne — Flattening Rank Bound via Symmetric Zero-Diagonal Rank-1 Vanishing

- **Source & row map [P]:** hub `pnp` parent `75dad799459a`, row `e37522f10b13` (L2 t0 60p, `drafted`,
  cpr over F_2 of perm_4 >= 7; standalone pre-solve + PASS sidecar staged in `og-neon/ready/pnp/`).
- **DMP / PDL IM frame:**
  - SAY: Over any commutative ring without zero divisors (in particular `ZMod 2`), a symmetric
    zero-diagonal rank-1 matrix `(a, b) ↦ x a * y b` vanishes identically; applied to the
    `{0,1}` vs `{2,3}` flattening of `perm_4`, this proves `cpr_{F_2}(perm_4) ≥ 7`.
  - COUNT: 6 pairs `(a, b)` with `a < b` in `Fin 4` give a `6 × 6` identity submatrix `U * V = 1`,
    forcing `V * U = 1` and transferring zero-diagonal + symmetry of `M` to every rank-1 left factor.
  - BREAK: `break_nonzero_without_zero_diag` (symmetric rank-1 nonzero when diagonal is nonzero),
    `break_nonzero_rank2_symm_zero_diag` (symmetric zero-diagonal nonzero at rank 2).
- Created with AI assistance (pnp/2026-12-26-1201, Celestia).
-/

namespace SymZeroDiagRankOne

/-- Over any commutative ring without zero divisors, a symmetric zero-diagonal rank-1 matrix
`(a, b) ↦ x a * y b` is identically zero. -/
lemma rankOne_eq_zero_of_symm_zero_diag {α R : Type*} [CommRing R] [NoZeroDivisors R]
    (x y : α → R)
    (hdiag : ∀ a, x a * y a = 0)
    (hsymm : ∀ a b, x a * y b = x b * y a) :
    ∀ a b, x a * y b = 0 := by
  intro a b
  by_contra h
  have hx_a : x a ≠ 0 := fun hx => h (by simp [hx])
  have hy_b : y b ≠ 0 := fun hy => h (by simp [hy])
  have hba : x b * y a ≠ 0 := by rwa [← hsymm a b]
  have hy_a : y a ≠ 0 := fun hy => hba (by simp [hy])
  exact mul_ne_zero hx_a hy_a (hdiag a)

/-- The 6 ordered pairs `(a, b)` with `a < b` in `Fin 4`. -/
def pair6 : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (1, 2)
  | 4 => (1, 3)
  | 5 => (2, 3)

/-- The unique complementary pair in `Fin 4` for each of the 6 pairs. -/
def comp6 : Fin 6 → Fin 4 × Fin 4
  | 0 => (2, 3)
  | 1 => (1, 3)
  | 2 => (1, 2)
  | 3 => (0, 3)
  | 4 => (0, 2)
  | 5 => (0, 1)

/-- Build a map `Fin 4 → Fin 4` from a left pair `(a, b)` and a right pair `(c, d)`. -/
def mk4 (a b c d : Fin 4) : Fin 4 → Fin 4
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

lemma mk4_inj_diag (a c d : Fin 4) : ¬ Function.Injective (mk4 a a c d) := by
  intro h
  have : (0 : Fin 4) = 1 := h (by rfl)
  exact absurd this (by decide)

lemma mk4_comp_swap01 (a b c d : Fin 4) :
    mk4 b a c d = mk4 a b c d ∘ Equiv.swap (0 : Fin 4) 1 := by
  funext i
  fin_cases i <;> rfl

lemma mk4_inj_swap (a b c d : Fin 4) :
    Function.Injective (mk4 a b c d) ↔ Function.Injective (mk4 b a c d) :=
  ⟨fun h => by rw [mk4_comp_swap01]; exact h.comp (Equiv.swap (0 : Fin 4) 1).injective,
   fun h => by rw [mk4_comp_swap01]; exact h.comp (Equiv.swap (0 : Fin 4) 1).injective⟩

lemma mk4_pair6_comp6_inj (p q : Fin 6) :
    Function.Injective (mk4 (pair6 p).1 (pair6 p).2 (comp6 q).1 (comp6 q).2) ↔ p = q := by
  revert p q
  decide

/-- Hub row `e37522f10b13`: over `ZMod 2`, the column-product rank of `perm_4` is at least 7. -/
theorem perm4_cpr_f2_ge_7 :
    ¬ ∃ L : Fin 6 → Fin 4 → Fin 4 → ZMod 2,
      ∀ f : Fin 4 → Fin 4,
        (∑ r : Fin 6, ∏ i : Fin 4, L r i (f i)) = if Function.Injective f then 1 else 0 := by
  rintro ⟨L, hL⟩
  let u : Fin 6 → Fin 4 → Fin 4 → ZMod 2 := fun r a b => L r 0 a * L r 1 b
  let v : Fin 6 → Fin 4 → Fin 4 → ZMod 2 := fun r c d => L r 2 c * L r 3 d
  have hM : ∀ a b c d : Fin 4,
      (∑ r : Fin 6, u r a b * v r c d) =
        if Function.Injective (mk4 a b c d) then (1 : ZMod 2) else 0 := by
    intro a b c d
    have := hL (mk4 a b c d)
    simpa [u, v, mk4, Fin.prod_univ_four, mul_assoc] using this
  let U : Matrix (Fin 6) (Fin 6) (ZMod 2) := Matrix.of fun p r => u r (pair6 p).1 (pair6 p).2
  let V : Matrix (Fin 6) (Fin 6) (ZMod 2) := Matrix.of fun r q => v r (comp6 q).1 (comp6 q).2
  have hUV : U * V = 1 := by
    ext p q
    simp only [Matrix.mul_apply, Matrix.one_apply, U, V, Matrix.of_apply]
    rw [hM, if_congr (mk4_pair6_comp6_inj p q) rfl rfl]
  have hdet : U.det * V.det = 1 := by
    rw [← Matrix.det_mul, hUV, Matrix.det_one]
  have hU : IsUnit U.det := IsUnit.of_mul_eq_one V.det hdet
  have hVeq : V = U⁻¹ := by
    calc V = 1 * V := (Matrix.one_mul V).symm
      _ = (U⁻¹ * U) * V := by rw [Matrix.nonsing_inv_mul U hU]
      _ = U⁻¹ * (U * V) := Matrix.mul_assoc U⁻¹ U V
      _ = U⁻¹ * 1 := by rw [hUV]
      _ = U⁻¹ := Matrix.mul_one U⁻¹
  have hVU : V * U = 1 := by
    rw [hVeq, Matrix.nonsing_inv_mul U hU]
  have hrecover : ∀ (r : Fin 6) (a b : Fin 4),
      u r a b = ∑ q : Fin 6,
        (if Function.Injective (mk4 a b (comp6 q).1 (comp6 q).2) then (1 : ZMod 2) else 0) * U q r := by
    intro r a b
    calc u r a b
        = ∑ s : Fin 6, u s a b * (1 : Matrix (Fin 6) (Fin 6) (ZMod 2)) s r := by
            simp [Matrix.one_apply]
      _ = ∑ s : Fin 6, u s a b * (V * U) s r := by rw [hVU]
      _ = ∑ s : Fin 6, u s a b * ∑ q : Fin 6, V s q * U q r := by
            simp [Matrix.mul_apply]
      _ = ∑ q : Fin 6, (∑ s : Fin 6, u s a b * V s q) * U q r := by
            simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
            exact Finset.sum_comm
      _ = ∑ q : Fin 6,
            (if Function.Injective (mk4 a b (comp6 q).1 (comp6 q).2) then (1 : ZMod 2) else 0) * U q r := by
            congr 1; ext q
            simp only [V, Matrix.of_apply, hM]
  have hu_diag : ∀ (r : Fin 6) (a : Fin 4), u r a a = 0 := by
    intro r a
    rw [hrecover]
    apply Finset.sum_eq_zero
    intro q _
    simp [mk4_inj_diag]
  have hu_symm : ∀ (r : Fin 6) (a b : Fin 4), u r a b = u r b a := by
    intro r a b
    rw [hrecover r a b, hrecover r b a]
    congr 1; ext q
    rw [if_congr (mk4_inj_swap a b (comp6 q).1 (comp6 q).2) rfl rfl]
  have hu_zero : ∀ (r : Fin 6) (a b : Fin 4), u r a b = 0 :=
    fun r => rankOne_eq_zero_of_symm_zero_diag (L r 0) (L r 1) (hu_diag r) (hu_symm r)
  have h1 := hM 0 1 2 3
  have h0123 : Function.Injective (mk4 0 1 2 3) := by decide
  simp [hu_zero, h0123] at h1

/-- Break test 1: dropping zero-diagonal allows a symmetric nonzero rank-1 matrix over `ZMod 2`. -/
lemma break_nonzero_without_zero_diag :
    ∃ x y : Fin 2 → ZMod 2, (∀ a b, x a * y b = x b * y a) ∧ x 0 * y 0 ≠ 0 := by
  refine ⟨fun _ => 1, fun _ => 1, fun _ _ => rfl, by decide⟩

/-- Break test 2: dropping rank-1 (allowing rank 2) allows a symmetric zero-diagonal nonzero matrix over `ZMod 2`. -/
lemma break_nonzero_rank2_symm_zero_diag :
    ∃ M : Matrix (Fin 2) (Fin 2) (ZMod 2),
      (∀ a, M a a = 0) ∧ (∀ a b, M a b = M b a) ∧ M 0 1 ≠ 0 := by
  refine ⟨Matrix.of (fun a b => if a = b then 0 else 1), ?_, ?_, ?_⟩
  · intro a; simp
  · intro a b; fin_cases a <;> fin_cases b <;> decide
  · decide

end SymZeroDiagRankOne
