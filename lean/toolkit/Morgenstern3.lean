import Mathlib

/-!
# Morgenstern q = 3 auxiliary case: the scalar turn inside the generated monoid

Bricks read from the pnp hub's D2-9 family ("Morgenstern (1991), TR 91-11 Thm 4.13 (16), auxiliary
q=3 case", owner library-3). Every row of the family fixes `A = !![1,1-x;1,1]`,
`B = !![1,-1-x;x,1]` over a field of characteristic 3 with `x ^ 2 = -1`, and several compare
matrices up to a nonzero scalar (`O N = {t • N | t ≠ 0}`). Row that needed all of them:
17b6fc539146 (handed in by council run-1021, og check PASS 10:28 CET 2026-12-12); its statement is
proved at the end as `row_17b6fc539146`.

DMP reading [I] (rotation lens, kbl docs/LEARNINGS.md 2026-12-11: a step is a size and a turn):
`x - 1` is a turn of order 8 that walks all of `Kˣ` when `|K| = 9`, and `A ^ 5` is that turn as a
matrix, so every scaling of a member of the monoid stays in the monoid. Created with AI assistance.
-/

namespace KBL.Morgenstern3

variable {K : Type} [Field K]

/-- `det A = x`. -/
theorem det_A (x : K) : (!![1, 1 - x; 1, 1] : Matrix (Fin 2) (Fin 2) K).det = x := by
  rw [Matrix.det_fin_two_of]; ring

/-- `det B = x` when `x ^ 2 = -1`. -/
theorem det_B (x : K) (hx : x ^ 2 = -1) :
    (!![1, -1 - x; x, 1] : Matrix (Fin 2) (Fin 2) K).det = x := by
  rw [Matrix.det_fin_two_of]; linear_combination hx

/-- In characteristic 3 with `x ^ 2 = -1`: `A ^ 5 = (x - 1) • 1`. -/
theorem A_pow_five [CharP K 3] (x : K) (hx : x ^ 2 = -1) :
    (!![1, 1 - x; 1, 1] : Matrix (Fin 2) (Fin 2) K) ^ 5 = (x - 1) • (1 : Matrix (Fin 2) (Fin 2) K) := by
  have h3 : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination 5 * hx + (4 - 7 * x) * h3
  · linear_combination (13 - x) * hx + (1 - 9 * x) * h3
  · linear_combination hx + (5 - 4 * x) * h3
  · linear_combination 5 * hx + (4 - 7 * x) * h3

/-- With 9 elements, characteristic 3 and `x ^ 2 = -1`, every nonzero element is a power of `x - 1`
(the turn has order 8 = |Kˣ|). -/
theorem turn_generates [CharP K 3] [Fintype K] (x : K) (hx : x ^ 2 = -1)
    (hcard : Fintype.card K = 9) : ∀ t : K, t ≠ 0 → ∃ k : ℕ, (x - 1) ^ k = t := by
  classical
  have h3 : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
  have hc0 : x - 1 ≠ 0 := by
    intro h
    have hx1 : x = 1 := by linear_combination h
    rw [hx1] at hx
    have h2 : (2 : K) = 0 := by linear_combination hx
    exact one_ne_zero (by linear_combination h3 - h2 : (1 : K) = 0)
  have hc2 : (x - 1) ^ 2 = x := by linear_combination hx - x * h3
  set u : Kˣ := Units.mk0 (x - 1) hc0 with hu
  have hu8 : orderOf u = 2 ^ (2 + 1) := by
    apply orderOf_eq_prime_pow
    · intro h
      have h' : ((u ^ 2 ^ 2 : Kˣ) : K) = 1 := by rw [h]; rfl
      simp only [Units.val_pow_eq_pow_val, hu, Units.val_mk0] at h'
      have h4 : (x - 1) ^ 4 = -1 := by
        calc (x - 1) ^ 4 = ((x - 1) ^ 2) ^ 2 := by ring
          _ = -1 := by rw [hc2, hx]
      rw [show (2 : ℕ) ^ 2 = 4 by norm_num, h4] at h'
      have h2 : (2 : K) = 0 := by linear_combination -h'
      exact one_ne_zero (by linear_combination h3 - h2 : (1 : K) = 0)
    · apply Units.ext
      simp only [Units.val_pow_eq_pow_val, hu, Units.val_mk0, Units.val_one]
      calc (x - 1) ^ 2 ^ (2 + 1) = (((x - 1) ^ 2) ^ 2) ^ 2 := by ring
        _ = 1 := by rw [hc2, hx]; ring
  have hcardU : Fintype.card Kˣ = 8 := by rw [Fintype.card_units, hcard]
  intro t ht
  have hz : Subgroup.zpowers u = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, Nat.card_eq_fintype_card, hcardU, hu8]; norm_num
  have hv : Units.mk0 t ht ∈ Subgroup.zpowers u := by rw [hz]; exact Subgroup.mem_top _
  obtain ⟨k, hk⟩ := (mem_powers_iff_mem_zpowers).2 hv
  exact ⟨k, by simpa [hu] using congrArg (fun w : Kˣ => (w : K)) hk⟩

/-- At most one nonzero scaling of `N` has a normalized first column
(`M 0 0 = 1`, or `M 0 0 = 0` and `M 1 0 = 1`). -/
theorem normal_scalar_unique (N : Matrix (Fin 2) (Fin 2) K) (s s' : K)
    (hn : (s • N) 0 0 = 1 ∨ ((s • N) 0 0 = 0 ∧ (s • N) 1 0 = 1))
    (hn' : (s' • N) 0 0 = 1 ∨ ((s' • N) 0 0 = 0 ∧ (s' • N) 1 0 = 1)) : s = s' := by
  simp only [Matrix.smul_apply, smul_eq_mul] at hn hn'
  by_cases h : N 0 0 = 0
  · rw [h, mul_zero] at hn hn'
    rcases hn with hn | ⟨-, hn⟩
    · exact absurd hn zero_ne_one
    rcases hn' with hn' | ⟨-, hn'⟩
    · exact absurd hn' zero_ne_one
    have h10 : N 1 0 ≠ 0 := by rintro h0; rw [h0, mul_zero] at hn; exact zero_ne_one hn
    exact mul_right_cancel₀ h10 (hn.trans hn'.symm)
  · have key : ∀ r : K, (r * N 0 0 = 1 ∨ (r * N 0 0 = 0 ∧ r * N 1 0 = 1)) → r * N 0 0 = 1 := by
      intro r hr
      rcases hr with hr | ⟨hr, hr1⟩
      · exact hr
      · rcases mul_eq_zero.1 hr with hr0 | hr0
        · rw [hr0, zero_mul] at hr1; exact absurd hr1 zero_ne_one
        · exact absurd hr0 h
    exact mul_right_cancel₀ h ((key s hn).trans (key s' hn').symm)

/-- pnp row 17b6fc539146, statement copied unchanged. -/
theorem row_17b6fc539146 : ∀ {K : Type} [Field K] [CharP K 3] [Fintype K] (x : K), let A : Matrix (Fin 2) (Fin 2) K := !![1,1-x;1,1]; let B : Matrix (Fin 2) (Fin 2) K := !![1,-1-x;x,1]; let G := Submonoid.closure ({A,B} : Set (Matrix (Fin 2) (Fin 2) K)); x^2 = -1 → Fintype.card K = 9 → ∀ (N : Matrix (Fin 2) (Fin 2) K), N ∈ G →  ∃! M : Matrix (Fin 2) (Fin 2) K, M ∈ G ∧ (M 0 0 = 1 ∨ (M 0 0 = 0 ∧ M 1 0 = 1)) ∧ ∃ t : K, t ≠ 0 ∧ M = t • N := by
  intro K _ _ _ x A B G hx hcard N hN
  classical
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact one_ne_zero (by linear_combination hx : (1 : K) = 0)
  have hdet : ∀ M ∈ G, M.det ≠ 0 := by
    intro M hM
    induction hM using Submonoid.closure_induction with
    | mem y hy =>
      rcases hy with rfl | rfl
      · rw [det_A]; exact hx0
      · rw [det_B x hx]; exact hx0
    | one => simp
    | mul y z _ _ hy hz => rw [Matrix.det_mul]; exact mul_ne_zero hy hz
  have hcol : N 0 0 ≠ 0 ∨ N 1 0 ≠ 0 := by
    by_contra h
    push Not at h
    apply hdet N hN
    rw [Matrix.det_fin_two, h.1, h.2]; ring
  set t0 : K := if N 0 0 ≠ 0 then (N 0 0)⁻¹ else (N 1 0)⁻¹ with ht0def
  have ht0 : t0 ≠ 0 := by
    rw [ht0def]; split_ifs with h
    · exact inv_ne_zero h
    · exact inv_ne_zero (hcol.resolve_left h)
  have hnorm : (t0 • N) 0 0 = 1 ∨ ((t0 • N) 0 0 = 0 ∧ (t0 • N) 1 0 = 1) := by
    simp only [Matrix.smul_apply, smul_eq_mul, ht0def]
    by_cases h : N 0 0 = 0
    · right; simp [h, hcol.resolve_left (by simpa using h)]
    · left; simp [h]
  obtain ⟨k, hk⟩ := turn_generates x hx hcard t0 ht0
  have hAmem : A ∈ G := Submonoid.subset_closure (Set.mem_insert A {B})
  have hM : A ^ (5 * k) * N = t0 • N := by
    rw [pow_mul, A_pow_five x hx, smul_pow, one_pow, smul_mul_assoc, one_mul, hk]
  refine ⟨A ^ (5 * k) * N, ⟨G.mul_mem (G.pow_mem hAmem _) hN, hM ▸ hnorm, t0, ht0, hM⟩, ?_⟩
  rintro M' ⟨-, hn', s, hs, rfl⟩
  rw [hM, normal_scalar_unique N s t0 hn' hnorm]

end KBL.Morgenstern3

#print axioms KBL.Morgenstern3.row_17b6fc539146
