import Mathlib

/-!
# Mixed-split exact floor `q + 1 ≤ r + s` for `q ≥ 3` and `r = s` piece `71562d8a2883`

Extends bricks `2ir` (`MixedSplitSwap.lean`), `2iu` (`OverlapFloorRank.lean`), and
`2iv` (`MixedSplitKernel.lean`) toward pnp row `77c43bae8a7f` and its certified-cut
piece 1 of 2 (`71562d8a2883`, `r = s → 6 ≤ r + s` at `q = 4`, L2 t0 r1 30p, defs none).

## Main results (namespace `MixedSplitExactFloor`)
- `split_contract`: bilinear matrix-vector contraction of `IsSplit q r s A B C D` with
  `u, v : Fin q → ℚ`.
- `ker_cEval_le_range_aSpanMap`: for `u ≠ 0`, `ker (cEval C u) ≤ range (aSpanMap A u)`.
- `q_le_r_add_s`: for `0 < q`, `IsSplit q r s A B C D → q ≤ r + s`.
- `not_split_of_r_add_s_eq_q`: no mixed split exists with `r + s = q` and `2 ≤ r`
  (equality forces `aSpanMap A u` injective and `A k *ᵥ u ∈ ker (cEval C u)` for all `u ≠ 0`,
  which yields `(B 0)ᵀ * A 0 = 1` and `(B 1)ᵀ * A 0 = 0`, forcing `(B 1)ᵀ = 0`, contradicting
  `((B 1)ᵀ *ᵥ (A 1 *ᵥ e₀)) 0 = 1`).
- `q_add_one_le_r_add_s`: for every `3 ≤ q`, `IsSplit q r s A B C D → q + 1 ≤ r + s`
  (combining `q_le_r_add_s`, `not_split_of_r_add_s_eq_q`, and cyclic swap symmetry).
- `row7156_r_eq_s`: exact statement of certified-cut piece `71562d8a2883` (`r = s → 6 ≤ r + s`
  at `q = 4`), proved directly from `q_add_one_le_r_add_s`.

Created with AI assistance.
-/

namespace MixedSplitExactFloor

open Matrix

/-- Mixed-split identity for the four-position doubled-word indicator on `Fin q` over `ℚ`. -/
def IsSplit (q r s : ℕ)
    (A B : Fin r → Fin q → Fin q → ℚ)
    (C D : Fin s → Fin q → Fin q → ℚ) : Prop :=
  ∀ a b c d : Fin q,
    (∑ i, A i a b * B i c d) + (∑ j, C j b c * D j a d) =
      if a = c ∧ b = d then (1 : ℚ) else 0

/-- Cyclic-shift symmetry swapping `(r, A, B)` with `(s, Dᵀ, C)` in `IsSplit`. -/
theorem swap_split {q r s : ℕ}
    (A B : Fin r → Fin q → Fin q → ℚ)
    (C D : Fin s → Fin q → Fin q → ℚ)
    (h : IsSplit q r s A B C D) :
    IsSplit q s r (fun j x y => D j y x) C A (fun i x y => B i y x) := by
  intro a b c d
  have e := h b c d a
  have h1 : (∑ j, D j b a * C j c d) = ∑ j, C j c d * D j b a :=
    Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hiff : (b = d ∧ c = a) ↔ (a = c ∧ b = d) :=
    ⟨fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩⟩
  simp only [hiff] at e
  rw [h1, add_comm, e]

/-- Matrix-vector contraction of `IsSplit q r s A B C D` with `u, v : Fin q → ℚ`. -/
lemma split_contract {q r s : ℕ}
    (A B : Fin r → Matrix (Fin q) (Fin q) ℚ)
    (C D : Fin s → Matrix (Fin q) (Fin q) ℚ)
    (h : IsSplit q r s A B C D)
    (u v : Fin q → ℚ) (a d : Fin q) :
    (∑ i, (A i *ᵥ u) a * ((B i)ᵀ *ᵥ v) d) +
      (∑ j, (u ⬝ᵥ (C j *ᵥ v)) * D j a d) = v a * u d := by
  have hsum :
      ∑ b : Fin q, ∑ c : Fin q,
        ((∑ i, A i a b * B i c d) + (∑ j, C j b c * D j a d)) * (u b * v c) =
      ∑ b : Fin q, ∑ c : Fin q,
        (if a = c ∧ b = d then (1 : ℚ) else 0) * (u b * v c) := by
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    rw [h a b c d]
  have hrhs :
      ∑ b : Fin q, ∑ c : Fin q,
        (if a = c ∧ b = d then (1 : ℚ) else 0) * (u b * v c) = v a * u d := by
    simp [ite_and, eq_comm, mul_comm]
  rw [hrhs] at hsum
  rw [← hsum]
  simp_rw [add_mul, Finset.sum_add_distrib]
  congr 1
  · simp_rw [Finset.sum_mul]
    calc
      ∑ i : Fin r, (A i *ᵥ u) a * ((B i)ᵀ *ᵥ v) d
        = ∑ i : Fin r, (∑ b : Fin q, A i a b * u b) * (∑ c : Fin q, B i c d * v c) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [Matrix.mulVec, dotProduct]
      _ = ∑ i : Fin r, ∑ b : Fin q, ∑ c : Fin q, A i a b * B i c d * (u b * v c) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            ring
      _ = ∑ b : Fin q, ∑ i : Fin r, ∑ c : Fin q, A i a b * B i c d * (u b * v c) := by
            rw [Finset.sum_comm]
      _ = ∑ b : Fin q, ∑ c : Fin q, ∑ i : Fin r, A i a b * B i c d * (u b * v c) := by
            refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
  · simp_rw [Finset.sum_mul]
    calc
      ∑ j : Fin s, (u ⬝ᵥ (C j *ᵥ v)) * D j a d
        = ∑ j : Fin s, ∑ b : Fin q, ∑ c : Fin q, C j b c * D j a d * (u b * v c) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [dotProduct, Matrix.mulVec]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun c _ => ?_
            ring
      _ = ∑ b : Fin q, ∑ j : Fin s, ∑ c : Fin q, C j b c * D j a d * (u b * v c) := by
            rw [Finset.sum_comm]
      _ = ∑ b : Fin q, ∑ c : Fin q, ∑ j : Fin s, C j b c * D j a d * (u b * v c) := by
            refine Finset.sum_congr rfl fun b _ => Finset.sum_comm

/-- Evaluation map `v ↦ (j ↦ u ⬝ᵥ (C j *ᵥ v))`. -/
def cEval {q s : ℕ} (C : Fin s → Matrix (Fin q) (Fin q) ℚ) (u : Fin q → ℚ) :
    (Fin q → ℚ) →ₗ[ℚ] (Fin s → ℚ) where
  toFun v j := u ⬝ᵥ (C j *ᵥ v)
  map_add' v₁ v₂ := by
    ext j
    simp [Matrix.mulVec_add, dotProduct_add]
  map_smul' t v := by
    ext j
    simp [Matrix.mulVec_smul, dotProduct_smul]

/-- Span map `w ↦ ∑ i, w i • (A i *ᵥ u)`. -/
def aSpanMap {q r : ℕ} (A : Fin r → Matrix (Fin q) (Fin q) ℚ) (u : Fin q → ℚ) :
    (Fin r → ℚ) →ₗ[ℚ] (Fin q → ℚ) where
  toFun w := ∑ i : Fin r, w i • (A i *ᵥ u)
  map_add' w₁ w₂ := by
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' t w := by
    simp [mul_smul, Finset.smul_sum]

/-- For `u ≠ 0`, `ker (cEval C u) ≤ range (aSpanMap A u)`. -/
lemma ker_cEval_le_range_aSpanMap {q r s : ℕ}
    (A B : Fin r → Matrix (Fin q) (Fin q) ℚ)
    (C D : Fin s → Matrix (Fin q) (Fin q) ℚ)
    (h : IsSplit q r s A B C D)
    (u : Fin q → ℚ) (hu : u ≠ 0) :
    LinearMap.ker (cEval C u) ≤ LinearMap.range (aSpanMap A u) := by
  obtain ⟨d, hd⟩ : ∃ d : Fin q, u d ≠ 0 := Function.ne_iff.mp hu
  intro v hv
  rw [LinearMap.mem_ker] at hv
  refine ⟨fun i => ((B i)ᵀ *ᵥ v) d * (u d)⁻¹, ?_⟩
  ext a
  have hc := split_contract A B C D h u v a d
  have hzero : ∑ j : Fin s, (u ⬝ᵥ (C j *ᵥ v)) * D j a d = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : cEval C u v j = 0 := congrFun hv j
    simp [cEval] at hj
    simp [hj]
  rw [hzero, add_zero] at hc
  simp only [aSpanMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  calc
    ∑ i : Fin r, ((B i)ᵀ *ᵥ v) d * (u d)⁻¹ * (A i *ᵥ u) a
      = (∑ i : Fin r, (A i *ᵥ u) a * ((B i)ᵀ *ᵥ v) d) * (u d)⁻¹ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
    _ = (v a * u d) * (u d)⁻¹ := by rw [hc]
    _ = v a := by field_simp [hd]

/-- Dimension bound `q ≤ r + s` for any mixed split with `0 < q`. -/
theorem q_le_r_add_s {q r s : ℕ} (hq : 0 < q)
    (A B : Fin r → Matrix (Fin q) (Fin q) ℚ)
    (C D : Fin s → Matrix (Fin q) (Fin q) ℚ)
    (h : IsSplit q r s A B C D) :
    q ≤ r + s := by
  let u : Fin q → ℚ := Pi.single ⟨0, hq⟩ 1
  have hu : u ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨0, hq⟩
    simp [u] at this
  have hle := Submodule.finrank_mono (ker_cEval_le_range_aSpanMap A B C D h u hu)
  have hrk := LinearMap.finrank_range_add_finrank_ker (cEval C u)
  have hrangeC : Module.finrank ℚ (LinearMap.range (cEval C u)) ≤ s := by
    have := Submodule.finrank_le (LinearMap.range (cEval C u))
    simpa [Module.finrank_pi] using this
  have hrangeA : Module.finrank ℚ (LinearMap.range (aSpanMap A u)) ≤ r := by
    have := LinearMap.finrank_range_le (aSpanMap A u)
    simpa [Module.finrank_pi] using this
  have hdom : Module.finrank ℚ (Fin q → ℚ) = q := by simp
  omega

/-- No mixed split exists with `r + s = q` and `2 ≤ r`. -/
theorem not_split_of_r_add_s_eq_q {q r s : ℕ} (hr : 2 ≤ r) (hsum : r + s = q)
    (A B : Fin r → Matrix (Fin q) (Fin q) ℚ)
    (C D : Fin s → Matrix (Fin q) (Fin q) ℚ)
    (h : IsSplit q r s A B C D) :
    False := by
  have hq : 0 < q := by omega
  have hstep : ∀ u : Fin q → ℚ, u ≠ 0 →
      Function.Injective (aSpanMap A u) ∧
      ∀ i : Fin r, A i *ᵥ u ∈ LinearMap.ker (cEval C u) := by
    intro u hu
    have hsub := ker_cEval_le_range_aSpanMap A B C D h u hu
    have hle := Submodule.finrank_mono hsub
    have hrk := LinearMap.finrank_range_add_finrank_ker (cEval C u)
    have hrangeC : Module.finrank ℚ (LinearMap.range (cEval C u)) ≤ s := by
      have := Submodule.finrank_le (LinearMap.range (cEval C u))
      simpa [Module.finrank_pi] using this
    have hrangeA : Module.finrank ℚ (LinearMap.range (aSpanMap A u)) ≤ r := by
      have := LinearMap.finrank_range_le (aSpanMap A u)
      simpa [Module.finrank_pi] using this
    have hdom : Module.finrank ℚ (Fin q → ℚ) = q := by simp
    have hker_eq : Module.finrank ℚ (LinearMap.ker (cEval C u)) = r := by omega
    have hrng_eq : Module.finrank ℚ (LinearMap.range (aSpanMap A u)) = r := by omega
    have heq : LinearMap.ker (cEval C u) = LinearMap.range (aSpanMap A u) :=
      Submodule.eq_of_le_of_finrank_eq hsub (by omega)
    have hinj : Function.Injective (aSpanMap A u) := by
      rw [← LinearMap.ker_eq_bot]
      have hrkA := LinearMap.finrank_range_add_finrank_ker (aSpanMap A u)
      have hdomA : Module.finrank ℚ (Fin r → ℚ) = r := by simp
      have hkerA : Module.finrank ℚ (LinearMap.ker (aSpanMap A u)) = 0 := by omega
      exact Submodule.finrank_eq_zero.mp hkerA
    refine ⟨hinj, fun i => ?_⟩
    rw [heq]
    refine ⟨Pi.single i 1, ?_⟩
    simp [aSpanMap]
  let i0 : Fin r := ⟨0, by omega⟩
  let i1 : Fin r := ⟨1, by omega⟩
  have hi01 : i1 ≠ i0 := by
    intro heq
    have := congrArg Fin.val heq
    simp [i0, i1] at this
  have hcoeff : ∀ (k : Fin r) (u : Fin q → ℚ) (d : Fin q),
      ∀ i : Fin r, ((B i)ᵀ *ᵥ (A k *ᵥ u)) d = if i = k then u d else 0 := by
    intro k u d i
    by_cases hu : u = 0
    · subst hu; simp
    · obtain ⟨hinj, hmem⟩ := hstep u hu
      have hkv := hmem k
      rw [LinearMap.mem_ker] at hkv
      have hvec : aSpanMap A u (fun i => ((B i)ᵀ *ᵥ (A k *ᵥ u)) d) =
          aSpanMap A u (Pi.single k (u d)) := by
        ext a
        have hc := split_contract A B C D h u (A k *ᵥ u) a d
        have hzero : ∑ j : Fin s, (u ⬝ᵥ (C j *ᵥ (A k *ᵥ u))) * D j a d = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have hj : cEval C u (A k *ᵥ u) j = 0 := congrFun hkv j
          simp [cEval] at hj
          simp [hj]
        rw [hzero, add_zero] at hc
        simp only [aSpanMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Pi.single_apply, ite_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        calc
          ∑ i : Fin r, ((B i)ᵀ *ᵥ (A k *ᵥ u)) d * (A i *ᵥ u) a
            = ∑ i : Fin r, (A i *ᵥ u) a * ((B i)ᵀ *ᵥ (A k *ᵥ u)) d :=
                Finset.sum_congr rfl fun i _ => mul_comm _ _
          _ = (A k *ᵥ u) a * u d := hc
          _ = u d * (A k *ᵥ u) a := mul_comm _ _
      have hfun := hinj hvec
      have hi := congrFun hfun i
      simpa [Pi.single_apply] using hi
  have hB0A0 : (B i0)ᵀ * A i0 = 1 := by
    ext d c
    have := hcoeff i0 (Pi.single c 1) d i0
    rw [Matrix.mulVec_mulVec] at this
    simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using this
  have hB1A0 : (B i1)ᵀ * A i0 = 0 := by
    ext d c
    have := hcoeff i0 (Pi.single c 1) d i1
    rw [Matrix.mulVec_mulVec] at this
    simpa [hi01, Matrix.mulVec_single] using this
  have hA0B0 : A i0 * (B i0)ᵀ = 1 := mul_eq_one_comm.mp hB0A0
  have hB1_zero : (B i1)ᵀ = 0 := by
    calc
      (B i1)ᵀ = (B i1)ᵀ * 1 := (Matrix.mul_one _).symm
      _ = (B i1)ᵀ * (A i0 * (B i0)ᵀ) := by rw [← hA0B0]
      _ = ((B i1)ᵀ * A i0) * (B i0)ᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = 0 * (B i0)ᵀ := by rw [hB1A0]
      _ = 0 := Matrix.zero_mul _
  have h1 := hcoeff i1 (Pi.single ⟨0, hq⟩ 1) ⟨0, hq⟩ i1
  simp [hB1_zero] at h1

/-- Strict floor `q + 1 ≤ r + s` for every `q ≥ 3` over `ℚ`. -/
theorem q_add_one_le_r_add_s {q r s : ℕ} (hq : 3 ≤ q)
    (A B : Fin r → Fin q → Fin q → ℚ)
    (C D : Fin s → Fin q → Fin q → ℚ)
    (h : IsSplit q r s A B C D) :
    q + 1 ≤ r + s := by
  have hge := q_le_r_add_s (by omega : 0 < q) A B C D h
  by_contra hlt
  have heq : r + s = q := by omega
  by_cases hr : 2 ≤ r
  · exact not_split_of_r_add_s_eq_q hr heq A B C D h
  · exact not_split_of_r_add_s_eq_q (by omega : 2 ≤ s) (by omega : s + r = q)
      (fun j x y => D j y x) C A (fun i x y => B i y x)
      (swap_split A B C D h)

/-- Certified-cut piece 1 of 2 (`71562d8a2883`) of pnp row `77c43bae8a7f`: `r = s → 6 ≤ r + s`. -/
theorem row7156_r_eq_s :
    ∀ (r s : ℕ) (A B : Fin r → Fin 4 → Fin 4 → ℚ) (C D : Fin s → Fin 4 → Fin 4 → ℚ),
      (∀ a b c d : Fin 4,
        (∑ i, A i a b * B i c d) + (∑ j, C j b c * D j a d) =
          if a = c ∧ b = d then (1 : ℚ) else 0) →
      r = s → 6 ≤ r + s := by
  intro r s A B C D h hrs
  have h5 := q_add_one_le_r_add_s (by decide : 3 ≤ 4) A B C D h
  omega

end MixedSplitExactFloor

#print axioms MixedSplitExactFloor.q_add_one_le_r_add_s
#print axioms MixedSplitExactFloor.row7156_r_eq_s
