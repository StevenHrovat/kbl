import Mathlib

/-!
# Depth-3 Sigma-Pi-Sigma partial-derivative dimension bound (`b8c8e4980ce5`)

Over any field `K`, the `K`-span of all `k`-th order partial derivatives of a sum of `s` products
of `d` affine linear forms in `n` variables has dimension at most `s * Nat.choose d k`.

## DMP / PDL IM Frame (verbose)
- **Brick:** Sub-product Leibniz grading (`SigmaPiSigmaDerivSpan`, self-contained over Mathlib `MvPolynomial.pderiv` and `Module.finrank`; no hub rest import needed).
- **Quoted source:** `og --hub pnp show b8c8e4980ce5` (2026-12-17, council `pnp/2026-12-17-2301`, `run-2259-1217`):
  "Depth-3 Sigma-Pi-Sigma partial-derivative dimension bound: prove that over any field K, the K-span of all k-th order partial derivatives of a sum of s products of d affine linear forms has dimension at most s * C(d, k)."
- **COUNT:**
  - `s : ℕ` top-level sum gates (`j : Fin s`).
  - `d : ℕ` affine linear factors per product gate (`i : Fin d`), giving `C(d, d - k) = C(d, k)` sub-products of size `d - k` per product gate when `k ≤ d`, and `0` when `k > d`.
  - `k : ℕ` partial differentiation steps (`v : Fin k → Fin n`).
  - Total generator count for the grading submodule `W k`: at most `s * Nat.choose d k`.
- **WHY-LINKS:**
  1. `pderiv_affine`: each affine linear form `L j i = C (c j i) + ∑ t, C (a j i t) * X t` has `pderiv idx (L j i) = C (a j i idx)` (a scalar in `K`).
  2. `pderiv_subprod`: by the Leibniz rule on `Finset.prod` (`Finset.induction`), `pderiv idx (∏ i ∈ S, L j i) = ∑ i ∈ S, a j i idx • (∏ i' ∈ S.erase i, L j i')`.
  3. `pderiv_mem_W`: since `pderiv idx` is `K`-linear (`map_add`, `Derivation.map_smul`) and each `S.erase i` satisfies `(S.erase i).card + (m + 1) = S.card + m = d`, `pderiv idx` maps `W m` into `W (m + 1)`.
  4. `foldr_pderiv_mem_W`: induction on `l : List (Fin n)` sends `P ∈ W 0` to `foldr pderiv P l ∈ W l.length`.
  5. `finrank_W_le`: for `k > d`, `W k = ⊥` so `finrank = 0 = s * Nat.choose d k`; for `k ≤ d`, `W k` is spanned by the image of `Finset.univ ×ˢ Finset.univ.powersetCard (d - k)`, whose cardinality is `s * Nat.choose d (d - k) = s * Nat.choose d k`.
  6. `Submodule.finrank_mono` closes the bound on the span of `k`-th partial derivatives.
- **TICKS:** `k` differentiation ticks (`m = 0, 1, ..., k`), dropping sub-product cardinality by 1 per tick.
- **BREAK:**
  - *Doubt 1 (`k > d`):* Does `Nat.choose d (d - k)` fail when `k > d`? Tested: yes, `d - k = 0` in `ℕ`, so `Nat.choose d 0 = 1 ≠ 0 = Nat.choose d k`. Handled by defining `W m` with the condition `S.card + m = d` (empty when `m > d`) and splitting `k ≤ d` vs `d < k` in `finrank_W_le`. (Hit and guarded.)
  - *Doubt 2 (`char K > 0`):* Does the proof divide by `k!` or use characteristic 0? Tested: no; `pderiv` and Leibniz hold over every commutative ring, and `finrank_span_le_card` holds over every `Field K`. (Miss — works over any field `K`.)
  - *Doubt 3 (finite dimensionality for `Submodule.finrank_mono`):* `Submodule.finrank_mono` requires `[FiniteDimensional K W]`. Handled by proving `FiniteDimensional K (W k)` from its finite generating set (`FiniteDimensional.span_of_finite`). (Hit and guarded.)
- **GG parts & relations:** SAY = the hub statement of `b8c8e4980ce5`; COUNT = `W k` generator count `≤ s * C(d, k)`; ANSWER = formal Lean proof below with no `sorry` and standard axioms only.
-/

namespace SigmaPiSigmaDerivSpan

open MvPolynomial

private lemma pderiv_affine {K : Type} [Field K] {n : ℕ}
    (c0 : K) (a0 : Fin n → K) (idx : Fin n) :
    MvPolynomial.pderiv idx
      (MvPolynomial.C c0 + ∑ t : Fin n, MvPolynomial.C (a0 t) * MvPolynomial.X t) =
    MvPolynomial.C (a0 idx) := by
  rw [map_add, pderiv_C, zero_add, map_sum]
  rw [Finset.sum_eq_single idx]
  · simp [Derivation.leibniz]
  · intro t _ ht
    simp [Derivation.leibniz, ht]
  · intro h
    exact absurd (Finset.mem_univ idx) h

private lemma pderiv_prod_affine {K : Type} [Field K] {n d : ℕ}
    (c0 : Fin d → K) (a0 : Fin d → Fin n → K) (idx : Fin n) (S : Finset (Fin d)) :
    MvPolynomial.pderiv idx
      (∏ i ∈ S, (MvPolynomial.C (c0 i) + ∑ t : Fin n, MvPolynomial.C (a0 i t) * MvPolynomial.X t)) =
    ∑ i ∈ S, a0 i idx •
      (∏ i' ∈ S.erase i, (MvPolynomial.C (c0 i') + ∑ t : Fin n, MvPolynomial.C (a0 i' t) * MvPolynomial.X t)) := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp
  | @insert x S hx ih =>
    rw [Finset.prod_insert hx, Derivation.leibniz, ih, pderiv_affine, add_comm]
    rw [Finset.sum_insert hx]
    congr 1
    · rw [Finset.erase_insert hx, smul_eq_mul, mul_comm, MvPolynomial.C_mul']
    · rw [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hix : i ≠ x := fun h => hx (h ▸ hi)
      have hx_not_mem : x ∉ S.erase i := fun hx' => hx (Finset.mem_of_mem_erase hx')
      rw [Finset.erase_insert_of_ne hix.symm, Finset.prod_insert hx_not_mem, mul_smul_comm]

theorem b8c8e4980ce5 :
    ∀ (K : Type) [Field K] (n d k s : ℕ) (c : Fin s → Fin d → K) (a : Fin s → Fin d → Fin n → K),
      let P : MvPolynomial (Fin n) K :=
        ∑ j : Fin s, ∏ i : Fin d, (MvPolynomial.C (c j i) + ∑ t : Fin n, MvPolynomial.C (a j i t) * MvPolynomial.X t);
      Module.finrank K (Submodule.span K (Set.range (fun v : Fin k → Fin n =>
        List.foldr (fun idx q => MvPolynomial.pderiv idx q) P (List.ofFn v)))) ≤ s * Nat.choose d k := by
  classical
  intro K _ n d k s c a
  dsimp only
  let L : Fin s → Fin d → MvPolynomial (Fin n) K := fun j i =>
    MvPolynomial.C (c j i) + ∑ t : Fin n, MvPolynomial.C (a j i t) * MvPolynomial.X t
  let Q : Fin s → Finset (Fin d) → MvPolynomial (Fin n) K := fun j S => ∏ i ∈ S, L j i
  let P : MvPolynomial (Fin n) K := ∑ j : Fin s, Q j Finset.univ
  let genSet : ℕ → Set (MvPolynomial (Fin n) K) := fun m =>
    { q | ∃ (j : Fin s) (S : Finset (Fin d)), S.card + m = d ∧ q = Q j S }
  let W : ℕ → Submodule K (MvPolynomial (Fin n) K) := fun m => Submodule.span K (genSet m)
  have hP : P ∈ W 0 := by
    apply Submodule.sum_mem
    intro j _
    apply Submodule.subset_span
    refine ⟨j, Finset.univ, ?_, rfl⟩
    simp
  have hstep : ∀ (m : ℕ) (idx : Fin n) (q : MvPolynomial (Fin n) K),
      q ∈ W m → MvPolynomial.pderiv idx q ∈ W (m + 1) := by
    intro m idx q hq
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨j, S, hcard, rfl⟩
      have hderiv : MvPolynomial.pderiv idx (Q j S) = ∑ i ∈ S, a j i idx • Q j (S.erase i) :=
        pderiv_prod_affine (c j) (a j) idx S
      rw [hderiv]
      apply Submodule.sum_mem
      intro i hi
      apply Submodule.smul_mem
      apply Submodule.subset_span
      refine ⟨j, S.erase i, ?_, rfl⟩
      have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨i, hi⟩
      rw [Finset.card_erase_of_mem hi]
      omega
    · simp
    · intro x y _ _ hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    · intro r x _ hx
      rw [(MvPolynomial.pderiv idx).map_smul r x]
      exact Submodule.smul_mem _ r hx
  have hfold : ∀ (l : List (Fin n)),
      List.foldr (fun idx q => MvPolynomial.pderiv idx q) P l ∈ W l.length := by
    intro l
    induction l with
    | nil => exact hP
    | cons idx l ih => exact hstep l.length idx _ ih
  have hle : Submodule.span K (Set.range (fun v : Fin k → Fin n =>
      List.foldr (fun idx q => MvPolynomial.pderiv idx q) P (List.ofFn v))) ≤ W k := by
    rw [Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    have hmem := hfold (List.ofFn v)
    simpa [List.length_ofFn] using hmem
  by_cases hkd : k ≤ d
  · let idxFinset : Finset (Fin s × Finset (Fin d)) :=
      Finset.univ ×ˢ (Finset.univ : Finset (Fin d)).powersetCard (d - k)
    have hgen : genSet k = (idxFinset.image (fun p => Q p.1 p.2) : Set (MvPolynomial (Fin n) K)) := by
      ext q
      simp only [genSet, idxFinset, Finset.coe_image, Set.mem_image, Finset.mem_coe,
        Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ, Set.mem_ofPred_eq, Prod.exists]
      constructor
      · rintro ⟨j, S, hcard, rfl⟩
        exact ⟨j, S, by omega, rfl⟩
      · rintro ⟨j, S, hcard, rfl⟩
        exact ⟨j, S, by omega, rfl⟩
    have hW_eq : W k = Submodule.span K (idxFinset.image (fun p => Q p.1 p.2) : Set (MvPolynomial (Fin n) K)) := by
      simp [W, hgen]
    have : FiniteDimensional K (W k) := by
      rw [hW_eq]
      exact FiniteDimensional.span_of_finite K (Finset.finite_toSet _)
    calc
      Module.finrank K (Submodule.span K (Set.range (fun v : Fin k → Fin n =>
          List.foldr (fun idx q => MvPolynomial.pderiv idx q) P (List.ofFn v))))
          ≤ Module.finrank K (W k) := Submodule.finrank_mono hle
      _ ≤ (idxFinset.image (fun p => Q p.1 p.2)).card := by
          rw [hW_eq]
          simpa using
            (finrank_span_le_card (R := K) (idxFinset.image (fun p => Q p.1 p.2) : Set (MvPolynomial (Fin n) K)))
      _ ≤ idxFinset.card := Finset.card_image_le
      _ = s * Nat.choose d (d - k) := by
          simp [idxFinset, Finset.card_product, Finset.card_powersetCard]
      _ = s * Nat.choose d k := by
          rw [Nat.choose_symm hkd]
  · have hempty : genSet k = ∅ := by
      ext q
      simp only [genSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro j S hcard _
      omega
    have hW_bot : W k = ⊥ := by
      simp [W, hempty]
    have hsub_bot : Submodule.span K (Set.range (fun v : Fin k → Fin n =>
        List.foldr (fun idx q => MvPolynomial.pderiv idx q) P (List.ofFn v))) = ⊥ :=
      le_antisymm (hW_bot ▸ hle) bot_le
    rw [hsub_bot, finrank_bot]
    exact Nat.zero_le _

end SigmaPiSigmaDerivSpan
