import Mathlib

/-!
# Bilinear-to-code minimum-weight reduction (`BilinearToCode`)

General finite-field reduction proved for pnp certified-cut tier-2 row `6862a596ea20`
(piece 1 of 2 of Front 50 C / `og-8e16cf4d9f60`, L2 t2 r1 30p, defs `none`; handed in
`hunt/2026-12-19-1305`, receipt `9774d24b`, door seq 1).

Over any finite field `F`, any zero-divisor-free bilinear multiplication
`mul : (Fin 2 → Fin M → F) → (Fin M → F)` of tensor rank `R` (given by factor matrices
`A : Fin 2 → Fin R → Fin M → F` and `C : Fin R → Fin M → F`) induces a linear
`[R, M, ≥ M]` code `u ↦ (∑ i, A 0 l i * u i)_{l : Fin R}` of minimum Hamming weight `≥ M`.
Proof uses only `Fintype.card_le_of_injective` on the restricted second-factor map
`(Fin M → F) → (S → F)` where `S = supp(A 0 · u)`.

Created with AI assistance.
-/

namespace BilinearToCode

/-- Any zero-divisor-free bilinear multiplication on `F^M` of tensor rank `R` yields a linear
    `[R, M, ≥ M]` code via its first-factor linear forms `A 0`. -/
theorem bilinear_to_min_weight
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {M R : Nat}
    (mul : (Fin 2 → Fin M → F) → (Fin M → F))
    (hmul : ∀ x : Fin 2 → Fin M → F,
      (∀ j : Fin 2, ∃ i : Fin M, x j i ≠ 0) → ∃ o : Fin M, mul x o ≠ 0)
    (A : Fin 2 → Fin R → Fin M → F) (C : Fin R → Fin M → F)
    (hdecomp : ∀ x : Fin 2 → Fin M → F, ∀ o : Fin M,
      Finset.sum (Finset.univ : Finset (Fin R))
        (fun l ↦ (Finset.prod (Finset.univ : Finset (Fin 2))
          (fun j ↦ Finset.sum (Finset.univ : Finset (Fin M)) (fun i ↦ A j l i * x j i))) * C l o) =
        mul x o)
    (u : Fin M → F) (hu : ∃ i : Fin M, u i ≠ 0) :
    M ≤ (Finset.univ.filter (fun l : Fin R => (∑ i : Fin M, A 0 l i * u i) ≠ 0)).card := by
  let S : Finset (Fin R) := Finset.univ.filter (fun l : Fin R => (∑ i : Fin M, A 0 l i * u i) ≠ 0)
  let g : (Fin M → F) → (S → F) := fun y s => ∑ i : Fin M, A 1 s.1 i * y i
  have hg : Function.Injective g := by
    intro y1 y2 hgy
    by_contra hne
    have hdiff : ∃ i : Fin M, y1 i - y2 i ≠ 0 := by
      by_contra hall
      apply hne
      funext i
      exact sub_eq_zero.mp (not_not.mp fun h => hall ⟨i, h⟩)
    let v : Fin M → F := fun i => y1 i - y2 i
    let x : Fin 2 → Fin M → F := fun j => if j = 0 then u else v
    have hx : ∀ j : Fin 2, ∃ i : Fin M, x j i ≠ 0 := by
      intro j
      fin_cases j
      · simpa [x] using hu
      · simpa [x, v] using hdiff
    obtain ⟨o, ho⟩ := hmul x hx
    have hzero : mul x o = 0 := by
      rw [← hdecomp x o]
      apply Finset.sum_eq_zero
      intro l _
      rw [Fin.prod_univ_two]
      have hx0 : x 0 = u := by simp [x]
      have hx1 : x 1 = v := by simp [x]
      rw [hx0, hx1]
      by_cases hl : l ∈ S
      · have hyl : g y1 ⟨l, hl⟩ = g y2 ⟨l, hl⟩ := congrFun hgy ⟨l, hl⟩
        have hv0 : ∑ i : Fin M, A 1 l i * v i = 0 := by
          have hsub : ∑ i : Fin M, A 1 l i * v i =
              (∑ i : Fin M, A 1 l i * y1 i) - (∑ i : Fin M, A 1 l i * y2 i) := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro i _
            dsimp [v]
            ring
          rw [hsub]
          exact sub_eq_zero.mpr hyl
        simp [hv0]
      · have hu0 : ∑ i : Fin M, A 0 l i * u i = 0 := by
          simpa [S] using hl
        simp [hu0]
    exact ho hzero
  have hcard : Fintype.card (Fin M → F) ≤ Fintype.card (S → F) :=
    Fintype.card_le_of_injective g hg
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at hcard
  have h1lt : 1 < Fintype.card F := Fintype.one_lt_card
  exact (Nat.pow_le_pow_iff_right h1lt).mp hcard

end BilinearToCode
