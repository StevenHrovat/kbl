import Mathlib

/-! QuadLiftSingular (kbl lean/toolkit, README 2db): pnp row e6f169d037ab (lead-minted, owner lead-equal, parent 321f69f6eac8; hunt desk,
council run-2352-1214, hunt/2026-12-14-2354, Celestia executor, no worker ask). Created with AI assistance.
English: the quadratic form `q a b c d z = (a·z)(d·z) - (b·z)(c·z)` is a linear functional of the
lifted vector `lift z = (z0², z1², z2², z0z1, z0z2, z1z2)` with coefficient vector `coeff a b c d`
(the shape of the accepted rests e3fc75eb9374 / ec140cdffbc2, re-proved here, no `import OG.*`).
If `q` is nonzero at some `z`, then `coeff ≠ 0`. If no left state `X (W k ++ [N])` vanishes, the
hypothesis forces `q (Y_k) = 0` for all six reversed right states, so the 6×6 matrix of their lifts
sends the nonzero `coeff` to zero and its determinant is zero (`Matrix.exists_mulVec_eq_zero_iff`).
Break attempt (a reading, not compiled here): drop `q a b c d z ≠ 0` and `a = b = c = d = 0` makes every
`q` vanish with no constraint on `Y`; right states e0, e1, e2, e0+e1, e0+e2, e1+e2 on six distinct probes
have lifts forming a block lower-triangular matrix with identity diagonal blocks (determinant 1), so the hypothesis is used. -/

lemma q_eq_coeff (a b c d z : Fin 3 → ℤ) :
    (∑ i, a i * z i) * (∑ i, d i * z i) - (∑ i, b i * z i) * (∑ i, c i * z i) =
      ∑ l : Fin 6, (![z 0*z 0,z 1*z 1,z 2*z 2,z 0*z 1,z 0*z 2,z 1*z 2] : Fin 6 → ℤ) l *
        (let k := fun i j : Fin 3 => a i*d j - b i*c j
         (![k 0 0,k 1 1,k 2 2,k 0 1+k 1 0,k 0 2+k 2 0,k 1 2+k 2 1] : Fin 6 → ℤ)) l := by
  simp [Fin.sum_univ_three, Fin.sum_univ_six]
  ring

theorem quad_lift_singular_e6f169d037ab :
    let I := Fin 3
    let V := I → ℤ
    let J := Fin 6
    let lift := fun z : V => (![z 0*z 0,z 1*z 1,z 2*z 2,z 0*z 1,z 0*z 2,z 1*z 2] : J → ℤ)
    let dot := fun (a z : V) => ∑ i, a i * z i
    let q := fun (a b c d z : V) => dot a z * dot d z - dot b z * dot c z
    let L := Option I × Bool
    let N : L := (none,true)
    let bad := fun (i : I) (w : List L) => ∃ e ∈ w, e.2 = false ∧ e.1 ≠ some i
    let probes := fun (i j : I) (w : List L) =>
      w.length ≤ 2 ∧ (∀ e ∈ w, e.1 ≠ none) ∧ bad i w ∧ bad j w
    ∀ (X Y : List L → V) (i j : I) (a b c d z : V),
      q a b c d z ≠ 0 →
      (∀ w : List L, probes i j w → X (w ++ [N]) = 0 ∨ q a b c d (Y ([N] ++ w.reverse)) = 0) →
      ∀ W : J → List L, (∀ k, probes i j (W k)) →
        (∃ k, X (W k ++ [N]) = 0) ∨
        (Matrix.of (fun k l : J => lift (Y ([N] ++ (W k).reverse)) l)).det = 0 := by
  intro I V J lift dot q L N bad probes X Y i j a b c d z hz hyp W hW
  by_cases hX : ∃ k, X (W k ++ [N]) = 0
  · exact Or.inl hX
  · right
    simp only [not_exists] at hX
    set coeff : J → ℤ := (let k := fun i j : Fin 3 => a i*d j - b i*c j
         (![k 0 0,k 1 1,k 2 2,k 0 1+k 1 0,k 0 2+k 2 0,k 1 2+k 2 1] : Fin 6 → ℤ)) with hcoeff
    have hq : ∀ y : V, q a b c d y = ∑ l : J, lift y l * coeff l := fun y => q_eq_coeff a b c d y
    have hne : coeff ≠ 0 := by
      intro h0
      apply hz
      rw [hq z, h0]
      simp
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨coeff, hne, ?_⟩
    funext k
    have hk : q a b c d (Y ([N] ++ (W k).reverse)) = 0 := by
      rcases hyp (W k) (hW k) with h | h
      · exact absurd h (hX k)
      · exact h
    rw [hq] at hk
    simpa [Matrix.mulVec, dotProduct] using hk

#print axioms quad_lift_singular_e6f169d037ab
