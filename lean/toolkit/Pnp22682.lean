import Mathlib

open Matrix

/-- 22682dc1bed1 triangle sum rule: x = e_u + e_v + e_w has x^T X x = 3 - 3 = 0, so X x = 0 for PSD X. -/
theorem t_22682dc1bed1 : ∀ (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) (u v w : Fin n), X.PosSemidef → X u u = 1 → X v v = 1 → X w w = 1 → X u v = -1/2 → X v w = -1/2 → X u w = -1/2 → ∀ k, X k u + X k v + X k w = 0 := by
  intro n X u v w hX huu hvv hww huv hvw huw k
  have hs : ∀ i j, X j i = X i j := fun i j => by
    simpa using hX.isHermitian.apply i j
  have h1 : ∀ j, X *ᵥ (Pi.single j (1:ℝ)) = fun i => X i j := fun j => by
    funext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  set x : Fin n → ℝ := Pi.single u 1 + Pi.single v 1 + Pi.single w 1 with hxdef
  have hmul : X *ᵥ x = fun i => X i u + X i v + X i w := by
    rw [hxdef, Matrix.mulVec_add, Matrix.mulVec_add, h1, h1, h1]
    funext i; simp [Pi.add_apply]
  have hq : star x ⬝ᵥ X *ᵥ x = 0 := by
    rw [hmul, star_trivial, hxdef]
    simp only [add_dotProduct, single_dotProduct, one_mul]
    have a := hs u v; have b := hs u w; have c := hs v w
    linarith
  have hz := hX.dotProduct_mulVec_zero_iff.mp hq
  rw [hmul] at hz
  exact congrFun hz k

#print axioms t_22682dc1bed1
