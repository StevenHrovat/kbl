import Mathlib

theorem no_single_masked_det : ∀ m : ℕ, ¬ ∃ (c : ℤ) (A : Matrix (Fin (m+3)) (Fin (m+3)) ℤ), ∀ X : Matrix (Fin (m+3)) (Fin (m+3)) ℤ, X.permanent = c * (Matrix.hadamard A X).det := by
  intro m ⟨c, A, h⟩
  have hperm : ∀ τ : Equiv.Perm (Fin (m + 3)),
      1 = c * (Equiv.Perm.sign τ : ℤ) * ∏ i : Fin (m + 3), A (τ i) i := by
    intro τ
    let P : Matrix (Fin (m + 3)) (Fin (m + 3)) ℤ :=
      Matrix.of fun i j => if i = τ j then 1 else 0
    have hP := h P
    have hP_perm : P.permanent = 1 := by
      rw [Matrix.permanent]
      rw [Finset.sum_eq_single τ]
      · simp [P]
      · intro σ _ hστ
        have hne : ∃ j, σ j ≠ τ j := by
          by_contra hall
          exact hστ (Equiv.ext fun j => Classical.byContradiction fun hj => hall ⟨j, hj⟩)
        rcases hne with ⟨j, hj⟩
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [P, hj])
      · intro hmem
        exact absurd (Finset.mem_univ τ) hmem
    have hP_det : (Matrix.hadamard A P).det =
        (Equiv.Perm.sign τ : ℤ) * ∏ i : Fin (m + 3), A (τ i) i := by
      rw [Matrix.det_apply]
      rw [Finset.sum_eq_single τ]
      · simp [P, Matrix.hadamard_apply, Units.smul_def]
      · intro σ _ hστ
        have hne : ∃ j, σ j ≠ τ j := by
          by_contra hall
          exact hστ (Equiv.ext fun j => Classical.byContradiction fun hj => hall ⟨j, hj⟩)
        rcases hne with ⟨j, hj⟩
        have hzero : ∏ i : Fin (m + 3), Matrix.hadamard A P (σ i) i = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by simp [P, Matrix.hadamard_apply, hj])
        rw [hzero, smul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ τ) hmem
    rw [hP_perm, hP_det] at hP
    linarith [hP]
  let a : Fin (m + 3) := 0
  let b : Fin (m + 3) := (0 : Fin (m + 2)).succ
  let d : Fin (m + 3) := (0 : Fin (m + 1)).succ.succ
  have ha_val : a.val = 0 := Fin.val_zero _
  have hb_val : b.val = 1 := by simp only [b, Fin.val_succ, Fin.val_zero]
  have hd_val : d.val = 2 := by simp only [d, Fin.val_succ, Fin.val_zero]
  have hab : a ≠ b := by intro h; have hv := congrArg Fin.val h; omega
  have hbd : b ≠ d := by intro h; have hv := congrArg Fin.val h; omega
  have had : a ≠ d := by intro h; have hv := congrArg Fin.val h; omega
  have htail : ∀ (i : Fin m),
      i.succ.succ.succ ≠ a ∧ i.succ.succ.succ ≠ b ∧ i.succ.succ.succ ≠ d := by
    intro i
    have hi : i.succ.succ.succ.val = i.val + 3 := by simp only [Fin.val_succ]
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have hv := congrArg Fin.val h <;> omega
  have hsplit : ∀ (τ : Equiv.Perm (Fin (m + 3))),
      (∀ i : Fin m, τ i.succ.succ.succ = i.succ.succ.succ) →
      (∏ i : Fin (m + 3), A (τ i) i) =
        A (τ a) a * (A (τ b) b * (A (τ d) d * ∏ i : Fin m, A i.succ.succ.succ i.succ.succ.succ)) := by
    intro τ hfix
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
    congr 1
    congr 1
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hfix i]
  let D : ℤ := ∏ i : Fin m, A i.succ.succ.succ i.succ.succ.succ
  have h1 : 1 = c * (A a a * (A b b * (A d d * D))) := by
    have hτ := hperm 1
    rw [hsplit 1 (fun _ => rfl)] at hτ
    simpa [D] using hτ
  have h2 : 1 = c * (A b a * (A d b * (A a d * D))) := by
    let τ : Equiv.Perm (Fin (m + 3)) := Equiv.swap a b * Equiv.swap b d
    have hτ := hperm τ
    have hsign : (Equiv.Perm.sign τ : ℤ) = 1 := by
      simp [τ, map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hbd]
    have hfix : ∀ i : Fin m, τ i.succ.succ.succ = i.succ.succ.succ := by
      intro i
      obtain ⟨h1', h2', h3'⟩ := htail i
      simp [τ, Equiv.swap_apply_of_ne_of_ne, h1', h2', h3']
    rw [hsign, hsplit τ hfix] at hτ
    have ha : τ a = b := by
      simp [τ, Equiv.swap_apply_of_ne_of_ne hab had]
    have hb : τ b = d := by
      simp [τ, Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]
    have hd : τ d = a := by
      simp [τ]
    rw [ha, hb, hd] at hτ
    simpa [D] using hτ
  have h3 : 1 = c * (A d a * (A a b * (A b d * D))) := by
    let τ : Equiv.Perm (Fin (m + 3)) := Equiv.swap b d * Equiv.swap a b
    have hτ := hperm τ
    have hsign : (Equiv.Perm.sign τ : ℤ) = 1 := by
      simp [τ, map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hbd]
    have hfix : ∀ i : Fin m, τ i.succ.succ.succ = i.succ.succ.succ := by
      intro i
      obtain ⟨h1', h2', h3'⟩ := htail i
      simp [τ, Equiv.swap_apply_of_ne_of_ne, h1', h2', h3']
    rw [hsign, hsplit τ hfix] at hτ
    have ha : τ a = d := by
      simp [τ]
    have hb : τ b = a := by
      simp [τ, Equiv.swap_apply_of_ne_of_ne hab had]
    have hd : τ d = b := by
      simp [τ, Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]
    rw [ha, hb, hd] at hτ
    simpa [D] using hτ
  have h4 : 1 = - (c * (A b a * (A a b * (A d d * D)))) := by
    let τ : Equiv.Perm (Fin (m + 3)) := Equiv.swap a b
    have hτ := hperm τ
    have hsign : (Equiv.Perm.sign τ : ℤ) = -1 := by
      simp [τ, Equiv.Perm.sign_swap hab]
    have hfix : ∀ i : Fin m, τ i.succ.succ.succ = i.succ.succ.succ := by
      intro i
      obtain ⟨h1', h2', _⟩ := htail i
      simp [τ, Equiv.swap_apply_of_ne_of_ne h1' h2']
    rw [hsign, hsplit τ hfix] at hτ
    have ha : τ a = b := by simp [τ]
    have hb : τ b = a := by simp [τ]
    have hd : τ d = d := by simp [τ, Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]
    rw [ha, hb, hd] at hτ
    linarith [hτ]
  have h5 : 1 = - (c * (A a a * (A d b * (A b d * D)))) := by
    let τ : Equiv.Perm (Fin (m + 3)) := Equiv.swap b d
    have hτ := hperm τ
    have hsign : (Equiv.Perm.sign τ : ℤ) = -1 := by
      simp [τ, Equiv.Perm.sign_swap hbd]
    have hfix : ∀ i : Fin m, τ i.succ.succ.succ = i.succ.succ.succ := by
      intro i
      obtain ⟨_, h2', h3'⟩ := htail i
      simp [τ, Equiv.swap_apply_of_ne_of_ne h2' h3']
    rw [hsign, hsplit τ hfix] at hτ
    have ha : τ a = a := by simp [τ, Equiv.swap_apply_of_ne_of_ne hab had]
    have hb : τ b = d := by simp [τ]
    have hd : τ d = b := by simp [τ]
    rw [ha, hb, hd] at hτ
    linarith [hτ]
  have h6 : 1 = - (c * (A d a * (A b b * (A a d * D)))) := by
    let τ : Equiv.Perm (Fin (m + 3)) := Equiv.swap a d
    have hτ := hperm τ
    have hsign : (Equiv.Perm.sign τ : ℤ) = -1 := by
      simp [τ, Equiv.Perm.sign_swap had]
    have hfix : ∀ i : Fin m, τ i.succ.succ.succ = i.succ.succ.succ := by
      intro i
      obtain ⟨h1', _, h3'⟩ := htail i
      simp [τ, Equiv.swap_apply_of_ne_of_ne h1' h3']
    rw [hsign, hsplit τ hfix] at hτ
    have ha : τ a = d := by simp [τ]
    have hb : τ b = b := by simp [τ, Equiv.swap_apply_of_ne_of_ne hab.symm hbd]
    have hd : τ d = a := by simp [τ]
    rw [ha, hb, hd] at hτ
    linarith [hτ]
  have heven : (1 : ℤ) =
      (c * (A a a * (A b b * (A d d * D)))) *
      (c * (A b a * (A d b * (A a d * D)))) *
      (c * (A d a * (A a b * (A b d * D)))) := by
    rw [← h1, ← h2, ← h3]; norm_num
  have hodd : (1 : ℤ) =
      (-(c * (A b a * (A a b * (A d d * D))))) *
      (-(c * (A a a * (A d b * (A b d * D))))) *
      (-(c * (A d a * (A b b * (A a d * D))))) := by
    rw [← h4, ← h5, ← h6]; norm_num
  have hcontra : (1 : ℤ) + 1 = 0 := by
    calc (1 : ℤ) + 1
        = (c * (A a a * (A b b * (A d d * D)))) *
          (c * (A b a * (A d b * (A a d * D)))) *
          (c * (A d a * (A a b * (A b d * D)))) +
          (-(c * (A b a * (A a b * (A d d * D))))) *
          (-(c * (A a a * (A d b * (A b d * D))))) *
          (-(c * (A d a * (A b b * (A a d * D))))) := by rw [← heven, ← hodd]
      _ = 0 := by ring
  omega
