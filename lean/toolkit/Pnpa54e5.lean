import Mathlib

/-- a54e5cae1354 bad-input averaging: the column counts sum to the pair count, so some column times m is at most the total. -/
theorem t_a54e5cae1354 : open Classical in ∀ (n m : ℕ) (bad : Fin n → Fin m → Prop), 0 < m → ∃ r : Fin m, m * ((Finset.univ : Finset (Fin n)).filter (fun x => bad x r)).card ≤ ((Finset.univ : Finset (Fin n × Fin m)).filter (fun xr => bad xr.1 xr.2)).card := by
  classical
  intro n m bad hm
  have hsum : ∑ r : Fin m, ((Finset.univ : Finset (Fin n)).filter (fun x => bad x r)).card
      = ((Finset.univ : Finset (Fin n × Fin m)).filter (fun xr => bad xr.1 xr.2)).card := by
    simp only [Finset.card_filter]
    rw [Fintype.sum_prod_type_right]
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  obtain ⟨r, _, hr⟩ := Finset.exists_le_of_sum_le hne
    (f := fun r => m * ((Finset.univ : Finset (Fin n)).filter (fun x => bad x r)).card)
    (g := fun _ => ((Finset.univ : Finset (Fin n × Fin m)).filter (fun xr => bad xr.1 xr.2)).card)
    (by rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])
  exact ⟨r, by convert hr⟩

#print axioms t_a54e5cae1354
