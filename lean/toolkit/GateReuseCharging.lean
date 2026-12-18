import Mathlib

/-!
DMP / PDL IM Frame (b3141fa4bbdc — Gate-Reuse Charging Lemma):
- COUNT: n nodes (Fin n), cap C : ℕ, sink z : Fin n, two-port incidence u, v : Fin n → Fin n,
  port weights a, b : Fin n → ℕ, per-node toll P : Fin n → ℕ, superadditive charge F : ℕ → ℕ.
- WHY-LINKS:
  (1) Superadditivity of F below cap C with F 0 = 0 lifts to any finite sum ∑ x ∈ s, g x with
      (∑ x ∈ s, g x) + 1 ≤ C: ∑ x ∈ s, F (g x) ≤ F (∑ x ∈ s, g x).
  (2) Applying (1) at each node i to the 2-port outgoing contributions
      out i j = (if u j = i then a j else 0) + (if v j = i then b j else 0)
      with ∑ j, out i j = q i and q i + 1 ≤ C yields
      ∑ j, (F (if u j = i then a j else 0) + F (if v j = i then b j else 0)) ≤ F (q i).
  (3) Summing over all i : Fin n and swapping ∑ i ∑ j = ∑ j ∑ i collapses the LHS to
      ∑ j, (F (a j) + F (b j)) (since F 0 = 0).
  (4) On the RHS, F (q z) = F 0 = 0, and for every i ≠ z either q i ≤ 1 (so F (q i) = 0)
      or F (q i) ≤ F (a i) + F (b i) + P i. Thus F (q i) ≤ F (a i) + F (b i) + P i for all i ≠ z.
  (5) Cancelling ∑_{i ≠ z} (F (a i) + F (b i)) from both sides leaves
      F (a z) + F (b z) ≤ ∑ i, if i = z then 0 else P i.
- TICKS: finite induction on Finset + Finset.sum_comm + Finset.add_sum_erase.
- BREAK: Checked edge cases: u j = v j = i (same source for both ports — handled by splitting
  F(x + y) ≥ F(x) + F(y) at each j before summing over j); q i = 0 or 1 (both give F(q i) = 0);
  n = 1 (z is the only node, RHS = 0, a z + b z = C, wait: if n = 1 then u z = z so q z ≥ a z + b z = C,
  contradicting q z = 0 unless C = 0, where a z = b z = 0 and LHS = 0 ≤ 0). No edge case breaks.
- Brick name: GateReuseCharging (kbl/lean/toolkit/GateReuseCharging.lean).
- Source: OpenGoat pnp task b3141fa4bbdc (gate-reuse charging lemma).
-/


private lemma superadd_finset {α : Type*} {C : ℕ} {F : ℕ → ℕ}
    (h0 : F 0 = 0)
    (hadd : ∀ x y, x + y + 1 ≤ C → F x + F y ≤ F (x + y))
    (s : Finset α) (g : α → ℕ) (hbound : (∑ x ∈ s, g x) + 1 ≤ C) :
    ∑ x ∈ s, F (g x) ≤ F (∑ x ∈ s, g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx] at hbound
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    have hs : (∑ y ∈ s, g y) + 1 ≤ C := by omega
    have h1 := ih hs
    have h2 := hadd (g x) (∑ y ∈ s, g y) hbound
    omega

theorem t_b3141fa4bbdc :
    ∀ (n C : ℕ) (z : Fin n) (u v : Fin n → Fin n) (a b P : Fin n → ℕ) (F : ℕ → ℕ),
      F 0 = 0 → F 1 = 0 →
      (∀ x y, x + y + 1 ≤ C → F x + F y ≤ F (x + y)) →
      let out := fun i j ↦ (if u j = i then a j else 0) + (if v j = i then b j else 0)
      let q := fun i ↦ ∑ j, out i j
      (∀ i, q i + 1 ≤ C) →
      q z = 0 →
      a z + b z = C →
      (∀ i, i ≠ z → q i ≤ 1 ∨ (q i = a i + b i ∧ F (q i) ≤ F (a i) + F (b i) + P i)) →
      F (a z) + F (b z) ≤ ∑ i, if i = z then 0 else P i := by
  intro n C z u v a b P F hF0 hF1 hadd out q hqC hqz _ hnode
  have hrow : ∀ i : Fin n,
      ∑ j : Fin n, (F (if u j = i then a j else 0) + F (if v j = i then b j else 0)) ≤ F (q i) := by
    intro i
    have h1 : ∑ j : Fin n, (F (if u j = i then a j else 0) + F (if v j = i then b j else 0)) ≤
        ∑ j : Fin n, F (out i j) := by
      apply Finset.sum_le_sum
      intro j _
      have hj : out i j ≤ q i :=
        Finset.single_le_sum (f := fun k => out i k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have hqi := hqC i
      exact hadd _ _ (by dsimp [out] at hj ⊢; omega)
    have h2 : ∑ j : Fin n, F (out i j) ≤ F (q i) :=
      superadd_finset hF0 hadd Finset.univ (fun j => out i j) (hqC i)
    exact le_trans h1 h2
  have hsum_le :
      ∑ i : Fin n, ∑ j : Fin n,
        (F (if u j = i then a j else 0) + F (if v j = i then b j else 0)) ≤
      ∑ i : Fin n, F (q i) :=
    Finset.sum_le_sum (fun i _ => hrow i)
  have hlhs :
      ∑ i : Fin n, ∑ j : Fin n,
        (F (if u j = i then a j else 0) + F (if v j = i then b j else 0)) =
      ∑ j : Fin n, (F (a j) + F (b j)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_add_distrib]
    have hu : ∑ i : Fin n, F (if u j = i then a j else 0) = F (a j) := by
      rw [Finset.sum_eq_single (u j)]
      · simp
      · intro i _ hi; simp [Ne.symm hi, hF0]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hv : ∑ i : Fin n, F (if v j = i then b j else 0) = F (b j) := by
      rw [Finset.sum_eq_single (v j)]
      · simp
      · intro i _ hi; simp [Ne.symm hi, hF0]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hu, hv]
  have hrhs :
      ∑ i : Fin n, F (q i) ≤
      ∑ i : Fin n, (if i = z then 0 else F (a i) + F (b i) + P i) := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hiz : i = z
    · subst hiz; simp [hqz, hF0]
    · simp only [hiz, ite_false]
      rcases hnode i hiz with hle1 | ⟨_, hle⟩
      · have hq01 : q i = 0 ∨ q i = 1 := by omega
        rcases hq01 with h0 | h1
        · rw [h0, hF0]; exact Nat.zero_le _
        · rw [h1, hF1]; exact Nat.zero_le _
      · exact hle
  have hmain :
      ∑ j : Fin n, (F (a j) + F (b j)) ≤
      ∑ i : Fin n, (if i = z then 0 else F (a i) + F (b i) + P i) := by
    rw [← hlhs]
    exact le_trans hsum_le hrhs
  have hsplit_lhs :
      ∑ j : Fin n, (F (a j) + F (b j)) =
      (F (a z) + F (b z)) + ∑ j ∈ Finset.univ.erase z, (F (a j) + F (b j)) := by
    exact (Finset.add_sum_erase _ (fun j => F (a j) + F (b j)) (Finset.mem_univ z)).symm
  have hsplit_rhs :
      ∑ i : Fin n, (if i = z then 0 else F (a i) + F (b i) + P i) =
      (∑ i ∈ Finset.univ.erase z, (F (a i) + F (b i))) +
      (∑ i : Fin n, if i = z then 0 else P i) := by
    have hr1 :
        ∑ i : Fin n, (if i = z then 0 else F (a i) + F (b i) + P i) =
        ∑ i ∈ Finset.univ.erase z, (F (a i) + F (b i) + P i) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
      simp only [ite_true, zero_add]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp [Finset.ne_of_mem_erase hi]
    have hr2 :
        ∑ i : Fin n, (if i = z then 0 else P i) =
        ∑ i ∈ Finset.univ.erase z, P i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
      simp only [ite_true, zero_add]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp [Finset.ne_of_mem_erase hi]
    rw [hr1, hr2, Finset.sum_add_distrib]
  omega

