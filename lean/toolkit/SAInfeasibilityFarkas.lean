import Mathlib

/-!
DMP / PDL IM Frame (brick 2ld — Orbit-Collapsed Integer Farkas Infeasibility for Sherali-Adams q-Coloring):
- COUNT: nonnegative orbit weights x : Fin n → ℕ, normalization scale D > 0, fiber cardinalities
  mult_i(j) = #{s | q_i(s) = j} : ℕ, and marginal-difference integer counts A_k(j) : ℤ.
- WHY-LINKS:
  (1) foldl_add_finRange_eq_sum: the hub's List.finRange N foldl accumulator equals ∑ idx : Fin N, g idx.
  (2) sum_fiber_collapse / sum_option_fiber_collapse: any orbit-invariant f : α → ℕ (with improper colorings
      mapped to none and zeroed) sums to ∑ j : Fin n, (card (fiber q (some j))) * x j.
  (3) marginal_diff_collapse: any marginal equality between two List.finRange q sums yields
      ∑ j, (cnt₁ j - cnt₂ j : ℤ) * (x j : ℤ) = 0.
  (4) farkas_nat_infeasible: multiplying normalization equations by yN : Fin m → ℤ and marginal
      equations by yM : Fin r → ℤ swaps summation order to
      (∑ i, yN i) * (D : ℤ) = ∑ j, (∑ i, yN i * (M i j : ℤ) + ∑ k, yM k * A k j) * (x j : ℤ) ≥ 0,
      contradicting (∑ i, yN i) < 0 and 0 < D.
- TICKS: all 6 theorems compile cleanly with standard axioms only (no sorry, no native_decide).
-/

namespace KBL.SAFarkas

open scoped BigOperators

/-- Bridge from List.foldl addition to List.sum. -/
theorem foldl_add_eq_sum_list {α : Type*} (l : List α) (g : α → ℕ) (init : ℕ) :
    l.foldl (fun acc a => acc + g a) init = init + (l.map g).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

/-- Exact bridge from (List.finRange N).foldl (fun acc idx => acc + g idx) 0 to ∑ idx : Fin N, g idx. -/
theorem foldl_add_finRange_eq_sum (N : ℕ) (g : Fin N → ℕ) :
    (List.finRange N).foldl (fun acc idx => acc + g idx) 0 = ∑ idx : Fin N, g idx := by
  rw [foldl_add_eq_sum_list, zero_add]
  have h1 : (Finset.univ : Finset (Fin N)).val = (List.finRange N : Multiset (Fin N)) := by
    rfl
  rw [Finset.sum, h1]
  simp [Multiset.map_coe, Multiset.sum_coe]

/-- Orbit collapse for an invariant ℕ-valued function on a finite type α. -/
theorem sum_fiber_collapse {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (q : α → Fin n) (f : α → ℕ) (x : Fin n → ℕ)
    (hf : ∀ a : α, f a = x (q a)) :
    ∑ a : α, f a = ∑ j : Fin n, (Finset.univ.filter (fun a : α => q a = j)).card * x j := by
  calc
    ∑ a : α, f a = ∑ a : α, x (q a) := by
      refine Finset.sum_congr rfl ?_
      intro a _
      exact hf a
    _ = ∑ j : Fin n, ∑ a ∈ Finset.univ.filter (fun a : α => q a = j), x (q a) := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun a _ => Finset.mem_univ (q a)) _
    _ = ∑ j : Fin n, (Finset.univ.filter (fun a : α => q a = j)).card * x j := by
      refine Finset.sum_congr rfl ?_
      intro j _
      have hconst : ∀ a ∈ Finset.univ.filter (fun a : α => q a = j), x (q a) = x j := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        rw [ha]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]

/-- Orbit collapse for an Option (Fin n) quotient where none denotes improper (zero-weight) colorings. -/
theorem sum_option_fiber_collapse {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (q : α → Option (Fin n)) (f : α → ℕ) (x : Fin n → ℕ)
    (hnone : ∀ a : α, q a = none → f a = 0)
    (hsome : ∀ a : α, ∀ j : Fin n, q a = some j → f a = x j) :
    ∑ a : α, f a = ∑ j : Fin n, (Finset.univ.filter (fun a : α => q a = some j)).card * x j := by
  let g : Option (Fin n) → ℕ := Option.elim' 0 x
  have hg : ∀ a : α, f a = g (q a) := by
    intro a
    cases hqa : q a with
    | none => exact hnone a hqa
    | some j => exact hsome a j hqa
  calc
    ∑ a : α, f a = ∑ a : α, g (q a) := Finset.sum_congr rfl (fun a _ => hg a)
    _ = ∑ o : Option (Fin n), ∑ a ∈ Finset.univ.filter (fun a : α => q a = o), g (q a) := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun a _ => Finset.mem_univ (q a)) _
    _ = ∑ o : Option (Fin n), (Finset.univ.filter (fun a : α => q a = o)).card * g o := by
      refine Finset.sum_congr rfl ?_
      intro o _
      have hconst : ∀ a ∈ Finset.univ.filter (fun a : α => q a = o), g (q a) = g o := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        rw [ha]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    _ = (Finset.univ.filter (fun a : α => q a = none)).card * g none +
        ∑ j : Fin n, (Finset.univ.filter (fun a : α => q a = some j)).card * g (some j) := by
      exact Fintype.sum_option (fun o => (Finset.univ.filter (fun a : α => q a = o)).card * g o)
    _ = ∑ j : Fin n, (Finset.univ.filter (fun a : α => q a = some j)).card * x j := by
      simp [g]

/-- Marginal equality between two List.finRange q sums collapses to a homogeneous ℤ-linear orbit equation. -/
theorem marginal_diff_collapse {q n : ℕ}
    (q1 q2 : Fin q → Option (Fin n)) (f1 f2 : Fin q → ℕ) (x : Fin n → ℕ)
    (h1n : ∀ c, q1 c = none → f1 c = 0) (h1s : ∀ c j, q1 c = some j → f1 c = x j)
    (h2n : ∀ c, q2 c = none → f2 c = 0) (h2s : ∀ c j, q2 c = some j → f2 c = x j)
    (heq : (List.finRange q).foldl (fun acc c => acc + f1 c) 0 =
           (List.finRange q).foldl (fun acc c => acc + f2 c) 0) :
    ∑ j : Fin n,
      (((Finset.univ.filter (fun c : Fin q => q1 c = some j)).card : ℤ) -
       ((Finset.univ.filter (fun c : Fin q => q2 c = some j)).card : ℤ)) * (x j : ℤ) = 0 := by
  rw [foldl_add_finRange_eq_sum, foldl_add_finRange_eq_sum] at heq
  rw [sum_option_fiber_collapse q1 f1 x h1n h1s, sum_option_fiber_collapse q2 f2 x h2n h2s] at heq
  have hZ : ((∑ j : Fin n, (Finset.univ.filter (fun c : Fin q => q1 c = some j)).card * x j : ℕ) : ℤ) =
            ((∑ j : Fin n, (Finset.univ.filter (fun c : Fin q => q2 c = some j)).card * x j : ℕ) : ℤ) :=
    congrArg (Nat.cast (R := ℤ)) heq
  push_cast at hZ
  have hsub : ∑ j : Fin n,
      (((Finset.univ.filter (fun c : Fin q => q1 c = some j)).card : ℤ) * (x j : ℤ) -
       ((Finset.univ.filter (fun c : Fin q => q2 c = some j)).card : ℤ) * (x j : ℤ)) = 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact hZ
  simpa only [sub_mul] using hsub

/-- Exact integer Farkas infeasibility for nonnegative orbit weights x : Fin n → ℕ
satisfying normalization equations ∑ j, M i j * x j = D (D > 0) and homogeneous
marginal-consistency equations ∑ j, A k j * x j = 0. -/
theorem farkas_nat_infeasible {n m r : ℕ}
    (M : Fin m → Fin n → ℕ) (A : Fin r → Fin n → ℤ)
    (yN : Fin m → ℤ) (yM : Fin r → ℤ)
    (hneg : ∑ i : Fin m, yN i < 0)
    (hdual : ∀ j : Fin n, 0 ≤ ∑ i : Fin m, yN i * (M i j : ℤ) + ∑ k : Fin r, yM k * A k j) :
    ¬ ∃ (D : ℕ) (x : Fin n → ℕ),
      0 < D ∧
      (∀ i : Fin m, ∑ j : Fin n, M i j * x j = D) ∧
      (∀ k : Fin r, ∑ j : Fin n, A k j * (x j : ℤ) = 0) := by
  rintro ⟨D, x, hD, hnorm, hmarg⟩
  have hLHS : ∑ i : Fin m, yN i * (D : ℤ) =
      ∑ i : Fin m, ∑ j : Fin n, yN i * (M i j : ℤ) * (x j : ℤ) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    have hi : ((∑ j : Fin n, M i j * x j : ℕ) : ℤ) = (D : ℤ) :=
      congrArg (Nat.cast (R := ℤ)) (hnorm i)
    push_cast at hi
    rw [← hi, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  have hMargZero : ∑ k : Fin r, ∑ j : Fin n, yM k * A k j * (x j : ℤ) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro k _
    have hk : ∑ j : Fin n, yM k * (A k j * (x j : ℤ)) = yM k * 0 := by
      rw [← Finset.mul_sum, hmarg k]
    simp only [mul_zero] at hk
    simpa only [mul_assoc] using hk
  have hTotal : (∑ i : Fin m, yN i) * (D : ℤ) =
      ∑ j : Fin n, (∑ i : Fin m, yN i * (M i j : ℤ) + ∑ k : Fin r, yM k * A k j) * (x j : ℤ) := by
    calc
      (∑ i : Fin m, yN i) * (D : ℤ) = ∑ i : Fin m, yN i * (D : ℤ) := Finset.sum_mul _ _ _
      _ = ∑ i : Fin m, ∑ j : Fin n, yN i * (M i j : ℤ) * (x j : ℤ) +
          ∑ k : Fin r, ∑ j : Fin n, yM k * A k j * (x j : ℤ) := by
            rw [hLHS, hMargZero, add_zero]
      _ = ∑ j : Fin n, ∑ i : Fin m, yN i * (M i j : ℤ) * (x j : ℤ) +
          ∑ j : Fin n, ∑ k : Fin r, yM k * A k j * (x j : ℤ) := by
            rw [Finset.sum_comm, Finset.sum_comm (f := fun k j => yM k * A k j * (x j : ℤ))]
      _ = ∑ j : Fin n,
          (∑ i : Fin m, yN i * (M i j : ℤ) * (x j : ℤ) +
           ∑ k : Fin r, yM k * A k j * (x j : ℤ)) := by
            rw [← Finset.sum_add_distrib]
      _ = ∑ j : Fin n,
          (∑ i : Fin m, yN i * (M i j : ℤ) + ∑ k : Fin r, yM k * A k j) * (x j : ℤ) := by
            refine Finset.sum_congr rfl ?_
            intro j _
            rw [add_mul, Finset.sum_mul, Finset.sum_mul]
  have hNonneg : 0 ≤ (∑ i : Fin m, yN i) * (D : ℤ) := by
    rw [hTotal]
    refine Finset.sum_nonneg ?_
    intro j _
    exact mul_nonneg (hdual j) (Nat.cast_nonneg (x j))
  have hDpos : (0 : ℤ) < (D : ℤ) := Nat.cast_pos.mpr hD
  have hNeg : (∑ i : Fin m, yN i) * (D : ℤ) < 0 := mul_neg_of_neg_of_pos hneg hDpos
  linarith

end KBL.SAFarkas
