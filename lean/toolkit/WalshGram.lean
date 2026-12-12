import Mathlib

/-!
# Walsh Gram formula: the abstract row and the concrete characters

Created with AI assistance (council hunt/2026-12-12-1711, run-1709, Entropy).
Read from the pnp row d98e2969158f (ask: "Combine diagonal normalization and off-diagonal
cancellation into the Walsh Gram formula", feeds 7a6604278cb6, "the rational Walsh case").
`gram_of_norm_orth` is that row's statement unchanged (leancheck PASS, staged; not landed).
The row takes the two cancellations as hypotheses. `walsh_sq` and `walsh_orth` discharge
them for the concrete Walsh characters `χ_S x = ∏ i, (if S i && x i then -1 else 1)` over
`ℚ`, so `walsh_gram` is the formula with no hypotheses. COUNT reading (ours, [R]): the
off-diagonal sum factors coordinatewise into `∏ i, (1 + s_i t_i)`, one factor 0 as soon as
`S` and `T` differ at one coordinate; the diagonal counts the cube, `2 ^ n`.
-/

namespace KBL.Walsh

/-- The row d98e2969158f, statement copied unchanged. -/
theorem gram_of_norm_orth : ∀ (n m : ℕ) (w : Fin m → (Fin n → Bool) → ℚ) , (∀ i x, w i x ^ 2 = 1) → (∀ i j, i ≠ j → (Finset.sum Finset.univ (fun x : (Fin n → Bool) => w i x * w j x)) = 0) → ∀ i j, (Finset.sum Finset.univ (fun x : (Fin n → Bool) => w i x * w j x)) = if i = j then (2:ℚ)^n else 0 := by
  intro n m w hsq hoff i j
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    have h1 : ∀ x : (Fin n → Bool), w i x * w i x = 1 := by
      intro x
      have := hsq i x
      rw [pow_two] at this
      exact this
    rw [Finset.sum_congr rfl (fun x _ => h1 x)]
    simp [Finset.card_univ, Fintype.card_bool, Fintype.card_fin]
  · rw [if_neg hij]
    exact hoff i j hij

/-- One coordinate's sign. -/
def sgn (s b : Bool) : ℚ := if s && b then -1 else 1

/-- The Walsh character of `S` (a subset of coordinates, as a Boolean vector). -/
def chi {n : ℕ} (S x : Fin n → Bool) : ℚ := ∏ i, sgn (S i) (x i)

theorem sgn_sq (s b : Bool) : sgn s b ^ 2 = 1 := by
  cases s <;> cases b <;> simp [sgn]

theorem walsh_sq {n : ℕ} (S x : Fin n → Bool) : chi S x ^ 2 = 1 := by
  unfold chi
  rw [← Finset.prod_pow]
  simp [sgn_sq]

/-- The per-coordinate sum: `∑ b, sgn s b * sgn t b` is `2` if `s = t`, else `0`. -/
theorem sum_sgn (s t : Bool) : (∑ b : Bool, sgn s b * sgn t b) = if s = t then 2 else 0 := by
  cases s <;> cases t <;> simp [sgn] <;> norm_num

theorem walsh_prod_sum {n : ℕ} (S T : Fin n → Bool) :
    (∑ x : Fin n → Bool, chi S x * chi T x) = ∏ i, (if S i = T i then (2:ℚ) else 0) := by
  have h : ∀ x : Fin n → Bool, chi S x * chi T x = ∏ i, (sgn (S i) (x i) * sgn (T i) (x i)) := by
    intro x
    unfold chi
    rw [← Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl (fun x _ => h x)]
  rw [← Fintype.prod_sum (fun i b => sgn (S i) b * sgn (T i) b)]
  exact Finset.prod_congr rfl (fun i _ => sum_sgn (S i) (T i))

theorem walsh_orth {n : ℕ} (S T : Fin n → Bool) (hST : S ≠ T) :
    (∑ x : Fin n → Bool, chi S x * chi T x) = 0 := by
  rw [walsh_prod_sum]
  obtain ⟨i, hi⟩ : ∃ i, S i ≠ T i := by
    by_contra hcon
    push_neg at hcon
    exact hST (funext hcon)
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_neg hi])

/-- The Walsh Gram formula for the concrete characters, no hypotheses left. -/
theorem walsh_gram (n m : ℕ) (S : Fin m → (Fin n → Bool)) (hS : Function.Injective S) (i j : Fin m) :
    (∑ x : Fin n → Bool, chi (S i) x * chi (S j) x) = if i = j then (2:ℚ)^n else 0 :=
  gram_of_norm_orth n m (fun k x => chi (S k) x) (fun k x => walsh_sq (S k) x)
    (fun k l hkl => walsh_orth (S k) (S l) (fun h => hkl (hS h))) i j

end KBL.Walsh

#print axioms KBL.Walsh.gram_of_norm_orth
#print axioms KBL.Walsh.walsh_gram
