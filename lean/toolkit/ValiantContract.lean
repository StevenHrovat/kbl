import Mathlib

/-! ValiantContract (kbl lean/toolkit, README 2bn): reduction for pnp hub row 185c90ad7e9d (pnp desk, council run-0118-1214,
pnp/2026-12-14-0119, Celestia executor, no worker ask).
Created with AI assistance.
English: the Boolean assignment count contracts to the product of even vertex filters with the two edge weights
by chaining the hub's accepted rests a300b56f8a04 (assignments -> sign sum over s) and fc5ab9badeb8 (sign sum ->
weighted even-subgraph sum with z 1), then rewriting z 1 x pointwise into the task's Z filter.
DMP frame. COUNT: two rests, one pointwise rewrite (z 1 x = if x = 0 then 1 else 6, since (1 : Fin 2) /= 0).
WHY-LINKS: a300's right side is 6^n times exactly fc5ab's left side; fc5ab's inner product over j is Z (A b i)
once z 1 is unfolded. TICKS: rw, rw, congr over b and i, decide on Fin 2.
BREAK first: if Z used "a j = 1" instead of "a j = 0" the rewrite would swap 1 and 6 and fail; if fc5ab's z were
read at z 0 instead of z 1 every factor would be 1. Rests are hypotheses here (statements byte for byte from og show
01:21 CET); the hand-in form imports them as OG modules and passes their names. -/

namespace ValiantContract

/-- Row 185c90ad7e9d's statement, unchanged, from the statements of the hub's accepted rests a300b56f8a04 (`ha`) and
fc5ab9badeb8 (`hf`), each byte for byte from og show. -/
theorem t_185c90ad7e9d_of_rests
    (ha : ∀ (n m : ℕ) (p : Fin n × Fin 3 ≃ Fin m × Fin 2), (∑ x : Fin m → Fin 2, (∏ i : Fin n, if x (p (i,0)).1 = 0 ∧ x (p (i,1)).1 = 0 ∧ x (p (i,2)).1 = 0 then (0 : ZMod 7) else 1)) = 6^n * (∑ s : Fin n → Fin 2, (∏ k : Fin m, if s (p.symm (k,0)).1 = s (p.symm (k,1)).1 then (1 : ZMod 7) else 5)))
    (hf : ∀ (n m : ℕ) (p : Fin n × Fin 3 ≃ Fin m × Fin 2) , let z := fun a b : Fin 2 => if b = 0 ∨ a = 0 then (1 : ZMod 7) else 6; (∑ s : Fin n → Fin 2, (∏ k : Fin m, if s (p.symm (k,0)).1 = s (p.symm (k,1)).1 then (1 : ZMod 7) else 5)) = ∑ b : Fin m → Fin 2, (∏ k : Fin m, if b k = 0 then (3 : ZMod 7) else 5) * (∏ i : Fin n, if (∏ j : Fin 3, z 1 (b (p (i,j)).1)) = 1 then (2 : ZMod 7) else 0)) :
    ∀ (n m : ℕ) (p : Fin n × Fin 3 ≃ Fin m × Fin 2), let A := fun (b : Fin m → Fin 2) (i : Fin n) (j : Fin 3) => b (p (i,j)).1; let Z := fun a : Fin 3 → Fin 2 => ∏ j : Fin 3, if a j = 0 then (1 : ZMod 7) else 6; (∑ x : Fin m → Fin 2, (∏ i : Fin n, if x (p (i,0)).1 = 0 ∧ x (p (i,1)).1 = 0 ∧ x (p (i,2)).1 = 0 then (0 : ZMod 7) else 1)) = 6^n * (∑ b : Fin m → Fin 2, (∏ k : Fin m, if b k = 0 then (3 : ZMod 7) else 5) * (∏ i : Fin n, if Z (A b i) = 1 then (2 : ZMod 7) else 0)) := by
  intro n m p A Z
  rw [ha n m p, hf n m p]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have hz : (∏ j : Fin 3, (if (b (p (i,j)).1) = 0 ∨ (1 : Fin 2) = 0 then (1 : ZMod 7) else 6)) = Z (A b i) := by
    simp [Z, A]
  simp only [] at hz ⊢
  rw [hz]

end ValiantContract

#print axioms ValiantContract.t_185c90ad7e9d_of_rests
