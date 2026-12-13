import Mathlib

/-! CollisionCount (kbl lean/toolkit, README 2bc): reduction for hunt-desk row fe863b4f2785 (pnp hub; council run-1650, hunt/2026-12-13-1651, Celestia (Entropy) executor, no worker ask). Created with AI assistance.
English: q times the number of one-collision words on n+1 letters that put the colour c at both i and j (i < j)
equals the number of injective words on n letters. The accepted rest 2c4ffa4cf481 (at length n+1) turns the left side
into the count of words whose collision pair is exactly (i, j); with i < j that pair predicate is "x i = x j and x is
injective off j", which the accepted rest d372c59117bc counts as the injective words on n letters.
DMP frame (COUNT): two rests, one filter congruence (the conjunct i < j is true and drops out).
WHY-LINKS: the row's left side is rest 2c4ffa4cf481's left side at n+1; rest d372c59117bc's left side is that rest's
right side once i < j is discharged.
TICKS: two rewrites, one Finset.filter_congr, one simp.
BREAK: without i < j the pair predicate P x i j is empty (u < v fails) and the chain gives 0, not the injective count;
the row's hypothesis i < j is exactly what the simp step uses.
Bricks: the hub's rests 2c4ffa4cf481 and d372c59117bc (owner sub-ne-k), used here as hypotheses (the OG modules are not on the box);
the hand-in imports OG.Sccfa1a9120113cbffc65ff981ed6b7d2 and OG.S2e667ffad5cae0bdb7b081e082d06d12 and the og check is its gate. -/

theorem t_fe863b4f2785_of_rests
    (hA0 : ∀ (n q : ℕ) (i j : Fin n), i < j → ∀ c : Fin q, let P := fun (x : Fin n → Fin q) (u v : Fin n) => u < v ∧ x u = x v ∧ ∀ a b, a ≠ v → b ≠ v → a ≠ b → x a ≠ x b; q * (Finset.univ.filter fun x : Fin n → Fin q => (∃ u v, P x u v) ∧ x i = c ∧ x j = c).card = (Finset.univ.filter fun x : Fin n → Fin q => P x i j).card)
    (hB0 : ∀ n q : ℕ, ∀ i j : Fin (n+1), i < j → (Finset.univ.filter fun x : Fin (n+1) → Fin q => x i = x j ∧ ∀ a b, a ≠ j → b ≠ j → a ≠ b → x a ≠ x b).card = (Finset.univ.filter fun y : Fin n → Fin q => ∀ a b, a ≠ b → y a ≠ y b).card) :
    ∀ (n q : ℕ) (i j : Fin (n+1)), i < j → ∀ c : Fin q, let P := fun (x : Fin (n+1) → Fin q) (u v : Fin (n+1)) => u < v ∧ x u = x v ∧ ∀ a b, a ≠ v → b ≠ v → a ≠ b → x a ≠ x b; q * (Finset.univ.filter fun x : Fin (n+1) → Fin q => (∃ u v, P x u v) ∧ x i = c ∧ x j = c).card = (Finset.univ.filter fun y : Fin n → Fin q => ∀ a b, a ≠ b → y a ≠ y b).card := by
  intro n q i j hij c
  have hA := hA0 (n+1) q i j hij c
  have hB := hB0 n q i j hij
  simp only at hA ⊢
  rw [hA, ← hB]
  congr 1
  apply Finset.filter_congr
  intro x _
  simp [hij]

#print axioms t_fe863b4f2785_of_rests
