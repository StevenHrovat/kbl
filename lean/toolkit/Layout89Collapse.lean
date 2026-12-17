import Mathlib

/-!
# Layout89Collapse: row 7f0e8d10ff24, the B reader's colour 0 is the blank (lean/toolkit/README 2fw)

Created with AI assistance (pnp/2026-12-17-0122, council run-0122-1217, Celestia).

Row 7f0e8d10ff24 ("Layout 89", piece 2 of 2, depth-2 cut, parent d2dacc79ccf0) asks for
the reader B to satisfy fit B ![0,1,1] ![0,0,0]. At colour 0 the rank is r 0 = 0 and p 0 = 0,
so both sums in the fit are empty, and B's colour-0 letters are the blank letters:
B (some 0,false) = B (none,false) and B (some 0,true) = B (none,true). A tool, not a proof of the row.
-/

namespace Layout89Collapse

theorem fitB_colour0 (B : Option (Fin 3) × Bool → Fin 3 → Fin 3 → ℤ) (u v : Fin 3 → ℤ)
    (a b : Fin 2 → Fin 3 → ℤ) (h : Fin 2 → ℤ)
    (hu : ∀ i j, B (none,true) i j = B (none,false) i j + u i * v j)
    (hc : ∀ i j,
      B (some 0,false) i j = B (none,false) i j +
        (∑ k : Fin 2, if k.val < (![0,1,1] : Fin 3 → ℕ) 0 then a k i * b k j else 0) ∧
      B (some 0,true) i j = B (some 0,false) i j +
        (u i + ∑ k : Fin 2, if (![0,0,0] : Fin 3 → ℕ) 0 ≤ k.val ∧ k.val < (![0,1,1] : Fin 3 → ℕ) 0
            then h k * a k i else 0) *
        (v j + ∑ k : Fin 2, if k.val < (![0,0,0] : Fin 3 → ℕ) 0 then h k * b k j else 0)) :
    B (some 0,false) = B (none,false) ∧ B (some 0,true) = B (none,true) := by
  have h1 : ∀ i j, B (some 0,false) i j = B (none,false) i j := by
    intro i j
    have := (hc i j).1
    simpa using this
  refine ⟨funext fun i => funext fun j => h1 i j, funext fun i => funext fun j => ?_⟩
  have h2 := (hc i j).2
  simp at h2
  rw [h2, h1 i j, hu i j]

end Layout89Collapse
