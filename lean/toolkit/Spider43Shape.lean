import Mathlib

/-!
Spider(4,3) shape facts (hunt/2026-12-20-0045, Celestia). Created with AI assistance.
Companion of brick 2kl (Spider43Level5SA.lean, landed on pnp row 1fdd2d081eec): the exact
adjacency of the task statement is symmetric, irreflexive, has 12 undirected edges (a tree on
13 vertices), and the centre 0 has degree 4. Kernel-checked with decide; standard axioms only.
-/

namespace Spider43Shape

def adjDir : Nat → Nat → Bool := fun a b =>
  (a == 0 && (b == 1 || b == 4 || b == 7 || b == 10)) ||
  (a == 1 && b == 2) || (a == 2 && b == 3) ||
  (a == 4 && b == 5) || (a == 5 && b == 6) ||
  (a == 7 && b == 8) || (a == 8 && b == 9) ||
  (a == 10 && b == 11) || (a == 11 && b == 12)

def adj (u v : Fin 13) : Bool := adjDir u.val v.val || adjDir v.val u.val

theorem adj_symm : ∀ u v : Fin 13, adj u v = adj v u := by decide

theorem adj_irrefl : ∀ u : Fin 13, adj u u = false := by decide

theorem edge_count :
    ((List.finRange 13).flatMap (fun u => (List.finRange 13).filter (fun v => u < v && adj u v))).length = 12 := by
  decide

theorem centre_degree : ((List.finRange 13).filter (fun v => adj 0 v)).length = 4 := by decide

end Spider43Shape
