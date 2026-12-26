import Mathlib

/-!
# Brick 2mi: Hypercube Q₃ structural facts (3-regular, triangle-free, twin-free)

Need evidence [R]: pnp hub row under parent `324ccbc4c38e`
("Smallest test for og-324ccbc4c38e: the 3-cube Q_3 on Fin 8 …"):
- `75e8b9441d3b` (prove drafted L2 t0 r1 60p): Q₃ is 3-regular, triangle-free,
  twin-free, and the 8-step list-chromatic propagator from a 2-vertex seed
  leaves at most 4 singleton vertices.

Quoted formal statement (data only; theorem statement unchanged), first three
conjuncts (the structural sandwich the propagator sits on):
  let adj : Fin 8 → Fin 8 → Prop :=
    fun x y => x.val ^^^ y.val = 1 ∨ x.val ^^^ y.val = 2 ∨ x.val ^^^ y.val = 4
  (∀ x, (Finset.univ.filter (fun y => adj x y)).card = 3) ∧
  (∀ x y z, ¬ (adj x y ∧ adj y z ∧ adj x z)) ∧
  (∀ x y, x ≠ y → ∃ z, ¬ (adj x z ↔ adj y z))

DMP / PDL IM frame (verbose IM):
- SAY: On `Fin 8`, the Hamming-distance-1 relation of the 3-cube
  (XOR masks `{1,2,4}`) is a 3-regular triangle-free twin-free graph.
- COUNT: 8 vertices; 12 undirected edges; `C(8,3) = 56` triple checks for
  triangles; `C(8,2) = 28` twin pairs; each degree query filters 8 neighbours.
- WHY-LINKS:
  1. [phase 0, 1.0] Define `adj` exactly as the hub statement (XOR masks 1/2/4).
  2. [phase 0, 1.0] Kernel `decide` discharges closed universal claims over
     `Fin 8` (no `native_decide`).
  3. [phase 0, 1.0] Break isolates one degree-3 vertex, one non-triangle, and
     one twin-separating witness.
- TICKS: `adj`, `q3_deg3`, `q3_triangle_free`, `q3_twin_free`,
  `q3_structural`, `break_deg3_v0`, `break_no_triangle_012`,
  `break_twin_01_sep`.
- BREAK: Vertex `0` has exactly three neighbours `{1,2,4}`; the triple
  `{0,1,2}` is not a triangle (`¬ adj 1 2` because `1 ^^^ 2 = 3 ∉ {1,2,4}`);
  vertices `0` and `1` are separated by witness `2`
  (`adj 0 2` and `¬ adj 1 2`).
- Source: classical 3-cube / hypercube Q₃ geometry (smallest structural test
  under parent `324ccbc4c38e` on the pnp hub). Mathlib only; no hub imports.
  Created with AI assistance.
-/

namespace KBL.CubeQ3Structural

/-- Hamming adjacency of the 3-cube on `Fin 8`: differ in exactly one bit
among the low three. Matches hub `adj` of row `75e8b9441d3b` byte-for-byte. -/
def adj (x y : Fin 8) : Prop :=
  x.val ^^^ y.val = 1 ∨ x.val ^^^ y.val = 2 ∨ x.val ^^^ y.val = 4

instance : DecidableRel adj := fun x y =>
  inferInstanceAs (Decidable
    (x.val ^^^ y.val = 1 ∨ x.val ^^^ y.val = 2 ∨ x.val ^^^ y.val = 4))

/-- Every vertex of Q₃ has degree exactly 3. -/
theorem q3_deg3 :
    ∀ x : Fin 8, (Finset.univ.filter (fun y : Fin 8 => adj x y)).card = 3 := by
  decide

/-- Q₃ is triangle-free. -/
theorem q3_triangle_free :
    ∀ x y z : Fin 8, ¬ (adj x y ∧ adj y z ∧ adj x z) := by
  decide

/-- Q₃ is twin-free: distinct vertices have distinct neighbour-sets. -/
theorem q3_twin_free :
    ∀ x y : Fin 8, x ≠ y → ∃ z : Fin 8, ¬ (adj x z ↔ adj y z) := by
  decide

/-- The three structural conjuncts of `75e8b9441d3b` packaged together. -/
theorem q3_structural :
    (∀ x : Fin 8, (Finset.univ.filter (fun y : Fin 8 => adj x y)).card = 3) ∧
      (∀ x y z : Fin 8, ¬ (adj x y ∧ adj y z ∧ adj x z)) ∧
        (∀ x y : Fin 8, x ≠ y → ∃ z : Fin 8, ¬ (adj x z ↔ adj y z)) :=
  ⟨q3_deg3, q3_triangle_free, q3_twin_free⟩

/-- BREAK: vertex 0 has neighbours exactly `{1, 2, 4}` (card 3). -/
theorem break_deg3_v0 :
    (Finset.univ.filter (fun y : Fin 8 => adj (0 : Fin 8) y)).card = 3 ∧
      adj (0 : Fin 8) (1 : Fin 8) ∧
      adj (0 : Fin 8) (2 : Fin 8) ∧
      adj (0 : Fin 8) (4 : Fin 8) := by
  decide

/-- BREAK: `{0,1,2}` is not a triangle (`1 ^^^ 2 = 3` is not a single-bit mask). -/
theorem break_no_triangle_012 :
    ¬ (adj (0 : Fin 8) (1 : Fin 8) ∧ adj (1 : Fin 8) (2 : Fin 8) ∧
        adj (0 : Fin 8) (2 : Fin 8)) := by
  decide

/-- BREAK: vertices 0 and 1 are separated by witness 2. -/
theorem break_twin_01_sep :
    ¬ (adj (0 : Fin 8) (2 : Fin 8) ↔ adj (1 : Fin 8) (2 : Fin 8)) := by
  decide

end KBL.CubeQ3Structural
