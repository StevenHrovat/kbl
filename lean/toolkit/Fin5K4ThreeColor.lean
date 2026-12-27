import Mathlib

/-!
# KBL Toolkit Brick 2nb: Fin-5 edge/adj 3-colourability glue + empty-graph break

Supports the affine edge-linear 3-colourability detector family on 5 vertices
(hub rows `9a62dbde9bd4`, `74a954afc86a`, parent question `154e93f2005b`).

Proves the encoding glue between the two hub statement shapes, and a break that
the empty edge set is 3-colourable. The K4 obstruction and ZMod-5 detector
existence are not settled here (lease search: anneal 779/1024, prior dead ends).

COUNT / WHY-LINKS / TICKS:
- COUNT: glue + break.
- WHY-LINKS: subtype edges ↔ symmetric adjacency.
- TICKS: `Is3ColorableEdges`, `Is3ColorableAdj`, `adjOfEdges`,
  `three_colorable_edge_iff_adj`, `break_empty_three_colorable`.
- BREAK FIRST: empty edges are 3-colourable under the constant colouring.
- WHERE doubt sits: side-3 detector matrices over `ZMod 5`.

Created with AI assistance (hunt/2026-12-27-0207).
-/

namespace KBL.Fin5K4ThreeColor

abbrev V := Fin 5
abbrev E := {p : V × V // p.1 < p.2}

def Is3ColorableEdges (x : E → Bool) : Prop :=
  ∃ c : V → Fin 3, ∀ e : E, x e = true → c e.1.1 ≠ c e.1.2

def Is3ColorableAdj (adj : V → V → Bool) : Prop :=
  ∃ c : V → Fin 3, ∀ u v : V, adj u v = true → c u ≠ c v

def adjOfEdges (x : E → Bool) : V → V → Bool :=
  fun u v =>
    if h : u < v then x ⟨(u, v), h⟩
    else if h : v < u then x ⟨(v, u), h⟩
    else false

theorem three_colorable_edge_iff_adj (x : E → Bool) :
    Is3ColorableEdges x ↔ Is3ColorableAdj (adjOfEdges x) := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun u v huv => ?_⟩
    by_cases h : u < v
    · have : x ⟨(u, v), h⟩ = true := by
        simpa [adjOfEdges, h] using huv
      exact hc _ this
    · by_cases h' : v < u
      · have : x ⟨(v, u), h'⟩ = true := by
          simpa [adjOfEdges, h, h'] using huv
        exact (hc _ this).symm
      · have : adjOfEdges x u v = false := by
          simp [adjOfEdges, h, h']
        simp [this] at huv
  · rintro ⟨c, hc⟩
    refine ⟨c, fun e he => ?_⟩
    have huv : adjOfEdges x e.1.1 e.1.2 = true := by
      have h : e.1.1 < e.1.2 := e.property
      simp [adjOfEdges, h, he]
    exact hc _ _ huv

theorem break_empty_three_colorable :
    Is3ColorableEdges (fun _ => false) := by
  refine ⟨fun _ => 0, ?_⟩
  intro e he
  cases he

theorem break_empty_adj_three_colorable :
    Is3ColorableAdj (fun _ _ => false) := by
  refine ⟨fun _ => 0, ?_⟩
  intro u v huv
  cases huv

end KBL.Fin5K4ThreeColor
