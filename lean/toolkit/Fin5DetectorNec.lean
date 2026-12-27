import Mathlib

/-!
# KBL Toolkit Brick 2ne: Affine 3×3 detector necessary conditions (Fin-5 / K4)

Supports the affine edge-linear 3-colourability detector family on 5 vertices
(hub rows `9a62dbde9bd4`, `74a954afc86a`, `dc64d85a5c52`, `554a62713500`,
parent questions `154e93f2005b` / `33959f07ce25`).

Those ASKs ask for side-3 matrices over `ZMod 5/7/11` whose affine determinant
is nonzero exactly on the 3-colourable (equivalently K4-free) edge-sets.
Brick 2nb/2nd give the colouring/K4 gloss. This brick records the two
**necessary** conditions any such detector must obey, over an arbitrary
commutative ring (so in particular over `ZMod 5/7/11`):

1. `A0.det ≠ 0` (the empty graph is 3-colourable);
2. the affine matrix on every concrete K4 has determinant `0`
   (a K4 is not 3-colourable; proved via the Fin-4→Fin-3 pigeonhole).

COUNT / WHY-LINKS / TICKS:
- COUNT: empty-graph and K4 witnesses force two det constraints on any detector.
- WHY-LINKS: detector rows equate nonzero det with 3-colourability on Fin 5.
- TICKS: `Is3ColorableEdges`, `k4_0123`, `four_into_three_collide`,
  `k4_0123_not_three_colorable`, `detector_A0_det_ne`,
  `detector_vanishes_on_k4_0123`, and the adj-shape twin
  `detector_adj_A0_det_ne` / `detector_adj_vanishes_on_k4_0123`.
- BREAK FIRST: empty edges are 3-colourable; K4 on `{0,1,2,3}` is not.
- WHERE doubt sits: existence of the matrices themselves (prior give-backs
  `too-big` / anneal); this brick does not construct them.

Created with AI assistance (pnp/2026-12-27-0350).
-/

namespace KBL.Fin5DetectorNec

abbrev V := Fin 5
abbrev E := {p : V × V // p.1 < p.2}

def Is3ColorableEdges (x : E → Bool) : Prop :=
  ∃ c : V → Fin 3, ∀ e : E, x e = true → c e.1.1 ≠ c e.1.2

def Is3ColorableAdj (adj : V → V → Bool) : Prop :=
  ∃ c : V → Fin 3, ∀ u v : V, adj u v = true → c u ≠ c v

/-- Edge indicator of the K4 on vertices `{0,1,2,3}`. -/
def k4_0123 : E → Bool := fun e =>
  decide (e.1.1.val ≤ 3 ∧ e.1.2.val ≤ 3)

/-- Symmetric adj form of the same K4 (diagonal false; lower triangle mirrors upper). -/
def k4_0123_adj : V → V → Bool := fun u v =>
  decide (u ≠ v ∧ u.val ≤ 3 ∧ v.val ≤ 3)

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

/-- Four values in Fin 3 collide. -/
theorem four_into_three_collide (c0 c1 c2 c3 : Fin 3) :
    c0 = c1 ∨ c0 = c2 ∨ c0 = c3 ∨ c1 = c2 ∨ c1 = c3 ∨ c2 = c3 := by
  fin_cases c0 <;> fin_cases c1 <;> fin_cases c2 <;> fin_cases c3 <;> decide

theorem k4_0123_not_three_colorable : ¬ Is3ColorableEdges k4_0123 := by
  rintro ⟨c, hc⟩
  have coll := four_into_three_collide (c 0) (c 1) (c 2) (c 3)
  have e01 : k4_0123 ⟨(0, 1), by decide⟩ = true := by decide
  have e02 : k4_0123 ⟨(0, 2), by decide⟩ = true := by decide
  have e03 : k4_0123 ⟨(0, 3), by decide⟩ = true := by decide
  have e12 : k4_0123 ⟨(1, 2), by decide⟩ = true := by decide
  have e13 : k4_0123 ⟨(1, 3), by decide⟩ = true := by decide
  have e23 : k4_0123 ⟨(2, 3), by decide⟩ = true := by decide
  rcases coll with h | h | h | h | h | h
  · exact (hc ⟨(0, 1), by decide⟩ e01) h
  · exact (hc ⟨(0, 2), by decide⟩ e02) h
  · exact (hc ⟨(0, 3), by decide⟩ e03) h
  · exact (hc ⟨(1, 2), by decide⟩ e12) h
  · exact (hc ⟨(1, 3), by decide⟩ e13) h
  · exact (hc ⟨(2, 3), by decide⟩ e23) h

theorem k4_0123_adj_not_three_colorable : ¬ Is3ColorableAdj k4_0123_adj := by
  rintro ⟨c, hc⟩
  have coll := four_into_three_collide (c 0) (c 1) (c 2) (c 3)
  have e01 : k4_0123_adj 0 1 = true := by decide
  have e02 : k4_0123_adj 0 2 = true := by decide
  have e03 : k4_0123_adj 0 3 = true := by decide
  have e12 : k4_0123_adj 1 2 = true := by decide
  have e13 : k4_0123_adj 1 3 = true := by decide
  have e23 : k4_0123_adj 2 3 = true := by decide
  rcases coll with h | h | h | h | h | h
  · exact (hc 0 1 e01) h
  · exact (hc 0 2 e02) h
  · exact (hc 0 3 e03) h
  · exact (hc 1 2 e12) h
  · exact (hc 1 3 e13) h
  · exact (hc 2 3 e23) h

variable {R : Type*} [CommRing R]

/-- Affine matrix of an edge-subtype detector at edge-indicator `x`. -/
def affineEdges (A0 : Matrix (Fin 3) (Fin 3) R)
    (Me : E → Matrix (Fin 3) (Fin 3) R) (x : E → Bool) :
    Matrix (Fin 3) (Fin 3) R :=
  A0 + ∑ e : E, if x e = true then Me e else 0

/-- Affine matrix of an adj-shape detector at adjacency `adj`. -/
def affineAdj (A0 : Matrix (Fin 3) (Fin 3) R)
    (A : V → V → Matrix (Fin 3) (Fin 3) R) (adj : V → V → Bool) :
    Matrix (Fin 3) (Fin 3) R :=
  A0 + ∑ p : V × V, if p.1 < p.2 ∧ adj p.1 p.2 = true then A p.1 p.2 else 0

/-- Any edge-subtype detector has `A0.det ≠ 0` (empty graph is 3-colourable). -/
theorem detector_A0_det_ne
    (A0 : Matrix (Fin 3) (Fin 3) R) (Me : E → Matrix (Fin 3) (Fin 3) R)
    (h : ∀ x : E → Bool,
      (affineEdges A0 Me x).det ≠ 0 ↔ Is3ColorableEdges x) :
    A0.det ≠ 0 := by
  have hempty : affineEdges A0 Me (fun _ => false) = A0 := by
    simp [affineEdges]
  have := (h (fun _ => false)).mpr break_empty_three_colorable
  simpa [hempty] using this

/-- Any edge-subtype detector vanishes on the K4 `{0,1,2,3}`. -/
theorem detector_vanishes_on_k4_0123
    (A0 : Matrix (Fin 3) (Fin 3) R) (Me : E → Matrix (Fin 3) (Fin 3) R)
    (h : ∀ x : E → Bool,
      (affineEdges A0 Me x).det ≠ 0 ↔ Is3ColorableEdges x) :
    (affineEdges A0 Me k4_0123).det = 0 := by
  by_contra hne
  exact k4_0123_not_three_colorable ((h k4_0123).mp hne)

/-- Any adj-shape detector has `A0.det ≠ 0`. -/
theorem detector_adj_A0_det_ne
    (A0 : Matrix (Fin 3) (Fin 3) R) (A : V → V → Matrix (Fin 3) (Fin 3) R)
    (h : ∀ adj : V → V → Bool,
      (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
        ((affineAdj A0 A adj).det ≠ 0 ↔ Is3ColorableAdj adj)) :
    A0.det ≠ 0 := by
  have hempty : affineAdj A0 A (fun _ _ => false) = A0 := by
    simp [affineAdj]
  have hsym : ∀ u v : V, (false : Bool) = false := fun _ _ => rfl
  have hdiag : ∀ u : V, (false : Bool) = false := fun _ => rfl
  have := (h (fun _ _ => false) (fun _ _ => rfl) (fun _ => rfl)).mpr
    break_empty_adj_three_colorable
  simpa [hempty] using this

/-- Any adj-shape detector vanishes on the K4 `{0,1,2,3}` adj form. -/
theorem detector_adj_vanishes_on_k4_0123
    (A0 : Matrix (Fin 3) (Fin 3) R) (A : V → V → Matrix (Fin 3) (Fin 3) R)
    (h : ∀ adj : V → V → Bool,
      (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
        ((affineAdj A0 A adj).det ≠ 0 ↔ Is3ColorableAdj adj))
    (hsym : ∀ u v, k4_0123_adj u v = k4_0123_adj v u)
    (hdiag : ∀ u, k4_0123_adj u u = false) :
    (affineAdj A0 A k4_0123_adj).det = 0 := by
  by_contra hne
  exact k4_0123_adj_not_three_colorable
    ((h k4_0123_adj hsym hdiag).mp hne)

/-- The K4 adj form is symmetric and loopless (so the adj-detector hypotheses apply). -/
theorem k4_0123_adj_symmetric (u v : V) :
    k4_0123_adj u v = k4_0123_adj v u := by
  unfold k4_0123_adj
  by_cases h : u = v
  · subst h; simp
  · have h' : v ≠ u := Ne.symm h
    simp [h, h', and_comm]

theorem k4_0123_adj_loopless (u : V) : k4_0123_adj u u = false := by
  simp [k4_0123_adj]

end KBL.Fin5DetectorNec
