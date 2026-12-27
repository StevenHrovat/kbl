import Mathlib

/-!
# KBL Toolkit Brick 2nd: Fin-5 K4 forbids 3 colours (detector family)

Supports the affine edge-linear 3-colourability detector family on 5 vertices
(hub rows `9a62dbde9bd4`, `74a954afc86a`, `dc64d85a5c52`, `554a62713500`,
parent questions `154e93f2005b` / `33959f07ce25`).

Proves that the K4 edge-sets on `{0,1,2,3}` and on `{1,2,3,4}` are not
3-colourable, and that any edge-set containing the six K4 edges on
`{0,1,2,3}` is not 3-colourable. Together with brick 2nb
(`Fin5K4ThreeColor`, edge↔adj glue) this is the negative half of the
"3-colourable (equivalently K4-free)" gloss those ASKs quote.

COUNT / WHY-LINKS / TICKS:
- COUNT: pigeonhole on Fin 4 → Fin 3 + two concrete K4 breaks + containment lemma.
- WHY-LINKS: detector rows equate K4-free with 3-colourable on Fin 5.
- TICKS: `four_into_three_collide`, `k4_0123_not_three_colorable`,
  `k4_1234_not_three_colorable`, `not_three_colorable_of_contains_k4_0123`.
- BREAK FIRST: empty edges remain 3-colourable (re-stated for this namespace).
- WHERE doubt sits: existence of side-3 detector matrices over `ZMod 5/7/11`
  (prior anneal / give-backs `too-big`); full Fin-5 equivalence not claimed here.

Created with AI assistance (hunt/2026-12-27-0321).
-/

namespace KBL.Fin5K4FreeColor

abbrev V := Fin 5
abbrev E := {p : V × V // p.1 < p.2}

def Is3ColorableEdges (x : E → Bool) : Prop :=
  ∃ c : V → Fin 3, ∀ e : E, x e = true → c e.1.1 ≠ c e.1.2

/-- Edge indicator of the K4 on vertices `{0,1,2,3}`. -/
def k4_0123 : E → Bool := fun e =>
  decide (e.1.1.val ≤ 3 ∧ e.1.2.val ≤ 3)

/-- Edge indicator of the K4 on vertices `{1,2,3,4}`. -/
def k4_1234 : E → Bool := fun e =>
  decide (e.1.1.val ≥ 1 ∧ e.1.2.val ≥ 1)

theorem break_empty_three_colorable :
    Is3ColorableEdges (fun _ => false) := by
  refine ⟨fun _ => 0, ?_⟩
  intro e he
  cases he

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

theorem k4_1234_not_three_colorable : ¬ Is3ColorableEdges k4_1234 := by
  rintro ⟨c, hc⟩
  have coll := four_into_three_collide (c 1) (c 2) (c 3) (c 4)
  have e12 : k4_1234 ⟨(1, 2), by decide⟩ = true := by decide
  have e13 : k4_1234 ⟨(1, 3), by decide⟩ = true := by decide
  have e14 : k4_1234 ⟨(1, 4), by decide⟩ = true := by decide
  have e23 : k4_1234 ⟨(2, 3), by decide⟩ = true := by decide
  have e24 : k4_1234 ⟨(2, 4), by decide⟩ = true := by decide
  have e34 : k4_1234 ⟨(3, 4), by decide⟩ = true := by decide
  rcases coll with h | h | h | h | h | h
  · exact (hc ⟨(1, 2), by decide⟩ e12) h
  · exact (hc ⟨(1, 3), by decide⟩ e13) h
  · exact (hc ⟨(1, 4), by decide⟩ e14) h
  · exact (hc ⟨(2, 3), by decide⟩ e23) h
  · exact (hc ⟨(2, 4), by decide⟩ e24) h
  · exact (hc ⟨(3, 4), by decide⟩ e34) h

/-- Any edge-set containing the six K4 edges on `{0,1,2,3}` is not 3-colourable. -/
theorem not_three_colorable_of_contains_k4_0123
    (x : E → Bool)
    (h01 : x ⟨(0, 1), by decide⟩ = true)
    (h02 : x ⟨(0, 2), by decide⟩ = true)
    (h03 : x ⟨(0, 3), by decide⟩ = true)
    (h12 : x ⟨(1, 2), by decide⟩ = true)
    (h13 : x ⟨(1, 3), by decide⟩ = true)
    (h23 : x ⟨(2, 3), by decide⟩ = true) :
    ¬ Is3ColorableEdges x := by
  rintro ⟨c, hc⟩
  have coll := four_into_three_collide (c 0) (c 1) (c 2) (c 3)
  rcases coll with h | h | h | h | h | h
  · exact (hc _ h01) h
  · exact (hc _ h02) h
  · exact (hc _ h03) h
  · exact (hc _ h12) h
  · exact (hc _ h13) h
  · exact (hc _ h23) h

end KBL.Fin5K4FreeColor
