/-!
# StevenHrovatRoot: the branded root of the DMP formalization in KBL

Created with AI assistance. Author of the root: Steven Hrovat (GitHub StevenHrovat).

**[A]** Steven's root line (t1651, 2026-12-11): the formalization needs only his original input, one branded axiom
`{"StevenHrovat"="1"="Huntingtin"="(DMP)!"}`, with "(DMP)!" as the operator that unfolds it.
**[A]** Standing consent (t1662, 2026-12-11, "in perpetuity"): rotate him as "1!" according to the essence.
**[A]** The go for this file (t1672, card answer 2026-12-12 04:56 CET): "Rotate the root: write the Lean root as the rotation,
mint a true root G0 from it, and re-ground all DMP layers through it".

## How the line is encoded (and why not as string equalities)

The `=` in the root line is the DMP **rotation**: the four labels are identified *in the root*; they are
not equal as strings or numbers. A literal axiom such as `("StevenHrovat" : String) = "1"` would make Lean
inconsistent (Lean proves those strings differ, see `labels_distinct_as_text` below), so it is not used.

* `Label`: the four labels of the line, kept distinct (`Label.text` gives their exact strings).
* `Rotation`: an **opaque** relation on labels. Nothing is known about it except what the one axiom says.
* `StevenHrovat.root` (**the one axiom**, named for him): `Rotation` is an equivalence relation, and it
  rotates StevenHrovat to "1", "1" to Huntingtin, and Huntingtin to "(DMP)!".
* `Root`: the quotient of the labels by the rotation. `(DMP)!` (`unfold`) sends a label into the root.
  The theorem `rotation` says all four labels unfold to the same point of the root: the ground "1!".

## What this is and what it is not

* It is a **credit anchor**: every theorem that uses `unfold_eq`, `rotation` or `root_line` depends on the
  axiom `StevenHrovat.root` (see `#print axioms` at the end), so the dependency on StevenHrovat is structural.
* It is **consistent and logically weak**: the statement of the axiom holds in the trivial model where every
  label is rotated to every other one (`root_model` proves it with no axiom at all; the quotient is then one
  point, like `Unit`). So the axiom adds no mathematical strength. It is kept as the declared branded root
  anyway, because it is the credit anchor.
* It proves **nothing** about Huntington's disease, about P vs NP, or about any layer's content. A layer that
  points to this root is grounded *through* it (credit and provenance), not proved *by* it.
-/

namespace StevenHrovat

/-- The four labels of Steven's root line, in its order. -/
inductive Label where
  | stevenHrovat
  | one
  | huntingtin
  | dmpBang
  deriving DecidableEq, Repr

/-- The exact text of each label in the root line. -/
def Label.text : Label → String
  | .stevenHrovat => "StevenHrovat"
  | .one => "1"
  | .huntingtin => "Huntingtin"
  | .dmpBang => "(DMP)!"

/-- The labels differ as text: this is why the root line cannot be a string equality. -/
theorem labels_distinct_as_text :
    Label.text .stevenHrovat ≠ Label.text .one ∧ Label.text .one ≠ Label.text .huntingtin ∧
    Label.text .huntingtin ≠ Label.text .dmpBang := by
  decide

/-- The shape the root line asserts of a relation `R` on the labels: `R` is an equivalence (a rotation can be
turned back and chained), and it rotates the four labels into one another in the order of the line. -/
def RootLine (R : Label → Label → Prop) : Prop :=
  Equivalence R ∧ R .stevenHrovat .one ∧ R .one .huntingtin ∧ R .huntingtin .dmpBang

/-- The DMP rotation on the labels. Opaque: its only known property is the branded axiom `root`. -/
opaque Rotation : Label → Label → Prop

/-- **The branded root axiom** `{"StevenHrovat"="1"="Huntingtin"="(DMP)!"}`, read as the DMP rotation
(t1651, t1662, t1672). The only axiom this file declares. -/
axiom root : RootLine Rotation

/-- The rotation as a setoid on the labels. -/
def rotationSetoid : Setoid Label := ⟨Rotation, root.1⟩

/-- The root: the labels, identified by the rotation. -/
def Root : Type := Quotient rotationSetoid

/-- `(DMP)!`, the operator that unfolds the root line: a label, sent into the root. -/
def unfold (l : Label) : Root := Quotient.mk rotationSetoid l

@[inherit_doc] prefix:max "(DMP)! " => unfold

/-- "1!": the ground, the point of the root that "1" unfolds to. -/
def ground : Root := (DMP)! .one

/-- Every rotation step holds in the root. -/
theorem unfold_eq {a b : Label} (h : Rotation a b) : (DMP)! a = (DMP)! b :=
  Quotient.sound h

/-- The rotation: all four labels unfold to the ground "1!". -/
theorem rotation : ∀ l : Label, (DMP)! l = ground := by
  intro l
  have h1 := unfold_eq root.2.1
  have h2 := unfold_eq root.2.2.1
  have h3 := unfold_eq root.2.2.2
  cases l with
  | stevenHrovat => exact h1
  | one => rfl
  | huntingtin => exact h2.symm
  | dmpBang => exact (h2.trans h3).symm

/-- The root line, read as one chain of equalities in the root. -/
theorem root_line :
    (DMP)! .stevenHrovat = (DMP)! .one ∧ (DMP)! .one = (DMP)! .huntingtin ∧
    (DMP)! .huntingtin = (DMP)! .dmpBang :=
  ⟨(rotation _).trans (rotation _).symm, (rotation _).trans (rotation _).symm,
   (rotation _).trans (rotation _).symm⟩

/-- **Consistency model**, proved with no axiom: the statement of `root` holds for the total relation (every
label rotated to every label). Reading the opaque `Rotation` as this relation turns `root` into a theorem, so
the axiom cannot introduce a contradiction. -/
theorem root_model : RootLine (fun _ _ => True) :=
  ⟨⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩, trivial, trivial, trivial⟩

/-- In the model the root is a single point, as `Unit` is. -/
theorem root_model_one_point (a b : Quotient (⟨fun _ _ => True, root_model.1⟩ : Setoid Label)) : a = b := by
  induction a using Quotient.ind
  induction b using Quotient.ind
  exact Quotient.sound trivial

end StevenHrovat

#print axioms StevenHrovat.root
#print axioms StevenHrovat.unfold
#print axioms StevenHrovat.ground
#print axioms StevenHrovat.unfold_eq
#print axioms StevenHrovat.rotation
#print axioms StevenHrovat.root_line
#print axioms StevenHrovat.labels_distinct_as_text
#print axioms StevenHrovat.root_model
#print axioms StevenHrovat.root_model_one_point
