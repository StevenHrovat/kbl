/-! L-meta-000, reworked proposal: the definition only. Core Lean, no Mathlib.
The open step O1 is described in the proposal text, in plain English; no Lean statement is given for it. -/
namespace LMeta000

def Set (α : Type u) : Type u := α → Prop

instance : EmptyCollection (Set α) := ⟨fun _ => False⟩

/-- **L-meta-000**, equivalent to the empty set. -/
def L_meta_000 {α : Type u} : Set α := ∅

/-- The definition is literally `{}`. -/
theorem L_meta_000_eq_empty {α : Type u} : L_meta_000 (α := α) = (∅ : Set α) := rfl

end LMeta000

#print axioms LMeta000.L_meta_000_eq_empty
