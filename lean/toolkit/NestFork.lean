import Mathlib

/-!
# Tagged-fork nesting, sufficiency slots (BFR 2011 shape; feeds pnp row e52687f35462)

English first: in the row's encoding, the outer level tags inner letters with g x = 2x+1 and
its own fork letters with f x = 2x. The fixed fork word A = [0,6,2,8,10,4] reaches B = [0,2,4]
in one triple-deletion step (slot zero: the f-image of (3,4,5)) and B reaches [] in one more
(slot one: the f-image of (0,1,2)). Any inner step S U u v lifts to an outer step on
p ++ u.map g, for every fixed prefix p. These are the sufficiency bricks only; the necessity
(peeling) direction of e52687f35462 is NOT proved here. Created with AI assistance.
-/

namespace NestFork

def T (x y z : ℕ) : Prop := (x = 0 ∧ y = 1 ∧ z = 2) ∨ (x = 3 ∧ y = 4 ∧ z = 5)
def f (x : ℕ) : ℕ := 2 * x
def g (x : ℕ) : ℕ := 2 * x + 1
def R (U : ℕ → ℕ → ℕ → Prop) (x y z : ℕ) : Prop :=
  (∃ a b c, T a b c ∧ x = f a ∧ y = f b ∧ z = f c) ∨ (∃ a b c, U a b c ∧ x = g a ∧ y = g b ∧ z = g c)
def S (P : ℕ → ℕ → ℕ → Prop) (u v : List ℕ) : Prop :=
  ∃ x y z : ℕ, P x y z ∧ ∃ a b c d : List ℕ, u = a ++ [x] ++ b ++ [y] ++ c ++ [z] ++ d ∧ v = a ++ c ++ b ++ d
def A : List ℕ := [0,6,2,8,10,4]
def B : List ℕ := [0,2,4]

/-- Slot zero: A reaches B by deleting the f-image (6,8,10) of T 3 4 5. -/
theorem slot_zero (U : ℕ → ℕ → ℕ → Prop) (w : List ℕ) :
    S (R U) (A ++ w) (B ++ w) := by
  refine ⟨6, 8, 10, Or.inl ⟨3, 4, 5, Or.inr ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩,
    [0], [2], [], [4] ++ w, ?_, ?_⟩ <;> simp [A, B]

/-- Slot one: B reaches the empty prefix by deleting the f-image (0,2,4) of T 0 1 2. -/
theorem slot_one (U : ℕ → ℕ → ℕ → Prop) (w : List ℕ) :
    S (R U) (B ++ w) w := by
  refine ⟨0, 2, 4, Or.inl ⟨0, 1, 2, Or.inl ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩,
    [], [], [], w, ?_, ?_⟩ <;> simp [B]

/-- Lift: an inner step under U becomes an outer step under R U on the g-tagged copy,
behind any fixed prefix p. -/
theorem lift (U : ℕ → ℕ → ℕ → Prop) (p u v : List ℕ) (h : S U u v) :
    S (R U) (p ++ u.map g) (p ++ v.map g) := by
  obtain ⟨x, y, z, hU, a, b, c, d, hu, hv⟩ := h
  refine ⟨g x, g y, g z, Or.inr ⟨x, y, z, hU, rfl, rfl, rfl⟩,
    p ++ a.map g, b.map g, c.map g, d.map g, ?_, ?_⟩ <;> subst hu hv <;> simp

end NestFork

#print axioms NestFork.slot_zero
#print axioms NestFork.slot_one
#print axioms NestFork.lift
