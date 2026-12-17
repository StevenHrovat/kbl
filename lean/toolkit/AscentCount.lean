import Mathlib

/-! AscentCount (kbl lean/toolkit, pnp/2026-12-17-1731, Celestia). Created with AI assistance.
English: the ascent count of an integer list pair-zip equals the count of positive neighbour differences
(x < y iff 0 < y - x), and the glue that turns rests for "neighbour differences" (hub 0bf53314aa0e) and
"count of positive entries" (hub b231c06ca4d5) into the ascent-count row 6016836ac9a1, with the model
(ComputableInPolyTime, encodeList encodeInt, Nat.bits) abstracted as CP, E, bits.
BREAK: the hub hand-in needs both rests as OG imports, and the local judge does not build them (Lesson 82/84). -/

theorem ascent_count_eq (l l' : List ℤ) :
    (l.zip l').countP (fun p => decide (p.1 < p.2)) =
      (List.zipWith (fun x y => y - x) l l').countP (fun x => decide (0 < x)) := by
  induction l generalizing l' with
  | nil => simp
  | cons a t ih =>
    cases l' with
    | nil => simp
    | cons b u => simp [List.countP_cons, ih]

theorem ascent_glue {α : Type} (CP : (α → List Bool) → Prop) (E : List ℤ → List Bool) (bits : ℕ → List Bool)
    (r1 : ∀ f : α → List ℤ, CP (fun a => E (f a)) → CP (fun a => E (List.zipWith (fun x y => y - x) (f a) (f a).tail)))
    (r2 : ∀ f : α → List ℤ, CP (fun a => E (f a)) → CP (fun a => bits ((f a).countP (fun x => decide (0 < x)))))
    (f : α → List ℤ) (hf : CP (fun a => E (f a))) :
    CP (fun a => bits (((f a).zip (f a).tail).countP (fun p => decide (p.1 < p.2)))) := by
  have h1 := r1 f hf
  have h2 := r2 (fun a => List.zipWith (fun x y => y - x) (f a) (f a).tail) h1
  have e : (fun a => bits (((f a).zip (f a).tail).countP (fun p => decide (p.1 < p.2)))) =
      (fun a => bits ((List.zipWith (fun x y => y - x) (f a) (f a).tail).countP (fun x => decide (0 < x)))) := by
    funext a
    rw [ascent_count_eq]
  rw [e]
  exact h2

#print axioms ascent_count_eq
#print axioms ascent_glue
