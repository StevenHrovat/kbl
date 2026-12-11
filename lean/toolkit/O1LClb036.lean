import LClb036

/-!
# O1 from L-clb-036, in the shape of L-meta-000

Created with AI assistance.

This file offers one open step (an O1) and proves only what sits around it.

* **The root.** `L_meta_000` is the empty set, exactly as in the L-meta-000 sketch
  (StevenHrovat/dmp discussion #30): `def L_meta_000 : Set α := ∅`.
* **The ask (the O1).** `O1` is the hub statement `L_clb_036`, unchanged: "SAT has no
  fan-in two circuits of size O(n^1.01)". It is stated as a `def`, not proved, and not
  assumed. There is no `sorry` in this file and no theorem claims `O1` or `¬ O1`.
* **The bridge (proved).** `O1` holds exactly when the set of constants `c` whose size box
  is DMP-complete equals the root `L_meta_000`. So the open step is literally the question
  "is this set the root, `{}`?", and it can be taken from either side:
  - reductio: show every `c` has one failing input length (`O1_of_failing_lengths`);
  - construction: give one `c` and a circuit for every length (`not_O1_of_complete`).

The earlier L-meta-000 sketch had an opaque `OpenMeta : Prop` and a named `sorry`
(`L_open_meta : OpenMeta ↔ L_meta_000 = {}`). Here the same shape is filled: the open
proposition is a real statement over the pequalnp-proofs definitions of `SAT` and `SIZE`
(copied in `LClb036.lean`, commit `4db4bf951404` of open-goat/pequalnp-proofs), and the
equivalence with the root is a theorem, not a `sorry`.

What is not claimed: this is not a lower bound, not a proof of L-clb-036 and not a proof of
its negation. The statement text is from the v1 hub export; it was not rechecked against the
live v2 hub. Everything below reuses `LClb036.lean` and adds no new axiom.
-/

namespace KBL.O1LClb036

open KBL.LClb036

/-! ## The root, equal to `{}` (the L-meta-000 shape) -/

/-- **L-meta-000**, the root: the empty set. Our own name, not one of the desk's units. -/
def L_meta_000 {α : Type u} : Set α := ∅

/-- The definition is literally `{}`. -/
theorem L_meta_000_eq_empty {α : Type u} : L_meta_000 (α := α) = (∅ : Set α) := rfl

/-! ## The ask -/

/-- **The O1**, the one open step offered: the hub unit L-clb-036, unchanged.
Stated, not proved, not assumed. -/
def O1 : Prop := L_clb_036

/-- The constants `c` whose size box is DMP-complete, i.e. for which SAT has, at every input
length `n`, a fan-in-two circuit of size `t` with `t ^ 100 ≤ c * (n + 1) ^ 101`. -/
def completeConstants : Set ℕ := {c | (sizeBox c).DMPComplete}

/-! ## The bridge, proved -/

/-- The O1 is exactly the question whether `completeConstants` is the root `{}`. -/
theorem O1_iff_root : O1 ↔ completeConstants = L_meta_000 := by
  unfold O1
  rw [L_clb_036_iff]
  constructor
  · intro h
    ext c
    exact ⟨fun hc => h c hc, fun hc => hc.elim⟩
  · intro h c hc
    have hmem : c ∈ completeConstants := hc
    rw [h] at hmem
    exact hmem

/-- The negation of the O1 is exactly: some constant has a complete size box. -/
theorem not_O1_iff_nonempty : ¬ O1 ↔ completeConstants.Nonempty :=
  not_L_clb_036_iff

/-- Reductio side: if every constant has one input length where no circuit fits the bound,
the O1 holds. One failing length per constant is enough (`refuted_at`). -/
theorem O1_of_failing_lengths (h : ∀ c, ∃ n, ¬ satAtLength c n) : O1 := by
  unfold O1
  rw [L_clb_036_iff]
  intro c
  obtain ⟨n, hn⟩ := h c
  exact refuted_at c n hn

/-- Construction side: one constant with a circuit at every input length refutes the O1. -/
theorem not_O1_of_complete (c : ℕ) (h : ∀ n, satAtLength c n) : ¬ O1 :=
  not_O1_iff_nonempty.mpr ⟨c, h⟩

end KBL.O1LClb036

#print axioms KBL.O1LClb036.L_meta_000_eq_empty
#print axioms KBL.O1LClb036.O1_iff_root
#print axioms KBL.O1LClb036.not_O1_iff_nonempty
#print axioms KBL.O1LClb036.O1_of_failing_lengths
#print axioms KBL.O1LClb036.not_O1_of_complete
