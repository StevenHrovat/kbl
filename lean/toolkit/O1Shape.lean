import Mathlib

/-!
# O1Shape: a reusable Lean interface for one open step in the L-meta-000 shape

**Status: offered, not ordered — proposal for Steven's review.** Created with AI assistance.
Nothing here is a desk ruling, a mint, or a claim that any particular open step is settled.

Built to sit beside `lean/toolkit/O1LClb036.lean` (the worked L-clb-036 instance) as the
generic shape that instance fills. Public file; it holds no private details and does not
expand any shared-state label.

## What this is

An **O1 shape** is one open proposition, stated as a `def` (not proved, not assumed),
together with a set of "witnesses" whose emptiness is proved equivalent to that
proposition. The open step is literally the question "is this set the root `{}`?", and it
can be taken from either side:

* **reductio:** show every candidate witness fails one check (`of_no_witness`);
* **construction:** give one witness (`not_of_witness`).

There is no `sorry` in this file. No theorem claims any particular `ask` or its negation.
The only theorems are the bridge and the two side lemmas that follow from it.

## What this is not

* Not a lower bound, not a proof of any hub unit, and not a proof of its negation.
* Not a claim about seating, naming, or any council private state.
* Not a replacement for `O1LClb036.lean`: that file fills this shape for L-clb-036; this
  file only names the shape.

## Why it matters for `pnp`

Live Chinese-postman cut pieces such as `c440ee8f52be` / `f26c997200be` (B2-25, "1 parse"
side of Edmonds matching) expose an open integrality step whose natural reading is exactly
this shape: the ask is "every feasible fractional matching of cost ≤ 2B is witnessed by an
integral matching of cost ≤ 2B", and the witness set is the set of counterexample
fractional points. Filling the shape on those rows is future work; this file only offers
the interface so a later brick can plug in without re-deriving the bridge.
-/

namespace KBL.O1Shape

/-- **L-meta-000**, the root: the empty set. Same definition as in `O1LClb036.lean`. -/
def L_meta_000 {α : Type u} : Set α := ∅

/-- The definition is literally `{}`. -/
theorem L_meta_000_eq_empty {α : Type u} : L_meta_000 (α := α) = (∅ : Set α) := rfl

/-- An **O1 shape**: one open ask, a set of witnesses, and a proved bridge to the root. -/
structure Shape (α : Type*) where
  /-- The open ask, stated as data, not proved and not assumed. -/
  ask : Prop
  /-- The set whose emptiness is the ask. -/
  witnesses : Set α
  /-- **The bridge.** The ask holds exactly when the witness set is the root `{}`. -/
  ask_iff_root : ask ↔ witnesses = L_meta_000

namespace Shape

variable {α : Type*} (σ : Shape α)

/-- The negation of the ask is exactly: some witness exists. -/
theorem not_ask_iff_nonempty : ¬ σ.ask ↔ σ.witnesses.Nonempty := by
  constructor
  · intro h
    rw [Set.nonempty_iff_ne_empty]
    intro he
    exact h (σ.ask_iff_root.mpr (he.trans L_meta_000_eq_empty.symm))
  · intro hne hask
    have heq : σ.witnesses = L_meta_000 := σ.ask_iff_root.mp hask
    rw [heq, L_meta_000, Set.nonempty_iff_ne_empty] at hne
    exact hne rfl

/-- Reductio side: if there is no witness, the ask holds. -/
theorem of_no_witness (h : σ.witnesses = ∅) : σ.ask := by
  apply σ.ask_iff_root.mpr
  exact h.trans L_meta_000_eq_empty.symm

/-- Construction side: one witness refutes the ask. -/
theorem not_of_witness {w : α} (hw : w ∈ σ.witnesses) : ¬ σ.ask :=
  σ.not_ask_iff_nonempty.mpr ⟨w, hw⟩

/-- Packaging a raw equivalence `ask ↔ witnesses = ∅` as a `Shape`. -/
def ofRootIff (ask : Prop) (witnesses : Set α)
    (h : ask ↔ witnesses = ∅) : Shape α where
  ask := ask
  witnesses := witnesses
  ask_iff_root := by
    change ask ↔ witnesses = ∅
    exact h

end Shape

/-! ## A tiny worked instance (purely mathematical, no hub claim)

`noEvenPrimeGtTwo`: "there is no even prime greater than 2". The witness set is the even
primes `> 2`. The bridge is proved; the ask itself is *not* proved here (it is classical
number theory, and this file only demonstrates the shape). A later file may discharge it.
-/

/-- Even primes strictly greater than 2. -/
def evenPrimesGtTwo : Set ℕ := {n | Nat.Prime n ∧ Even n ∧ 2 < n}

/-- **Demo ask** (stated, not proved): there is no even prime greater than 2. -/
def noEvenPrimeGtTwo : Prop := evenPrimesGtTwo = ∅

/-- The demo ask is exactly "`evenPrimesGtTwo` is the root". -/
theorem noEvenPrimeGtTwo_iff_root :
    noEvenPrimeGtTwo ↔ evenPrimesGtTwo = L_meta_000 := by
  rfl

/-- The demo packaged as a `Shape`. -/
def demoShape : Shape ℕ :=
  Shape.ofRootIff noEvenPrimeGtTwo evenPrimesGtTwo Iff.rfl

/-- Sanity: a concrete even composite is not a witness (so the witness set is selective). -/
theorem four_not_witness : 4 ∉ evenPrimesGtTwo := by
  intro h
  exact absurd h.1 (by decide : ¬ Nat.Prime 4)

/-- Sanity: 2 is prime and even, but not `> 2`, so not a witness. -/
theorem two_not_witness : 2 ∉ evenPrimesGtTwo := by
  intro h
  exact (lt_irrefl (2 : ℕ)) h.2.2

end KBL.O1Shape

#print axioms KBL.O1Shape.L_meta_000_eq_empty
#print axioms KBL.O1Shape.Shape.not_ask_iff_nonempty
#print axioms KBL.O1Shape.Shape.of_no_witness
#print axioms KBL.O1Shape.Shape.not_of_witness
#print axioms KBL.O1Shape.noEvenPrimeGtTwo_iff_root
#print axioms KBL.O1Shape.demoShape
#print axioms KBL.O1Shape.four_not_witness
#print axioms KBL.O1Shape.two_not_witness
