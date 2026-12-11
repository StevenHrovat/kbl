import Mathlib.Computability.Language
import Mathlib.Data.Nat.Bits

/-!
# L-clb-036: the hub statement, and the vBox duality as a reading

Three layers, kept apart.

* **Layer A.** The hub statement `L_clb_036`, stated and not proved. Hub text, from the
  v1 export (the live v2 hash was not rechecked): "SAT has no fan-in two circuits of
  size O(n^1.01)". The formula below is that statement. It is not changed here.
* **Layer B.** A through-line reading of that statement as a vBox. For each constant `c`
  the box `sizeBox c` has one tick per input length `n`. The claim at tick `n` is that
  SAT at length `n` has a fan-in-two circuit within the size bound for `c`. This layer
  is proved.
* **Layer C. Parked reading. Unsourced. Not a theorem and not a PIQ.** Reflection
  positivity at the DB. No definition of it is given in this file, and no proposition
  about it is stated. No implication between this reading and `L_clb_036` is stated.

## Where the definitions come from

`SAT` and `SIZE` are the definitions of `open-goat/pequalnp-proofs` at commit
`4db4bf951404b36631eab8311508cfb712268273` (`lean/PEqualNP/Defs/Search.lean` through
`SAT`, and `lean/PEqualNP/Defs/CircuitLowerBounds.lean` from `GateOp` through `SIZE`).
Their bodies are copied below and match that commit. They are not imported: `Search.lean`
imports `PEqualNP.Defs.ProofComplexity` for the Res(lin) section after `SAT`, which this
statement does not use, and the pequalnp project is not a dependency of this toolkit.
`Circuit.depths`, `Circuit.depth`, and everything after `SIZE` in the circuit file
(P/poly, AC0, threshold circuits, Turing bounds) are omitted for the same reason.
`Mathlib.Computability.Language` and `Mathlib.Data.Nat.Bits` are the imports those
copied definitions use.

## What was not imported

`Arsenal.Observable` (`box_complete_iff`, `refuted_by_tick`) and `Arsenal.Rotation.Box`
(`DMPComplete`) live in `StevenHrovat/im` `arsenal/`, pinned by the gravity formalization
at Mathlib v4.34.0, and `Observable.lean` also imports `Arsenal.FullTurn` and
`Arsenal.R136a1`. This toolkit file is checked on Lean 4.36.0, and the repo's lake
library `ODP` is prelude-only. That dependency does not come in cleanly, so the
equivalences below are proved directly. `TickBox.DMPComplete` is the successor-tick
case of `Box.DMPComplete` at start `0` (the state after `n` ticks is `n`). `refuted_at`
is the `refuted_by_tick` argument: one tick whose claim fails refutes the box.
-/

namespace PEqualNP.CircuitLowerBounds

/-- The operation of a gate. -/
inductive GateOp where
  /-- AND of all inputs (`true` on no inputs). -/
  | and
  /-- OR of all inputs (`false` on no inputs). -/
  | or
  /-- NOT of the first input. Further inputs are ignored; on no inputs it is `true`. -/
  | not
  /-- MOD `m`: `true` exactly when the number of true inputs is divisible by `m`. -/
  | mod (m : ℕ)
  /-- MAJORITY: `true` exactly when at least half of the inputs are true. -/
  | maj

/-- The value of a gate operation on the list of its input values. -/
def GateOp.eval : GateOp → List Bool → Bool
  | GateOp.and, l => l.all id
  | GateOp.or, l => l.any id
  | GateOp.not, l => !(l.headD false)
  | GateOp.mod m, l => decide (l.count true % m = 0)
  | GateOp.maj, l => decide (l.length ≤ 2 * l.count true)

/-- A gate: an operation and the wires it reads, in order, repetitions allowed. -/
structure Gate where
  /-- The operation. -/
  op : GateOp
  /-- The indices of the wires it reads. -/
  inputs : List ℕ

/-- A circuit: its gates in evaluation order and the index of its output wire. -/
structure Circuit where
  /-- The gates. Gate number `j` (from `0`) produces wire `(input length) + j`. -/
  gates : List Gate
  /-- The index of the output wire. -/
  output : ℕ

/-- The values of all wires of `C` on input `x`: the bits of `x`, then one value per gate. -/
def Circuit.wires (C : Circuit) (x : List Bool) : List Bool :=
  C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

/-- The value of `C` on input `x`: the value of its output wire (`false` if there is none). -/
def Circuit.eval (C : Circuit) (x : List Bool) : Bool :=
  (C.wires x).getD C.output false

/-- The size of a circuit: its number of gates. Input wires are not counted. -/
def Circuit.size (C : Circuit) : ℕ :=
  C.gates.length

/-- `C` decides `L` on inputs of length `n`. -/
def Circuit.Decides (C : Circuit) (L : Language Bool) (n : ℕ) : Prop :=
  ∀ x : List Bool, x.length = n → (C.eval x = true ↔ x ∈ L)

/-- SIZE(s): the languages decided, at every input length `n`, by a circuit of AND, OR and NOT
gates of fan-in at most two with at most `s n` gates. One circuit per length, no uniformity. -/
def SIZE (s : ℕ → ℕ) : Set (Language Bool) :=
  {L | ∀ n, ∃ C : Circuit,
    (∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      g.inputs.length ≤ 2) ∧
    C.size ≤ s n ∧ C.Decides L n}

end PEqualNP.CircuitLowerBounds

namespace PEqualNP.Search

/-- A literal: a variable (a natural number) and a polarity, `true` for the variable itself,
`false` for its negation. -/
abbrev Literal : Type := ℕ × Bool

/-- A clause: the disjunction of its literals. -/
abbrev Clause : Type := List Literal

/-- A CNF formula: the conjunction of its clauses. -/
abbrev CNF : Type := List Clause

/-- An assignment of a truth value to every variable. -/
abbrev Assignment : Type := ℕ → Bool

/-- The value of a literal under an assignment: true when the variable's value equals the
literal's polarity. -/
def Literal.eval (σ : Assignment) (l : Literal) : Bool :=
  σ l.1 == l.2

/-- The value of a clause: true when some literal of it is true. -/
def Clause.eval (σ : Assignment) (c : Clause) : Bool :=
  c.any (Literal.eval σ)

/-- The value of a CNF formula: true when every clause of it is true. -/
def CNF.eval (σ : Assignment) (φ : CNF) : Bool :=
  φ.all (Clause.eval σ)

/-- A CNF formula is satisfiable when some assignment makes it true. -/
def Satisfiable (φ : CNF) : Prop :=
  ∃ σ : Assignment, CNF.eval σ φ = true

/-- A formula is a k-CNF when every clause has at most `k` literals. -/
def IsKCNF (k : ℕ) (φ : CNF) : Prop :=
  ∀ c ∈ φ, c.length ≤ k

/-- The binary encoding of a literal `(i, b)`. The string is read in pairs of bits: a pair
`[true, d]` is a digit `d`, `[false, true]` ends a literal, `[false, false]` ends a clause. A
literal is its polarity as a digit, then the binary digits of `i` (least significant first, no
leading zeros, so `0` has no digits; `Nat.bits`), then the end-of-literal pair. -/
def encodeLiteral (l : Literal) : List Bool :=
  [true, l.2] ++ (l.1.bits.flatMap fun d => [true, d]) ++ [false, true]

/-- The binary encoding of a clause: its literals in order, then the end-of-clause pair. -/
def encodeClause (c : Clause) : List Bool :=
  c.flatMap encodeLiteral ++ [false, false]

/-- The binary encoding of a CNF formula: its clauses in order. Its length is a constant times
the number of literals and clauses plus the total number of binary digits of the variables,
so it is the usual size of a formula up to a constant factor. -/
def encodeCNF (φ : CNF) : List Bool :=
  φ.flatMap encodeClause

/-- SAT: the binary strings that encode a satisfiable CNF formula. -/
def SAT : Language Bool :=
  {x | ∃ φ : CNF, encodeCNF φ = x ∧ Satisfiable φ}

end PEqualNP.Search

namespace KBL.LClb036

open PEqualNP.CircuitLowerBounds
open PEqualNP.Search

/-! ## Layer A. The hub statement, stated and not proved -/

/-- SAT has no fan-in two circuits of size O(n^1.01).

Layer A, the hub unit `L-clb-036`, stated and not proved. The formula is the v1 export
text, unchanged: `not exists (s : Nat -> Nat) (c : Nat), (forall n : Nat, s n ^ 100 <=
c * (n + 1) ^ 101) and SAT in SIZE s`. -/
def L_clb_036 : Prop :=
  ¬ ∃ (s : ℕ → ℕ) (c : ℕ),
    (∀ n : ℕ, s n ^ 100 ≤ c * (n + 1) ^ 101) ∧ SAT ∈ SIZE s

/-! ## Layer B. The through-line reading

`sizeBox c` has one tick per input length. The claim at tick `n` is: SAT at length `n`
has a fan-in-two circuit within the size bound for the constant `c`. -/

/-- Claim at tick `n` for the constant `c`: some fan-in-two circuit decides SAT on inputs
of length `n`, and that circuit's size `t` satisfies `t ^ 100 ≤ c * (n + 1) ^ 101`. -/
def satAtLength (c n : ℕ) : Prop :=
  ∃ C : Circuit,
    (∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      g.inputs.length ≤ 2) ∧
    C.size ^ 100 ≤ c * (n + 1) ^ 101 ∧
    C.Decides SAT n

/-- A box with one claim per tick. `DMPComplete` means the claim holds at every tick.
This is the case of `Arsenal.Rotation.Box.DMPComplete` in which the states are the input
lengths, the step is successor, and the start is `0`. -/
structure TickBox where
  claim : ℕ → Prop

/-- The box is DMP-complete when its claim holds at every tick. -/
def TickBox.DMPComplete (B : TickBox) : Prop := ∀ n, B.claim n

/-- The size box for the constant `c`: tick `n` claims `satAtLength c n`. -/
def sizeBox (c : ℕ) : TickBox where
  claim := satAtLength c

/-- The size box is DMP-complete exactly when the claim holds at every input length. -/
theorem sizeBox_complete_iff (c : ℕ) :
    (sizeBox c).DMPComplete ↔ ∀ n, satAtLength c n := Iff.rfl

/-- One failing tick refutes the box. The tick is an input length, and the failed claim
is `satAtLength`. This is the `Arsenal.Observable.refuted_by_tick` argument, proved here
on `TickBox`. -/
theorem refuted_at (c n : ℕ) (h : ¬ satAtLength c n) : ¬ (sizeBox c).DMPComplete :=
  fun hc => h (hc n)

/-- Not DMP-complete exactly when some tick's claim fails. The right-to-left direction
is `refuted_at`. -/
theorem not_complete_iff_failing_tick (c : ℕ) :
    ¬ (sizeBox c).DMPComplete ↔ ∃ n, ¬ satAtLength c n := by
  constructor
  · intro h
    by_contra h'
    apply h
    intro n
    by_contra hn
    exact h' ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    exact refuted_at c n hn

/-- `a ≤ b` raises to the `k`-th power. Used to pass from a circuit no larger than `s n`
to the bound stated on `s n`. -/
theorem pow_le_pow_left {a b : ℕ} (h : a ≤ b) (k : ℕ) : a ^ k ≤ b ^ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

/-- A size function inside the bound for `c`, with SAT in `SIZE` of that function, makes
`sizeBox c` DMP-complete: at each length the witnessing circuit is within the bound. -/
theorem complete_of_size {c : ℕ} {s : ℕ → ℕ}
    (hbound : ∀ n, s n ^ 100 ≤ c * (n + 1) ^ 101) (hmem : SAT ∈ SIZE s) :
    (sizeBox c).DMPComplete := by
  intro n
  rcases hmem n with ⟨C, hfan, hsize, hdec⟩
  exact ⟨C, hfan, (pow_le_pow_left hsize 100).trans (hbound n), hdec⟩

/-- A DMP-complete size box is a circuit family: one fan-in-two circuit per input length,
packaged as the size function `s n = (that circuit's size)`. -/
theorem size_of_complete (c : ℕ) (h : (sizeBox c).DMPComplete) :
    ∃ s : ℕ → ℕ, (∀ n, s n ^ 100 ≤ c * (n + 1) ^ 101) ∧ SAT ∈ SIZE s := by
  refine ⟨fun n => (Classical.choose (h n)).size, ?_, ?_⟩
  · intro n
    exact (Classical.choose_spec (h n)).2.1
  · intro n
    obtain ⟨hfan, -, hdec⟩ := Classical.choose_spec (h n)
    exact ⟨Classical.choose (h n), hfan, le_rfl, hdec⟩

/-- `L_clb_036` holds exactly when, for every constant `c`, `sizeBox c` is not DMP-complete.

Reductio, for every `c`: one failing tick refutes that box (`refuted_at`,
`not_complete_iff_failing_tick`). A box that was complete would be a circuit family inside
the size bound (`size_of_complete`), which is what `L_clb_036` denies. -/
theorem L_clb_036_iff : L_clb_036 ↔ ∀ c, ¬ (sizeBox c).DMPComplete := by
  constructor
  · intro h c hc
    apply h
    rcases size_of_complete c hc with ⟨s, hbound, hmem⟩
    exact ⟨s, c, hbound, hmem⟩
  · intro hAll ⟨s, c, hbound, hmem⟩
    exact hAll c (complete_of_size hbound hmem)

/-- The negation of `L_clb_036` holds exactly when some constant `c` has a DMP-complete
size box.

Construction: a circuit family — SAT in `SIZE s` for a size function inside the bound for
`c` — is a route that fills every tick (`complete_of_size`). The other way, a complete box
packages its per-length circuits into that family (`size_of_complete`). -/
theorem not_L_clb_036_iff : ¬ L_clb_036 ↔ ∃ c, (sizeBox c).DMPComplete := by
  constructor
  · intro h
    by_contra hno
    apply h
    intro ⟨s, c, hbound, hmem⟩
    exact hno ⟨c, complete_of_size hbound hmem⟩
  · rintro ⟨c, hc⟩ hL
    rcases size_of_complete c hc with ⟨s, hbound, hmem⟩
    exact hL ⟨s, c, hbound, hmem⟩

end KBL.LClb036

#print axioms KBL.LClb036.refuted_at
#print axioms KBL.LClb036.not_complete_iff_failing_tick
#print axioms KBL.LClb036.pow_le_pow_left
#print axioms KBL.LClb036.complete_of_size
#print axioms KBL.LClb036.size_of_complete
#print axioms KBL.LClb036.L_clb_036_iff
#print axioms KBL.LClb036.not_L_clb_036_iff
