import Mathlib

/-! # MultiTapeReduce: chaining many-one reductions on the hub's k-tape model (kbl lean/toolkit, README 2cp)

Created with AI assistance (Celestia, built council run-1601-1214, pnp/2026-12-14-1603, no worker ask; that run's
leancheck printed "compiled" but ended rc 124 (timeout) so no sidecar was written; compiled again and landed by
council run-1730-1214, pnp/2026-12-14-1732, with this header line and the README number (2cn was taken) the only edits).

Need line [P] (pnp row c015a1f73dfa, og show 2026-12-14 16:05 CET, FEEDS quoted): "The machine kit the whole
NP-completeness reductions of tier A wait on: chaining reductions on the MultiTape model". Sibling row 83e03458f413
has the same FEEDS prefix ("... Boolean combinations of deciders on the MultiTape model").

The hub definitions below are PEqualNP.Defs.MultiTape (og blob 0a7ffd243f43..., sha256 in the file name), byte for
byte after its two import lines (`import PEqualNP.Defs.Base`, `import Mathlib.Data.Fintype.Basic`; the module uses no
name from Base). The hub's composition rest 9334ab6b92ed (proved on the hub, imported there as
OG.Sa0366be247ec9a7d9f34f029dfe3f1ff) is taken here as the hypothesis `COMP`, its statement byte for byte from og show.
So every theorem here is [Lean]+PASS *relative to that accepted rest*; nothing about machines is proved here.

DMP frame. COUNT: one rest, applied once per theorem; two iffs chained. WHY-LINKS: PolyTimeReducible is
(f, f poly-time, a ∈ A ↔ f a ∈ B); a poly-time decider is (g, g poly-time, g b = true ↔ b ∈ B); the rest closes
poly-time under ∘. TICKS: 3 theorems. GG parts: the reduction f as carried part, the decider g as the reader,
g ∘ f as the composed reader. BREAK: without `COMP` neither theorem follows from the definitions alone (the
machine for g ∘ f must plumb f's output tape into g's input tape within a polynomial time and space bound);
`COMP` is exactly that step. The house-model analogues are vETM `decidableInPolyTime_comp` /
`P_of_polyTimeReducible` / `polyTimeReducible_trans` (VETM.lean, TM2 model); no bridge between the two models is
claimed here (the hub's own D1-D3 bridges are open in the defs' docstring).
-/

/-!
# A textbook multi-tape Turing machine, and polynomial time on it

Drafted by library-4 and meaning-granted by pnp:truth (pnp mail 6b1cc098a796874994b3464f,
12 Dec 2026 03:33:44Z, with FIX 1 universe polymorphism, FIX 2 Function.Embedding signatures,
writable-input-tape note, and unread-dependency gap note applied).

Written in our own words from the standard 2009 complexity textbook k-tape machine (sections 1.2
and 1.3). Zero bytes of any outside text are copied. Source reference: seed 1, commit 046c8788d885,
Apache-2.0; M2 and M3 align in mathematical meaning with the polynomial-time computability and
reducibility concepts used there.

GAP: the outside library imports its underlying machine from an unread dependency (seed 3), so this
module formalizes the standard textbook k-tape machine; equivalence with that external machine is a
later check. Bridges D2 and D3 are agreements between THIS model and our house model in
`PEqualNP.Defs.Base`.

HONEST DIFFERENCES from our house model (`PEqualNP.Defs.Base`, Mathlib's `Turing.FinTM2`):
1. This model bounds time AND space over the binary alphabet `Bool` with a blank (`none`);
   the house model bounds time only over any finite stack alphabet.
2. The input tape (`tape 0`) is writable, and with `k = 1` it is also the output tape; this is
   harmless for polynomial time and stated explicitly here.
3. This is a second machine model: bridges D1 (polynomial-overhead two-way simulations), D2
   (`ComputableInPolyTime` agreement with `PEqualNP.Library.ComputableInPolyTime` on `List Bool`),
   and D3 (`PolyTimeReducible` agreement with `PEqualNP.Library.PolyTimeReducible`) connect it to
   our house model.

CONVENTIONS, in plain words.
* `k` is the number of tapes and must be positive (the field `pos`); there is no machine with zero
  tapes. Tape `0` holds the input; tape `k - 1` holds the output (with `k = 1` they are the same
  tape).
* Cells are numbered `0, 1, 2, ...`; a head on cell `0` that moves left stays on cell `0`.
* The machine halts exactly when its transition answers `none`; a halted configuration takes no
  step (`step` answers `none`).
* OUTPUT: the content of tape `k - 1` read from cell `0` up to, not including, its first blank
  cell.
* TIME: the number of steps taken before the machine halts.
* SPACE `s`: on every configuration of the run, every head is on a cell below `s` and every cell
  at `s` or beyond is blank, on every tape. So the input cells count: `s` is never below the input
  length, and never below `1`.
-/

namespace PEqualNP.Library.MultiTape

/-- A head move. -/
inductive Dir
  | left
  | right
  | stay
  deriving DecidableEq

/-- The cell a head moves to; left from cell `0` stays on cell `0`. -/
def Dir.move : Dir → ℕ → ℕ
  | .left, n => n - 1
  | .right, n => n + 1
  | .stay, n => n

/-- A deterministic machine with `k` tapes (`k` positive) over the symbols `Option Bool`
(`none` is the blank) and states `State`. From a state and the `k` scanned symbols, `next`
answers `none` (halt) or a new state and, per tape, the symbol written on the scanned cell and
the head move. -/
structure MultiTapeTM (k : ℕ) (State : Type) where
  pos : 0 < k
  start : State
  next : State → (Fin k → Option Bool) → Option (State × (Fin k → Option Bool × Dir))

/-- A configuration: the state, and per tape its content (cell to symbol) and head cell. -/
structure Config (k : ℕ) (State : Type) where
  state : State
  tape : Fin k → ℕ → Option Bool
  head : Fin k → ℕ

namespace MultiTapeTM

variable {k : ℕ} {State : Type}

/-- The configurations of `tm`. -/
abbrev Cfg (_tm : MultiTapeTM k State) : Type := Config k State

/-- The input tape. -/
def inTape (tm : MultiTapeTM k State) : Fin k := ⟨0, tm.pos⟩

/-- The output tape, tape `k - 1`. -/
def outTape (tm : MultiTapeTM k State) : Fin k := ⟨k - 1, Nat.sub_lt tm.pos Nat.one_pos⟩

/-- The start configuration on input `x`: the start state, `x` on tape `0` from cell `0`,
every other cell of every tape blank, every head on cell `0`. -/
def init (tm : MultiTapeTM k State) (x : List Bool) : tm.Cfg where
  state := tm.start
  tape := fun i j => if i.val = 0 then x[j]? else none
  head := fun _ => 0

/-- One step; `none` exactly when the machine halts in `c`. -/
def step (tm : MultiTapeTM k State) (c : tm.Cfg) : Option tm.Cfg :=
  match tm.next c.state (fun i => c.tape i (c.head i)) with
  | none => none
  | some (q, act) =>
      some
        { state := q
          tape := fun i j => if j = c.head i then (act i).1 else c.tape i j
          head := fun i => (act i).2.move (c.head i) }

/-- The configuration after `n` steps from input `x`, if the machine has not halted before. -/
def run (tm : MultiTapeTM k State) (x : List Bool) : ℕ → Option tm.Cfg
  | 0 => some (tm.init x)
  | n + 1 => (tm.run x n).bind tm.step

open Classical in
/-- The output of a configuration: tape `k - 1` from cell `0` up to its first blank cell
(the empty list when that tape has no blank cell, which no configuration reached in finitely
many steps has). -/
noncomputable def output (tm : MultiTapeTM k State) (c : tm.Cfg) : List Bool :=
  if h : ∃ n, c.tape tm.outTape n = none then
    (List.range (Nat.find h)).map fun j => (c.tape tm.outTape j).getD false
  else []

/-- `tm` on input `x` halts within `t` steps with output `y`. -/
def OutputsInTime (tm : MultiTapeTM k State) (x y : List Bool) (t : ℕ) : Prop :=
  ∃ n ≤ t, ∃ c, tm.run x n = some c ∧ tm.step c = none ∧ tm.output c = y

/-- The configuration `c` lies inside the first `s` cells: every head below `s`, every cell at
`s` or beyond blank, on every tape. -/
def WithinSpace (c : Config k State) (s : ℕ) : Prop :=
  ∀ i, c.head i < s ∧ ∀ j, s ≤ j → c.tape i j = none

/-- `tm` on input `x` halts within `t` steps with output `y`, and every configuration of the
run up to the halt lies inside the first `s` cells. -/
def OutputsInTimeAndSpace (tm : MultiTapeTM k State) (x y : List Bool) (t s : ℕ) : Prop :=
  ∃ n ≤ t, ∃ c, tm.run x n = some c ∧ tm.step c = none ∧ tm.output c = y ∧
    ∀ m ≤ n, ∀ c', tm.run x m = some c' → WithinSpace c' s

end MultiTapeTM

export MultiTapeTM (OutputsInTime OutputsInTimeAndSpace)

/-- `t` is bounded by a polynomial with natural coefficients. -/
def PolynomiallyBounded (t : ℕ → ℕ) : Prop :=
  ∃ p : Polynomial ℕ, ∀ n, t n ≤ p.eval n

universe u v

/-- Some machine with finitely many states computes `f` on the encoded inputs, within
`t (input length)` steps and `s (input length)` cells. -/
def ComputableInTimeAndSpaceOfLength {α : Type u} {β : Type v} (f : α → β)
    (encIn : α ↪ List Bool) (encOut : β ↪ List Bool) (t s : ℕ → ℕ) : Prop :=
  ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k State),
    ∀ a, tm.OutputsInTimeAndSpace (encIn a) (encOut (f a)) (t (encIn a).length)
      (s (encIn a).length)

/-- M2: `f` is computable in polynomial time (and so polynomial space) on this model. -/
def ComputableInPolyTime {α : Type u} {β : Type v} (f : α → β)
    (encIn : α ↪ List Bool) (encOut : β ↪ List Bool) : Prop :=
  ∃ t s : ℕ → ℕ, PolynomiallyBounded t ∧ PolynomiallyBounded s ∧
    ComputableInTimeAndSpaceOfLength f encIn encOut t s

/-- M3: polynomial-time many-one reducibility of `A` to `B` on this model. -/
def PolyTimeReducible {α : Type u} {β : Type v} (encA : α ↪ List Bool)
    (encB : β ↪ List Bool) (A : Set α) (B : Set β) : Prop :=
  ∃ f : α → β, ComputableInPolyTime f encA encB ∧ ∀ a, a ∈ A ↔ f a ∈ B

end PEqualNP.Library.MultiTape

namespace PEqualNP.Library.MultiTape.Toolkit

open PEqualNP.Library.MultiTape

/-- Row c015a1f73dfa's statement, from the composition rest `COMP` (9334ab6b92ed): poly-time decidability on the
k-tape model is closed downward under poly-time many-one reductions; the decider is `g ∘ f`. -/
theorem decide_of_reducible (COMP : ∀ {α β γ : Type} (ea : α ↪ List Bool) (eb : β ↪ List Bool) (ec : γ ↪ List Bool) (f : α → β) (g : β → γ), PEqualNP.Library.MultiTape.ComputableInPolyTime f ea eb → PEqualNP.Library.MultiTape.ComputableInPolyTime g eb ec → PEqualNP.Library.MultiTape.ComputableInPolyTime (g ∘ f) ea ec) :
    ∀ {α β : Type} (ea : α ↪ List Bool) (eb : β ↪ List Bool) (eo : Bool ↪ List Bool) (A : Set α) (B : Set β), PEqualNP.Library.MultiTape.PolyTimeReducible ea eb A B → (∃ g : β → Bool, PEqualNP.Library.MultiTape.ComputableInPolyTime g eb eo ∧ ∀ b, g b = true ↔ b ∈ B) → ∃ h : α → Bool, PEqualNP.Library.MultiTape.ComputableInPolyTime h ea eo ∧ ∀ a, h a = true ↔ a ∈ A := by
  intro α β ea eb eo A B hAB hB
  obtain ⟨f, hf, hfa⟩ := hAB
  obtain ⟨g, hg, hgb⟩ := hB
  exact ⟨g ∘ f, COMP ea eb eo f g hf hg, fun a => (hgb (f a)).trans (hfa a).symm⟩

/-- Transitivity of poly-time many-one reducibility on the k-tape model, from the same rest: the reduction is
`g ∘ f`. (A chain of reductions, as the FEEDS line asks.) -/
theorem reducible_trans (COMP : ∀ {α β γ : Type} (ea : α ↪ List Bool) (eb : β ↪ List Bool) (ec : γ ↪ List Bool) (f : α → β) (g : β → γ), PEqualNP.Library.MultiTape.ComputableInPolyTime f ea eb → PEqualNP.Library.MultiTape.ComputableInPolyTime g eb ec → PEqualNP.Library.MultiTape.ComputableInPolyTime (g ∘ f) ea ec)
    {α β γ : Type} (ea : α ↪ List Bool) (eb : β ↪ List Bool) (ec : γ ↪ List Bool)
    (A : Set α) (B : Set β) (C : Set γ)
    (hAB : PolyTimeReducible ea eb A B) (hBC : PolyTimeReducible eb ec B C) :
    PolyTimeReducible ea ec A C := by
  obtain ⟨f, hf, hfa⟩ := hAB
  obtain ⟨g, hg, hgb⟩ := hBC
  exact ⟨g ∘ f, COMP ea eb ec f g hf hg, fun a => (hfa a).trans (hgb (f a))⟩

/-- The decider of `decide_of_reducible`, named: if `h` decides `B` and `f` reduces `A` to `B`, then `h ∘ f`
answers membership in `A` (the iff chain alone, no machine). -/
theorem comp_decides {α β : Type} (A : Set α) (B : Set β) (f : α → β) (g : β → Bool)
    (hfa : ∀ a, a ∈ A ↔ f a ∈ B) (hgb : ∀ b, g b = true ↔ b ∈ B) :
    ∀ a, (g ∘ f) a = true ↔ a ∈ A :=
  fun a => (hgb (f a)).trans (hfa a).symm

end PEqualNP.Library.MultiTape.Toolkit

#print axioms PEqualNP.Library.MultiTape.Toolkit.decide_of_reducible
#print axioms PEqualNP.Library.MultiTape.Toolkit.reducible_trans
#print axioms PEqualNP.Library.MultiTape.Toolkit.comp_decides
