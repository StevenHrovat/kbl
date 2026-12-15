import Mathlib

/-! # MultiTapePrim: the first machine primitives on the hub's k-tape model (kbl lean/toolkit, README 2df)

Created with AI assistance (Celestia, council run-0251-1215, hunt/2026-12-15-0252, no worker ask).

Need line [P] (kbl layers/pnp/DESK.md state block, open step Q-deskpnp-020, pnp/2026-12-15-0232, quoted): "the family
waits on a MultiTape primitive layer (the MultiTape twin of Q-vetm-006)"; the census there: 75 lead-minted `prove`
rows under b048e1008650 over `PEqualNP.Defs.MultiTape`, and `og show df81850bacfd --rests` lists 37 accepted rests,
none a MultiTape machine rest. Row 1dc6f9dcaeab's outside drop (og show 02:3x CET, data): "perfect-square test needs
an explicit multi-tape TM construction".

The hub definitions below are PEqualNP.Defs.MultiTape copied byte for byte from kbl lean/toolkit/MultiTapeReduce.lean
(README 2cp, og blob 0a7ffd243f43...), unchanged. Everything after them is new and proved from the definitions alone:
no hub rest is assumed (unlike MultiTapeReduce, which takes the composition rest 9334ab6b92ed as a hypothesis).

What is here: two explicit machines with their runs worked out. `haltTM` (1 tape, halts at once) computes the identity
on any code in time 0 and space n + 1; `constTM w` (2 tapes) writes the fixed word w on the output tape in |w| steps,
so every constant function is computable in polynomial time, and the two trivial sets are decided. No family row is
closed by these; they are the base cases a primitive layer starts from (an explicit run invariant, `constTM_run`, is
the pattern every further machine needs). What stays open (named, Q-deskpnp-020): a sequential-composition machine on
this model (the content of rest 9334ab6b92ed, here not re-proved), copy/compare/arithmetic machines, and the rows.

DMP frame. COUNT: two machines, one run invariant, one output reader. WHY-LINKS: output = output tape up to its first
blank (`output_of_tape`); the run of `constTM w` after n ≤ |w| steps is `constCfg w x n` (induction, one written cell
per tick); halting at |w| because the state counter is exhausted. TICKS: 0 (halt) and |w| (const). GG parts: tape 0 as
carried input, tape 1 as the written output, the state as the tick counter. BREAK: `break_space_zero` (space n is too
small at n = 0), `break_halt_not_const` (the halting machine is not a constant machine). DMP reading [I], not a claim:
a machine step is a tick that writes one cell and turns one head; the state is the count of ticks taken.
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

namespace PEqualNP.Library.MultiTape.Prim
open PEqualNP.Library.MultiTape

universe u v

/-- Reading the output: a configuration whose output tape reads `w` cell by cell (blank from `w.length` on)
has output `w`. -/
theorem output_of_tape {k : ℕ} {State : Type} (tm : MultiTapeTM k State) (c : tm.Cfg) (w : List Bool)
    (h : ∀ j, c.tape tm.outTape j = w[j]?) : tm.output c = w := by
  unfold MultiTapeTM.output
  have hex : ∃ n, c.tape tm.outTape n = none := ⟨w.length, by rw [h]; simp⟩
  rw [dif_pos hex]
  have hfind : Nat.find hex = w.length := by
    apply le_antisymm
    · exact Nat.find_min' hex (by rw [h]; simp)
    · have hs := Nat.find_spec hex
      rw [h] at hs
      simpa using hs
  rw [hfind]
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp [h, List.getElem?_eq_getElem h2]

/-- The one-tape machine that halts at once (tape 0 is input and output tape when `k = 1`). -/
def haltTM : MultiTapeTM 1 Unit where
  pos := Nat.one_pos
  start := ()
  next := fun _ _ => none

/-- The identity is computable in polynomial time on the k-tape model, with time `0` and space `n + 1`,
for every encoding `e` (same code in and out). -/
theorem computableInPolyTime_id {α : Type u} (e : α ↪ List Bool) :
    ComputableInPolyTime (fun a : α => a) e e := by
  refine ⟨fun _ => 0, fun n => n + 1, ⟨0, fun n => by simp⟩, ⟨Polynomial.X + 1, fun n => by simp⟩, ?_⟩
  refine ⟨1, Unit, inferInstance, haltTM, fun a => ?_⟩
  refine ⟨0, le_refl _, haltTM.init (e a), rfl, rfl, ?_, ?_⟩
  · exact output_of_tape _ _ _ (fun j => by simp [MultiTapeTM.init, MultiTapeTM.outTape])
  · intro m hm c' hc'
    have hm0 : m = 0 := by omega
    subst hm0
    simp only [MultiTapeTM.run, Option.some.injEq] at hc'
    subst hc'
    intro i
    refine ⟨by simp [MultiTapeTM.init], fun j hj => ?_⟩
    beta_reduce at hj
    have hj' : (e a).length ≤ j := by omega
    simp [MultiTapeTM.init, List.getElem?_eq_none hj']

/-- The two-tape machine that writes the fixed word `w` on tape 1 (the output tape), one cell per step,
leaving tape 0 as it is, and halts after `w.length` steps. The state counts the cells written. -/
def constTM (w : List Bool) : MultiTapeTM 2 (Fin (w.length + 1)) where
  pos := by decide
  start := 0
  next := fun q sym =>
    if h : q.val < w.length then
      some (⟨q.val + 1, by omega⟩,
        fun i => if i.val = 1 then (some (w[q.val]'h), Dir.right) else (sym i, Dir.stay))
    else none

/-- The configuration of `constTM w` on input `x` after `n ≤ w.length` steps. -/
def constCfg (w x : List Bool) (n : ℕ) (hn : n ≤ w.length) : Config 2 (Fin (w.length + 1)) where
  state := ⟨n, by omega⟩
  tape := fun i j => if i.val = 0 then x[j]? else if j < n then w[j]? else none
  head := fun i => if i.val = 0 then 0 else n

theorem constTM_run (w x : List Bool) :
    ∀ n (hn : n ≤ w.length), (constTM w).run x n = some (constCfg w x n hn) := by
  intro n
  induction n with
  | zero =>
    intro hn
    simp only [MultiTapeTM.run, Option.some.injEq, MultiTapeTM.init, constCfg, Config.mk.injEq]
    refine ⟨rfl, ?_, ?_⟩
    · funext i j
      simp
    · funext i
      simp
  | succ n ih =>
    intro hn
    have hlt : n < w.length := by omega
    rw [MultiTapeTM.run, ih (by omega)]
    simp only [Option.bind_some, MultiTapeTM.step, constTM, constCfg, dif_pos hlt]
    simp only [Option.some.injEq, Config.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · first | rfl | trivial | simp
    · funext i j
      fin_cases i
      · simp
        intro hj
        subst hj
        rfl
      · simp only [Fin.isValue, Fin.val_one, one_ne_zero, if_false, if_true]
        by_cases hj : j = n
        · subst hj; simp [List.getElem?_eq_getElem hlt]
        · simp only [hj, if_false]
          by_cases hjn : j < n
          · simp [hjn, show j < n + 1 by omega]
          · simp [hjn, show ¬ j < n + 1 by omega]
    · funext i
      fin_cases i
      · simp [Dir.move]
      · simp [Dir.move]

theorem constTM_halts (w x : List Bool) : (constTM w).step (constCfg w x w.length le_rfl) = none := by
  simp [MultiTapeTM.step, constTM, constCfg]

/-- Every constant function is computable in polynomial time on the k-tape model: time `|eB b|` (a constant)
and space `n + |eB b| + 1`. -/
theorem computableInPolyTime_const {α : Type u} {β : Type v} (eA : α ↪ List Bool) (eB : β ↪ List Bool)
    (b : β) : ComputableInPolyTime (fun _ : α => b) eA eB := by
  set w := eB b with hw
  refine ⟨fun _ => w.length, fun n => n + w.length + 1, ⟨Polynomial.C w.length, fun n => by simp⟩,
    ⟨Polynomial.X + Polynomial.C (w.length + 1), fun n => by simp <;> omega⟩, ?_⟩
  refine ⟨2, Fin (w.length + 1), inferInstance, constTM w, fun a => ?_⟩
  refine ⟨w.length, le_rfl, constCfg w (eA a) w.length le_rfl, constTM_run w (eA a) _ le_rfl,
    constTM_halts w (eA a), ?_, ?_⟩
  · refine output_of_tape _ _ w (fun j => ?_)
    simp only [constCfg, MultiTapeTM.outTape]
    by_cases hj : j < w.length
    · simp [hj]
    · have : w.length ≤ j := by omega
      simp [hj, List.getElem?_eq_none this]
  · intro m hm c' hc'
    beta_reduce
    rw [constTM_run w (eA a) m hm, Option.some.injEq] at hc'
    subst hc'
    intro i
    refine ⟨?_, fun j hj => ?_⟩
    · simp only [constCfg]; split <;> omega
    · simp only [constCfg]
      have h1 : (eA a).length ≤ j := by omega
      have h2 : ¬ j < m := by omega
      simp [List.getElem?_eq_none h1, h2]

/-- Deciders for the two trivial sets: `∅` and `univ` are decided in polynomial time on the k-tape model
by a constant machine, for every input code and every code `eo` of `Bool`. -/
theorem decide_trivial {α : Type u} (ea : α ↪ List Bool) (eo : Bool ↪ List Bool) (B : Bool) :
    ∃ h : α → Bool, ComputableInPolyTime h ea eo ∧ ∀ a, h a = B :=
  ⟨fun _ => B, computableInPolyTime_const ea eo B, fun _ => rfl⟩

/-- Break attempt: the space bound of `computableInPolyTime_id` cannot drop from `n + 1` to `n`: on the empty
input the start configuration is not inside the first `0` cells (the head sits on cell `0`). -/
theorem break_space_zero : ¬ MultiTapeTM.WithinSpace (haltTM.init []) 0 := by
  intro h
  exact absurd (h ⟨0, Nat.one_pos⟩).1 (by simp [MultiTapeTM.init])

/-- Break attempt: the halting machine does not compute a constant: on input `[true]` it outputs `[true]`, not `[]`. -/
theorem break_halt_not_const : haltTM.output (haltTM.init [true]) ≠ [] := by
  rw [output_of_tape haltTM _ [true] (fun j => by simp [MultiTapeTM.init, MultiTapeTM.outTape])]
  simp

end PEqualNP.Library.MultiTape.Prim

#print axioms PEqualNP.Library.MultiTape.Prim.output_of_tape
#print axioms PEqualNP.Library.MultiTape.Prim.computableInPolyTime_id
#print axioms PEqualNP.Library.MultiTape.Prim.constTM_run
#print axioms PEqualNP.Library.MultiTape.Prim.constTM_halts
#print axioms PEqualNP.Library.MultiTape.Prim.computableInPolyTime_const
#print axioms PEqualNP.Library.MultiTape.Prim.decide_trivial
#print axioms PEqualNP.Library.MultiTape.Prim.break_space_zero
#print axioms PEqualNP.Library.MultiTape.Prim.break_halt_not_const
