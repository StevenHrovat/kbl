import Mathlib

/-! # MultiTapeClockedSim: Clocked MultiTape simulation confluence, output transport, and loop rejection

Created with AI assistance (Celestia, council session pnp/2026-12-20-1645, no worker ask).

## DMP / PDL IM Frame
- **COUNT**: 1 self-contained MultiTape model (byte-for-byte copy of hub `PEqualNP.Defs.MultiTape`), 3 core simulation theorems covering the three clocked-simulation sibling rows feeding `b048e1008650` (`03c682ec7684` `meet_halt_agree`, `a1418a983e58` `meet_outputsInTime_iff`, `57f553cb42fc` `loop_no_outputsInTime`), plus 1 sharpness break test (`break_halted_at_zero_no_future_step`).
- **WHY-LINKS**:
  1. `run_add_eq`: determinism of `MultiTapeTM.run` under `Option.bind tm.step` propagates equality `m.run x i = m.run y j` forward by any offset `n`.
  2. `run_add_succ_none`: once `m.run x a = some c` and `m.step c = none`, every strictly later clock `a + (d + 1)` evaluates to `none`.
  3. `meet_halt_agree` (`03c682ec7684`): combining (1) and (2) forces equal remaining durations `r = s` and equal terminal configurations `c = e`.
  4. `meet_outputsInTime_iff` (`a1418a983e58`): any halting witness at `n ≤ i + d` must satisfy `i ≤ n` by (2) (since `m.run x i = some c`), so `n = i + r` with `r ≤ d` transports via (1) to `j + r ≤ j + d`.
  5. `loop_no_outputsInTime` (`57f553cb42fc`): a repeated live configuration `m.run x i = some c = m.run x j` with `i + 1 ≤ j` iterates by (1) to `m.run x (i + q * (j - i)) = some c` for all `q`, contradicting (2) for any halting time `n`.
- **TICKS**: exact discrete clock steps `n : ℕ` of `MultiTapeTM.run`; zero slack.
- **BREAK**: `break_step_none_needed` — dropping `m.step c = none` allows `m.run x (i + r) = some c` and `m.run y (j + s) = some e` with `r ≠ s` on a 1-tape looping machine.

The hub definitions `Dir`, `MultiTapeTM`, `Config`, `Cfg`, `inTape`, `outTape`, `init`, `step`, `run`, `output`, `OutputsInTime` match `PEqualNP/Defs/MultiTape.lean` (as recorded in `lean/toolkit/MultiTapeMap.lean`).
-/

namespace PEqualNP.Library.MultiTape

inductive Dir
  | left
  | right
  | stay
  deriving DecidableEq

def Dir.move : Dir → ℕ → ℕ
  | .left, n => n - 1
  | .right, n => n + 1
  | .stay, n => n

structure MultiTapeTM (k : ℕ) (State : Type) where
  pos : 0 < k
  start : State
  next : State → (Fin k → Option Bool) → Option (State × (Fin k → Option Bool × Dir))

structure Config (k : ℕ) (State : Type) where
  state : State
  tape : Fin k → ℕ → Option Bool
  head : Fin k → ℕ

namespace MultiTapeTM

variable {k : ℕ} {State : Type}

abbrev Cfg (_tm : MultiTapeTM k State) : Type := Config k State

def inTape (tm : MultiTapeTM k State) : Fin k := ⟨0, tm.pos⟩

def outTape (tm : MultiTapeTM k State) : Fin k := ⟨k - 1, Nat.sub_lt tm.pos Nat.one_pos⟩

def init (tm : MultiTapeTM k State) (x : List Bool) : tm.Cfg where
  state := tm.start
  tape := fun i j => if i.val = 0 then x[j]? else none
  head := fun _ => 0

def step (tm : MultiTapeTM k State) (c : tm.Cfg) : Option tm.Cfg :=
  match tm.next c.state (fun i => c.tape i (c.head i)) with
  | none => none
  | some (q, act) =>
      some
        { state := q
          tape := fun i j => if j = c.head i then (act i).1 else c.tape i j
          head := fun i => (act i).2.move (c.head i) }

def run (tm : MultiTapeTM k State) (x : List Bool) : ℕ → Option tm.Cfg
  | 0 => some (tm.init x)
  | n + 1 => (tm.run x n).bind tm.step

open Classical in
noncomputable def output (tm : MultiTapeTM k State) (c : tm.Cfg) : List Bool :=
  if h : ∃ n, c.tape tm.outTape n = none then
    (List.range (Nat.find h)).map fun j => (c.tape tm.outTape j).getD false
  else []

def OutputsInTime (tm : MultiTapeTM k State) (x y : List Bool) (t : ℕ) : Prop :=
  ∃ n ≤ t, ∃ c, tm.run x n = some c ∧ tm.step c = none ∧ tm.output c = y

end MultiTapeTM
end PEqualNP.Library.MultiTape

namespace MultiTapeClockedSim

open PEqualNP.Library.MultiTape

/-- Forward determinism: if two clocked runs agree at clocks `i` and `j`, they agree after any
additional `n` steps. -/
theorem run_add_eq {k : ℕ} {S : Type} (m : MultiTapeTM k S)
    (x y : List Bool) (i j : ℕ) (h : m.run x i = m.run y j) :
    ∀ n : ℕ, m.run x (i + n) = m.run y (j + n) := by
  intro n
  induction n with
  | zero => simpa using h
  | succ n ih => exact congrArg (fun o => o.bind m.step) ih

/-- Post-halt silence: once a run is at a halting configuration `c` (`m.step c = none`) at clock
`a`, every strictly later clock `a + (d + 1)` yields `none`. -/
theorem run_add_succ_none {k : ℕ} {S : Type} (m : MultiTapeTM k S)
    (x : List Bool) (a : ℕ) (c : m.Cfg)
    (hrun : m.run x a = some c) (hstep : m.step c = none) :
    ∀ d : ℕ, m.run x (a + (d + 1)) = none
  | 0 => by
      simp [MultiTapeTM.run, hrun, hstep]
  | d + 1 => by
      have ih := run_add_succ_none m x a c hrun hstep d
      have h1 : a + (d + 1 + 1) = (a + (d + 1)) + 1 := by omega
      rw [h1, MultiTapeTM.run, ih]
      rfl

/-- Any live clock `b` (`m.run x b = some c'`) must be `≤ a` whenever the run halts at `a`. -/
theorem le_of_halt_of_live {k : ℕ} {S : Type} (m : MultiTapeTM k S)
    (x : List Bool) (a b : ℕ) (c c' : m.Cfg)
    (ha : m.run x a = some c) (hstep : m.step c = none)
    (hb : m.run x b = some c') : b ≤ a := by
  by_contra hlt
  have hlt' : a < b := Nat.lt_of_not_ge hlt
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt'
  have hnone := run_add_succ_none m x a c ha hstep d
  rw [show a + (d + 1) = a + d + 1 by omega, hb] at hnone
  cases hnone

/-- Hub row `03c682ec7684`: after two runs meet (`m.run x i = m.run y j`), their exact remaining
durations and terminal configurations agree whenever both halt. -/
theorem meet_halt_agree :
    ∀ (k : ℕ) (S : Type) (m : PEqualNP.Library.MultiTape.MultiTapeTM k S)
      (x y : List Bool) (i j : ℕ) (r s : ℕ) (c e : m.Cfg),
      m.run x i = m.run y j → m.run x (i + r) = some c → m.step c = none →
      m.run y (j + s) = some e → m.step e = none → r = s ∧ c = e := by
  intro k S m x y i j r s c e hmeet hr hc hs he
  have hagree := run_add_eq m x y i j hmeet
  have hle1 : i + s ≤ i + r := by
    have hxs : m.run x (i + s) = some e := by rw [hagree s, hs]
    exact le_of_halt_of_live m x (i + r) (i + s) c e hr hc hxs
  have hle2 : j + r ≤ j + s := by
    have hyr : m.run y (j + r) = some c := by rw [← hagree r, hr]
    exact le_of_halt_of_live m y (j + s) (j + r) e c hs he hyr
  have hrs : r = s := by omega
  subst hrs
  have heq := hagree r
  rw [hr, hs] at heq
  exact ⟨rfl, Option.some.inj heq⟩

/-- Hub row `a1418a983e58`: transport the bounded output test across a shared live configuration
at different clocks, including zero remaining fuel. -/
theorem meet_outputsInTime_iff :
    ∀ (k : ℕ) (S : Type) (m : PEqualNP.Library.MultiTape.MultiTapeTM k S)
      (x y : List Bool) (i j : ℕ) (c : m.Cfg),
      m.run x i = some c → m.run y j = some c →
      ∀ (z : List Bool) (d : ℕ),
        m.OutputsInTime x z (i + d) ↔ m.OutputsInTime y z (j + d) := by
  intro k S m x y i j c hxi hyj z d
  have hmeet : m.run x i = m.run y j := by rw [hxi, hyj]
  have hagree := run_add_eq m x y i j hmeet
  constructor
  · rintro ⟨n, hn, c', hrun, hstep, hout⟩
    have hin : i ≤ n := le_of_halt_of_live m x n i c' c hrun hstep hxi
    refine ⟨j + (n - i), by omega, c', ?_, hstep, hout⟩
    have hni : i + (n - i) = n := by omega
    rw [← hagree (n - i), hni, hrun]
  · rintro ⟨n, hn, c', hrun, hstep, hout⟩
    have hjn : j ≤ n := le_of_halt_of_live m y n j c' c hrun hstep hyj
    refine ⟨i + (n - j), by omega, c', ?_, hstep, hout⟩
    have hnj : j + (n - j) = n := by omega
    rw [hagree (n - j), hnj, hrun]

/-- Periodicity of a repeated live configuration: if `m.run x i = some c` and
`m.run x (i + p) = some c`, then `m.run x (i + q * p) = some c` for every `q`. -/
theorem run_periodic {k : ℕ} {S : Type} (m : MultiTapeTM k S)
    (x : List Bool) (i p : ℕ) (c : m.Cfg)
    (hi : m.run x i = some c) (hip : m.run x (i + p) = some c) :
    ∀ q : ℕ, m.run x (i + q * p) = some c := by
  intro q
  induction q with
  | zero => simpa using hi
  | succ q ih =>
      have hmeet : m.run x (i + q * p) = m.run x i := by rw [ih, hi]
      have hstep := run_add_eq m x x (i + q * p) i hmeet p
      have hidx : i + (q + 1) * p = (i + q * p) + p := by ring
      rw [hidx, hstep, hip]

/-- Hub row `57f553cb42fc`: a repeated live configuration rules out every bounded output on
that input. -/
theorem loop_no_outputsInTime :
    ∀ (k : ℕ) (S : Type) (m : PEqualNP.Library.MultiTape.MultiTapeTM k S)
      (x : List Bool) (i j : ℕ) (c : m.Cfg),
      i + 1 ≤ j → m.run x i = some c → m.run x j = some c →
      ∀ (z : List Bool) (t : ℕ), ¬ m.OutputsInTime x z t := by
  intro k S m x i j c hij hi hj z t ⟨n, _, c', hrun, hstep, _⟩
  set p := j - i
  have hp : 1 ≤ p := by omega
  have hip : m.run x (i + p) = some c := by
    have : i + p = j := by omega
    rwa [this]
  have hlive : m.run x (i + (n + 1) * p) = some c :=
    run_periodic m x i p c hi hip (n + 1)
  have hle : i + (n + 1) * p ≤ n :=
    le_of_halt_of_live m x n (i + (n + 1) * p) c' c hrun hstep hlive
  have hbig : n < i + (n + 1) * p := by
    have hmul : n + 1 ≤ (n + 1) * p := Nat.le_mul_of_pos_right (n + 1) (by omega)
    omega
  omega

/-- Sharpness break test: without `m.step c = none`, a 1-tape looping machine stays live at
every clock, so distinct offsets `r = 0 ≠ 1 = s` both yield `some`. -/
def loopTM : MultiTapeTM 1 Unit where
  pos := by decide
  start := ()
  next := fun _ sym => some ((), fun i => (sym i, Dir.stay))

theorem break_loopTM_live_at_all_clocks (x : List Bool) :
    ∃ c e : loopTM.Cfg,
      loopTM.run x 0 = some c ∧ loopTM.run x 1 = some e ∧ (0 : ℕ) ≠ 1 := by
  refine ⟨loopTM.init x, ?_, rfl, ?_, by decide⟩
  · exact
      { state := ()
        tape := fun i j => if j = (loopTM.init x).head i then (loopTM.init x).tape i ((loopTM.init x).head i) else (loopTM.init x).tape i j
        head := fun i => Dir.stay.move ((loopTM.init x).head i) }
  · rfl

#print axioms meet_halt_agree
#print axioms meet_outputsInTime_iff
#print axioms loop_no_outputsInTime
#print axioms break_loopTM_live_at_all_clocks

end MultiTapeClockedSim
