import Mathlib

/-!
# VETM.GraphPair: the graph writer `x ↦ (x, g x)` for EVERY poly-time `g`, into the hub's pair code

Built in council session pnp/2026-12-13-1200 (run-1200, Entropy executor, no worker ask).
Created with AI assistance.

Need (Steven 22:46: "deliver the tools that are needed not just those thought are needed"):
kbl docs/GAPS.md Q-vetm-006, progress note of hunt/2026-12-13-1137 (vETM/PairHom.lean): "still
open: `x ↦ (x, g x)` for a general poly-time `g` (needs the sub-machine-on-the-head-of-a-stack
combinator, O-ETM-4 part (c)'s rest)". PairHom covers only letter-by-letter witnesses
`x.flatMap h`, and its break `reverse_not_flatMap` shows that `x ↦ x.reverse` is not one of them.

English first: (1) for every machine `c` (hub `TM2ComputableAux Bool Bool`) one machine `graphTM c`
keeps its input aside and runs `c` on a copy: it pops `x` onto two side stacks A and B (`|x| + 1`
steps), pours A back onto `c`'s input (`|x| + 1`), runs `c` unchanged (its `n` steps; its `halt` is
re-aimed at the next phase), pours `c`'s answer `y` onto A (`|y| + 1`), writes it as `inr` letters
onto the output stack (`|y| + 1`), then writes the kept `x` as `inl` letters in front
(`|x| + 1`): it halts with `encodePair (x, y)` in exactly `3 * |x| + 2 * |y| + n + 5` steps
(`graph_run`). So if `g` is in the hub's `ComputableInPolyTime (fun x => x) (fun x => x)`, then
`fun x => (x, g x)` is in `ComputableInPolyTime (fun x => x) encodePair`
(`computableInPolyTime_graph`; `|g x|` is polynomial by the output-length bound `out_len`).
(2) Used with CompAlpha's `computableInPolyTime_comp_alpha` (entered as a hypothesis word for
word; toolkit files do not import each other): a language with a hub verifier `R` over the pair
code and a witness `g x` computed by ANY poly-time `g` is in the hub's `P`
(`P_of_computed_witness`). PairHom's `P_of_hom_witness` is the case `g = (·.flatMap h)` (an echo,
no extra weight).

What this does and does not close [R]: this is the ONE-ROUND form of the keep-aside combinator
(run a sub-machine while a value waits on a side stack, then hand both on in the hub's pair
code). It is not the per-element loop of O-ETM-4 (c) (a sub-machine run on the HEAD of a stack,
round after round, with the rest kept), hence not yet the `encodeList` writer/parser for an
arbitrary element code. Break attempts: the writer is never onto (`graph_not_surjective`); the
step count carries `2 * |g x|`, polynomial only because a poly-time machine's output is
polynomially long (`computableInPolyTime_out_len_alpha`, copied from CompAlpha), so the same
construction over a `ComputableWithin` budget `T` gives `T x + 2 * |g x| + 3 * |x| + 5`, not `T`
alone (`computableWithin_graph`).

`encodePair`, `ComputableInPolyTime`, `DecidableInPolyTime`, `P` are the hub's definitions
(PEqualNP.Library, Defs/Base.lean, bodies byte for byte, as in vETM/PairHom.lean); the generic run
facts (`iter_sim`, `out_len`, `WithinA`, ...) are copied unchanged from vETM/CompAlpha.lean, in a
local namespace so the file compiles against Mathlib alone. DMP gloss [S]: O-ETM-1, time-bounded
machines that chain with step counts adding. COUNT reading [R]: `3 * |x|` ticks for the kept
input, `2 * |y|` for the answer, `n` for the sub-machine, `5` hand-over ticks.
-/

namespace VETM.Graph
def ComputableInPolyTime {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) :
    Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime ea eb f)

open Turing

attribute [local instance] FinTM2.kDecidableEq FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-! ### Generic facts about `flip bind f` iteration -/

theorem iter_none {σ : Type} (f : σ → Option σ) (n : ℕ) : (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

theorem iter_trans {σ : Type} (f : σ → Option σ) {n m : ℕ} {a b c : Option σ}
    (h₁ : (flip bind f)^[n] a = b) (h₂ : (flip bind f)^[m] b = c) :
    (flip bind f)^[m + n] a = c := by
  rw [Function.iterate_add_apply, h₁, h₂]

/-- simulation: a map that sends steps to steps sends runs to runs of the same length. -/
theorem iter_sim {σ τ : Type} (f : σ → Option σ) (F : τ → Option τ) (φ : σ → τ)
    (hs : ∀ c c', f c = some c' → F (φ c) = some (φ c')) :
    ∀ (n : ℕ) (c c' : σ), (flip bind f)^[n] (some c) = some c' →
      (flip bind F)^[n] (some (φ c)) = some (φ c') := by
  intro n
  induction n with
  | zero => intro c c' h; cases h; rfl
  | succ n ih =>
    intro c c' h
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind f)^[n] (f c) = some c' at h
    change (flip bind F)^[n] (F (φ c)) = some (φ c')
    cases hc : f c with
    | none => rw [hc, iter_none] at h; cases h
    | some c₂ => rw [hc] at h; rw [hs c c₂ hc]; exact ih c₂ c' h

/-! ### The ledger of stack sizes: each step pushes at most a bounded number of symbols -/

def pushes {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushes q + 1
  | .peek _ _ q => pushes q
  | .pop _ _ q => pushes q
  | .load _ q => pushes q
  | .branch _ q₁ q₂ => pushes q₁ + pushes q₂
  | .goto _ => 0
  | .halt => 0

def total {K : Type} [Fintype K] {Γ : K → Type} (S : ∀ k, List (Γ k)) : ℕ := ∑ k, (S k).length

theorem total_update {K : Type} [Fintype K] [DecidableEq K] {Γ : K → Type}
    (S : ∀ k, List (Γ k)) (k : K) (v : List (Γ k)) :
    total (Function.update S k v) + (S k).length = total S + v.length := by
  unfold total
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have : ∑ j ∈ Finset.univ.erase k, (Function.update S k v j).length =
      ∑ j ∈ Finset.univ.erase k, (S j).length :=
    Finset.sum_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  rw [this, Function.update_self]
  omega

theorem total_stepAux {K : Type} [Fintype K] [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) : ∀ (v : σ) (S : ∀ k, List (Γ k)),
      total (TM2.stepAux q v S).stk ≤ total S + pushes q := by
  induction q with
  | push k f q ih =>
    intro v S
    have h1 := ih v (Function.update S k (f v :: S k))
    have h2 := total_update S k (f v :: S k)
    simp only [List.length_cons] at h2
    simp only [TM2.stepAux, pushes]
    omega
  | peek k f q ih => intro v S; exact ih _ _
  | pop k f q ih =>
    intro v S
    have h1 := ih (f v (S k).head?) (Function.update S k (S k).tail)
    have h2 := total_update S k (S k).tail
    have h3 : (S k).tail.length ≤ (S k).length := by simp
    simp only [TM2.stepAux, pushes]
    omega
  | load f q ih => intro v S; exact ih _ _
  | branch p q₁ q₂ ih₁ ih₂ =>
    intro v S
    simp only [TM2.stepAux, pushes]
    cases p v
    · have := ih₂ v S; simp only [cond_false]; omega
    · have := ih₁ v S; simp only [cond_true]; omega
  | goto f => intro v S; simp [TM2.stepAux, pushes]
  | halt => intro v S; simp [TM2.stepAux, pushes]

def maxPush (M : FinTM2) : ℕ := ∑ l, pushes (M.m l)

theorem total_run (M : FinTM2) : ∀ (n : ℕ) (c c' : M.Cfg), (flip bind M.step)^[n] (some c) = some c' →
    total c'.stk ≤ total c.stk + n * maxPush M := by
  intro n
  induction n with
  | zero => intro c c' h; cases h; simp
  | succ n ih =>
    intro c c' h
    rw [Function.iterate_succ_apply] at h
    change (flip bind M.step)^[n] (M.step c) = some c' at h
    obtain ⟨l, v, S⟩ := c
    cases l with
    | none =>
      change (flip bind M.step)^[n] none = some c' at h
      rw [iter_none] at h; cases h
    | some l =>
      change (flip bind M.step)^[n] (some (TM2.stepAux (M.m l) v S)) = some c' at h
      have h1 := ih _ _ h
      have h2 := total_stepAux (M.m l) v S
      have h3 : pushes (M.m l) ≤ maxPush M :=
        Finset.single_le_sum (f := fun l => pushes (M.m l)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ l)
      change total (TM2.stepAux (M.m l) v S).stk ≤ total S + pushes (M.m l) at h2
      change total c'.stk ≤ total S + (n + 1) * maxPush M
      rw [Nat.succ_mul]
      omega

theorem initList_stk (M : FinTM2) (L : List (M.Γ M.k₀)) :
    (initList M L).stk = Function.update (fun _ => []) M.k₀ L := by
  funext k
  by_cases h : k = M.k₀
  · subst h; simp [initList]
  · simp [initList, h]

theorem haltList_stk (M : FinTM2) (L : List (M.Γ M.k₁)) :
    (haltList M L).stk = Function.update (fun _ => []) M.k₁ L := by
  funext k
  by_cases h : k = M.k₁
  · subst h; simp [haltList]
  · simp [haltList, h]

theorem total_single {K : Type} [Fintype K] [DecidableEq K] {Γ : K → Type} (k : K)
    (L : List (Γ k)) : total (Function.update (fun j => ([] : List (Γ j))) k L) = L.length := by
  have := total_update (fun j => ([] : List (Γ j))) k L
  unfold total at this ⊢
  simp only [List.length_nil, Finset.sum_const_zero, add_zero, zero_add] at this
  exact this

/-! ### The composite machine: run `c₁`, copy its output to `c₂`'s input (through an aux stack),
run `c₂`. Stacks: `K₁ ⊕ (K₂ ⊕ Unit)`; labels: `Λ₁ ⊕ (Λ₂ ⊕ Bool)`; state `σ₁ × σ₂ × Option Γm`. -/


theorem out_len (M : FinTM2) (L0 : List (M.Γ M.k₀)) (L1 : List (M.Γ M.k₁)) (n : ℕ)
    (e : (flip bind M.step)^[n] (some (initList M L0)) = some (haltList M L1)) :
    L1.length ≤ L0.length + n * maxPush M := by
  have := total_run M n _ _ e
  rw [initList_stk, haltList_stk, total_single, total_single] at this
  exact this


/-- Every polynomial with natural coefficients is bounded by `c * (n+1)^k` for some `c` and `k`
(the `PolyBdd` shape of `TickBudget.lean`). -/
theorem poly_eval_le (p : Polynomial ℕ) : ∃ c k : ℕ, ∀ n : ℕ, p.eval n ≤ c * (n + 1) ^ k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨c₁, k₁, h₁⟩ := hp
    obtain ⟨c₂, k₂, h₂⟩ := hq
    refine ⟨c₁ + c₂, max k₁ k₂, fun n => ?_⟩
    have e₁ : (n + 1) ^ k₁ ≤ (n + 1) ^ max k₁ k₂ :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)
    have e₂ : (n + 1) ^ k₂ ≤ (n + 1) ^ max k₁ k₂ :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _)
    rw [Polynomial.eval_add]
    calc p.eval n + q.eval n ≤ c₁ * (n + 1) ^ k₁ + c₂ * (n + 1) ^ k₂ :=
          Nat.add_le_add (h₁ n) (h₂ n)
      _ ≤ c₁ * (n + 1) ^ max k₁ k₂ + c₂ * (n + 1) ^ max k₁ k₂ :=
          Nat.add_le_add (Nat.mul_le_mul_left _ e₁) (Nat.mul_le_mul_left _ e₂)
      _ = (c₁ + c₂) * (n + 1) ^ max k₁ k₂ := by ring
  | monomial i a =>
    refine ⟨a, i, fun n => ?_⟩
    rw [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) i)

/-! ### Alphabet-general budgets (a council helper, not a hub definition)

`WithinA ea eb g T` is the hub's `ComputableWithin` body with the two `Bool`s of
`TM2ComputableAux Bool Bool` replaced by the codes' own alphabets. -/

/-- council helper: a machine computing `g` from `ea`-codes to `eb`-codes within `T a` steps. -/
def WithinA {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (g : α → β)
    (T : α → ℕ) : Prop :=
  ∃ c : Turing.TM2ComputableAux αΓ βΓ,
    ∀ a, Nonempty (Turing.TM2OutputsInTime c.tm ((ea a).map c.inputAlphabet.invFun)
      (some ((eb (g a)).map c.outputAlphabet.invFun)) (T a))

theorem withinA_mono {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (g : α → β)
    (T T' : α → ℕ) (hT : ∀ a, T a ≤ T' a) (h : WithinA ea eb g T) : WithinA ea eb g T' := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun a => ?_⟩
  obtain ⟨⟨e, b⟩⟩ := hc a
  exact ⟨⟨e, le_trans b (hT a)⟩⟩

theorem computableInPolyTime_iff_alpha {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (g : α → β) :
    ComputableInPolyTime ea eb g ↔
      ∃ p : Polynomial ℕ, WithinA ea eb g (fun a => p.eval (ea a).length) := by
  constructor
  · rintro ⟨c⟩
    exact ⟨c.time, c.toTM2ComputableAux, fun a => ⟨c.outputsFun a⟩⟩
  · rintro ⟨p, c, hc⟩
    exact ⟨{ toTM2ComputableAux := c, time := p, outputsFun := fun a => (hc a).some }⟩

theorem withinA_out_len {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (g : α → β) (T : α → ℕ) (h : WithinA ea eb g T) :
    ∃ M : ℕ, ∀ a, (eb (g a)).length ≤ (ea a).length + T a * M := by
  obtain ⟨c, hc⟩ := h
  refine ⟨maxPush c.tm, fun a => ?_⟩
  obtain ⟨⟨⟨n, e⟩, b⟩⟩ := hc a
  change n ≤ T a at b
  have hl := out_len c.tm _ _ n e
  simp only [List.length_map] at hl
  have : n * maxPush c.tm ≤ T a * maxPush c.tm := Nat.mul_le_mul_right _ b
  omega

theorem computableInPolyTime_out_len_alpha {α β αΓ βΓ : Type} (ea : α → List αΓ)
    (eb : β → List βΓ) (g : α → β) (h : ComputableInPolyTime ea eb g) :
    ∃ c k : ℕ, ∀ a, (eb (g a)).length ≤ c * ((ea a).length + 1) ^ k := by
  obtain ⟨p, hp⟩ := (computableInPolyTime_iff_alpha ea eb g).1 h
  obtain ⟨M, hM⟩ := withinA_out_len ea eb g _ hp
  obtain ⟨c, k, hck⟩ := poly_eval_le p
  refine ⟨1 + c * M, k + 1, fun a => ?_⟩
  set n := (ea a).length
  have h1 : n ≤ (n + 1) ^ (k + 1) :=
    (Nat.le_succ n).trans (Nat.le_self_pow (Nat.succ_ne_zero k) _)
  have h2 : (n + 1) ^ k ≤ (n + 1) ^ (k + 1) := Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ k)
  have h3 : p.eval n * M ≤ c * (n + 1) ^ (k + 1) * M :=
    Nat.mul_le_mul_right _ ((hck n).trans (Nat.mul_le_mul_left _ h2))
  calc (eb (g a)).length ≤ n + p.eval n * M := hM a
    _ ≤ (n + 1) ^ (k + 1) + c * (n + 1) ^ (k + 1) * M := Nat.add_le_add h1 h3
    _ = (1 + c * M) * (n + 1) ^ (k + 1) := by ring

/-! ### (1) The graph writer -/

/-- The three side stacks: A (scratch), B (the kept input), O (the output, over `Bool ⊕ Bool`). -/
inductive GS
  | A | B | O
  deriving DecidableEq

instance : Fintype GS := Fintype.ofList [GS.A, GS.B, GS.O] (by intro x; cases x <;> simp)

/-- The five hand-over phases. -/
inductive GP
  | split | restore | grab | emitY | emitX
  deriving DecidableEq

instance : Fintype GP :=
  Fintype.ofList [GP.split, GP.restore, GP.grab, GP.emitY, GP.emitX] (by intro x; cases x <;> simp)

/-- The hub's pair code over `Bool ⊕ Bool` (PEqualNP.Library.encodePair, body byte for byte). -/
def encodePair (p : List Bool × List Bool) : List (Bool ⊕ Bool) :=
  p.1.map Sum.inl ++ p.2.map Sum.inr

theorem map_refl {α : Type} (l : List α) : l.map (Equiv.refl α).invFun = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, ih]; rfl

section Graph

variable (c : TM2ComputableAux Bool Bool)

abbrev GK := c.tm.K ⊕ GS

@[reducible] def GΓ : GK c → Type
  | .inl k => c.tm.Γ k
  | .inr .A => Bool
  | .inr .B => Bool
  | .inr .O => Bool ⊕ Bool

abbrev GΛ := c.tm.Λ ⊕ GP
abbrev Gσ := c.tm.σ × Option Bool

/-- `c`'s statements on the graph machine; `halt` becomes "go to grab". -/
def liftG : TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ → TM2.Stmt (GΓ c) (GΛ c) (Gσ c)
  | .push k f q => .push (.inl k) (fun s => f s.1) (liftG q)
  | .peek k f q => .peek (.inl k) (fun s o => (f s.1 o, s.2)) (liftG q)
  | .pop k f q => .pop (.inl k) (fun s o => (f s.1 o, s.2)) (liftG q)
  | .load f q => .load (fun s => (f s.1, s.2)) (liftG q)
  | .branch p q₁ q₂ => .branch (fun s => p s.1) (liftG q₁) (liftG q₂)
  | .goto f => .goto (fun s => .inl (f s.1))
  | .halt => .goto (fun _ => .inr .grab)

/-- split: pop the input, push each bit onto A and B. -/
def splitG : TM2.Stmt (GΓ c) (GΛ c) (Gσ c) :=
  .pop (.inl c.tm.k₀) (fun s o => (s.1, o.map c.inputAlphabet))
    (.branch (fun s => s.2.isSome)
      (.push (.inr .A) (fun s => s.2.getD false)
        (.push (.inr .B) (fun s => s.2.getD false)
          (.load (fun s => (s.1, none)) (.goto fun _ => .inr .split))))
      (.goto fun _ => .inr .restore))

/-- restore: pour A back onto `c`'s input, then start `c`. -/
def restoreG : TM2.Stmt (GΓ c) (GΛ c) (Gσ c) :=
  .pop (.inr .A) (fun s o => (s.1, o))
    (.branch (fun s => s.2.isSome)
      (.push (.inl c.tm.k₀) (fun s => c.inputAlphabet.symm (s.2.getD false))
        (.load (fun s => (s.1, none)) (.goto fun _ => .inr .restore)))
      (.goto fun _ => .inl c.tm.main))

/-- grab: pour `c`'s answer onto A (decoding). -/
def grabG : TM2.Stmt (GΓ c) (GΛ c) (Gσ c) :=
  .pop (.inl c.tm.k₁) (fun s o => (s.1, o.map c.outputAlphabet))
    (.branch (fun s => s.2.isSome)
      (.push (.inr .A) (fun s => s.2.getD false)
        (.load (fun s => (s.1, none)) (.goto fun _ => .inr .grab)))
      (.goto fun _ => .inr .emitY))

/-- emitY: pour A onto the output as `inr` letters. -/
def emitYG : TM2.Stmt (GΓ c) (GΛ c) (Gσ c) :=
  .pop (.inr .A) (fun s o => (s.1, o))
    (.branch (fun s => s.2.isSome)
      (.push (.inr .O) (fun s => (Sum.inr (s.2.getD false) : Bool ⊕ Bool))
        (.load (fun s => (s.1, none)) (.goto fun _ => .inr .emitY)))
      (.goto fun _ => .inr .emitX))

/-- emitX: pour the kept input B onto the output as `inl` letters, then halt. -/
def emitXG : TM2.Stmt (GΓ c) (GΛ c) (Gσ c) :=
  .pop (.inr .B) (fun s o => (s.1, o))
    (.branch (fun s => s.2.isSome)
      (.push (.inr .O) (fun s => (Sum.inl (s.2.getD false) : Bool ⊕ Bool))
        (.load (fun s => (s.1, none)) (.goto fun _ => .inr .emitX)))
      .halt)

def progG : GΛ c → TM2.Stmt (GΓ c) (GΛ c) (Gσ c)
  | .inl l => liftG c (c.tm.m l)
  | .inr .split => splitG c
  | .inr .restore => restoreG c
  | .inr .grab => grabG c
  | .inr .emitY => emitYG c
  | .inr .emitX => emitXG c

/-- The graph machine: keep the input aside, run `c` on a copy, write `(input, answer)`. -/
def graphTM : FinTM2 where
  K := GK c
  k₀ := .inl c.tm.k₀
  k₁ := .inr .O
  Γ := GΓ c
  Λ := GΛ c
  main := .inr .split
  σ := Gσ c
  initialState := (c.tm.initialState, none)
  Γk₀Fin := c.tm.Γk₀Fin
  m := progG c

def mkG (S : ∀ k, List (c.tm.Γ k)) (a b : List Bool) (o : List (Bool ⊕ Bool)) :
    ∀ k : GK c, List (GΓ c k)
  | .inl k => S k
  | .inr .A => a
  | .inr .B => b
  | .inr .O => o

variable {c}

theorem updG1 [DecidableEq (GK c)] (S : ∀ k, List (c.tm.Γ k)) (a b : List Bool)
    (o : List (Bool ⊕ Bool)) (k : c.tm.K) (v : List (c.tm.Γ k)) :
    Function.update (mkG c S a b o) (.inl k) v = mkG c (Function.update S k v) a b o := by
  funext j
  rcases j with j | j
  · by_cases h : j = k
    · subst h
      exact (Function.update_self _ _ _).trans (Function.update_self j v S).symm
    · exact (Function.update_of_ne (fun e => h (Sum.inl_injective e)) _ _).trans
        (Function.update_of_ne h _ _).symm
  · cases j <;> exact Function.update_of_ne Sum.inr_ne_inl _ _

theorem updGA [DecidableEq (GK c)] (S : ∀ k, List (c.tm.Γ k)) (a b : List Bool)
    (o : List (Bool ⊕ Bool)) (v : List Bool) :
    Function.update (mkG c S a b o) (.inr .A) v = mkG c S v b o := by
  funext j
  rcases j with j | j
  · exact Function.update_of_ne Sum.inl_ne_inr _ _
  · cases j
    · exact Function.update_self _ _ _
    · exact Function.update_of_ne (by intro h; cases h) _ _
    · exact Function.update_of_ne (by intro h; cases h) _ _

theorem updGB [DecidableEq (GK c)] (S : ∀ k, List (c.tm.Γ k)) (a b : List Bool)
    (o : List (Bool ⊕ Bool)) (v : List Bool) :
    Function.update (mkG c S a b o) (.inr .B) v = mkG c S a v o := by
  funext j
  rcases j with j | j
  · exact Function.update_of_ne Sum.inl_ne_inr _ _
  · cases j
    · exact Function.update_of_ne (by intro h; cases h) _ _
    · exact Function.update_self _ _ _
    · exact Function.update_of_ne (by intro h; cases h) _ _

theorem updGO [DecidableEq (GK c)] (S : ∀ k, List (c.tm.Γ k)) (a b : List Bool)
    (o : List (Bool ⊕ Bool)) (v : List (Bool ⊕ Bool)) :
    Function.update (mkG c S a b o) (.inr .O) v = mkG c S a b v := by
  funext j
  rcases j with j | j
  · exact Function.update_of_ne Sum.inl_ne_inr _ _
  · cases j
    · exact Function.update_of_ne (by intro h; cases h) _ _
    · exact Function.update_of_ne (by intro h; cases h) _ _
    · exact Function.update_self _ _ _

def liftCfgG (a b : List Bool) (o : List (Bool ⊕ Bool)) (d : c.tm.Cfg) : (graphTM c).Cfg :=
  ⟨match d.l with
    | some l => some (.inl l)
    | none => some (.inr .grab), (d.var, none), mkG c d.stk a b o⟩

theorem stepAux_liftG (a b : List Bool) (o : List (Bool ⊕ Bool))
    (q : TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ) :
    ∀ (v : c.tm.σ) (S : ∀ k, List (c.tm.Γ k)),
      TM2.stepAux (liftG c q) (v, none) (mkG c S a b o) = liftCfgG a b o (TM2.stepAux q v S) := by
  induction q with
  | push k f q ih =>
    intro v S
    exact (congrArg (TM2.stepAux (liftG c q) (v, none)) (updG1 S a b o k _)).trans (ih _ _)
  | peek k f q ih => intro v S; exact ih _ _
  | pop k f q ih =>
    intro v S
    exact (congrArg (TM2.stepAux (liftG c q) (f v (S k).head?, none))
      (updG1 S a b o k _)).trans (ih _ _)
  | load f q ih => intro v S; simp only [liftG, TM2.stepAux]; exact ih _ _
  | branch p q₁ q₂ ih₁ ih₂ =>
    intro v S
    simp only [liftG, TM2.stepAux]
    cases p v
    · exact ih₂ _ _
    · exact ih₁ _ _
  | goto f => intro v S; rfl
  | halt => intro v S; rfl

theorem simG (a b : List Bool) (o : List (Bool ⊕ Bool)) (d d' : c.tm.Cfg)
    (h : c.tm.step d = some d') :
    (graphTM c).step (liftCfgG a b o d) = some (liftCfgG a b o d') := by
  obtain ⟨l, v, S⟩ := d
  cases l with
  | none => cases h
  | some l =>
    change some (TM2.stepAux (c.tm.m l) v S) = some d' at h
    cases h
    exact congrArg some (stepAux_liftG a b o _ v S)

theorem phaseSplit (i : c.tm.σ) (S : ∀ k, List (c.tm.Γ k)) (o : List (Bool ⊕ Bool))
    (xs : List (c.tm.Γ c.tm.k₀)) :
    ∀ a b : List Bool,
    (flip bind (graphTM c).step)^[xs.length + 1]
      (some ⟨some (.inr .split), (i, none), mkG c (Function.update S c.tm.k₀ xs) a b o⟩) =
      some ⟨some (.inr .restore), (i, none), mkG c (Function.update S c.tm.k₀ [])
        ((xs.map c.inputAlphabet).reverseAux a) ((xs.map c.inputAlphabet).reverseAux b) o⟩ := by
  induction xs with
  | nil =>
    intro a b
    change some (TM2.stepAux (splitG c) _ _) = _
    simp [splitG, TM2.stepAux, mkG, updG1] <;> rfl
  | cons x xs ih =>
    intro a b
    rw [List.length_cons, Function.iterate_succ_apply]
    have hs : flip bind (graphTM c).step (some ⟨some (.inr .split), (i, none),
        mkG c (Function.update S c.tm.k₀ (x :: xs)) a b o⟩) =
        some ⟨some (.inr .split), (i, none),
          mkG c (Function.update S c.tm.k₀ xs) (c.inputAlphabet x :: a)
            (c.inputAlphabet x :: b) o⟩ := by
      change some (TM2.stepAux (splitG c) _ _) = _
      simp [splitG, TM2.stepAux, mkG, updG1, updGA, updGB] <;> rfl
    rw [hs, ih]
    rfl

theorem phaseRestore (i : c.tm.σ) (S : ∀ k, List (c.tm.Γ k)) (b : List Bool)
    (o : List (Bool ⊕ Bool)) (zs : List Bool) :
    ∀ ys : List (c.tm.Γ c.tm.k₀),
    (flip bind (graphTM c).step)^[zs.length + 1]
      (some ⟨some (.inr .restore), (i, none), mkG c (Function.update S c.tm.k₀ ys) zs b o⟩) =
      some ⟨some (.inl c.tm.main), (i, none),
        mkG c (Function.update S c.tm.k₀ ((zs.map c.inputAlphabet.symm).reverseAux ys)) [] b o⟩ := by
  induction zs with
  | nil =>
    intro ys
    change some (TM2.stepAux (restoreG c) _ _) = _
    simp [restoreG, TM2.stepAux, mkG, updGA] <;> rfl
  | cons z zs ih =>
    intro ys
    rw [List.length_cons, Function.iterate_succ_apply]
    have hs : flip bind (graphTM c).step (some ⟨some (.inr .restore), (i, none),
        mkG c (Function.update S c.tm.k₀ ys) (z :: zs) b o⟩) =
        some ⟨some (.inr .restore), (i, none),
          mkG c (Function.update S c.tm.k₀ (c.inputAlphabet.symm z :: ys)) zs b o⟩ := by
      change some (TM2.stepAux (restoreG c) _ _) = _
      simp [restoreG, TM2.stepAux, mkG, updG1, updGA] <;> rfl
    rw [hs, ih]
    rfl

theorem phaseGrab (i : c.tm.σ) (S : ∀ k, List (c.tm.Γ k)) (b : List Bool)
    (o : List (Bool ⊕ Bool)) (ys : List (c.tm.Γ c.tm.k₁)) :
    ∀ acc : List Bool,
    (flip bind (graphTM c).step)^[ys.length + 1]
      (some ⟨some (.inr .grab), (i, none), mkG c (Function.update S c.tm.k₁ ys) acc b o⟩) =
      some ⟨some (.inr .emitY), (i, none),
        mkG c (Function.update S c.tm.k₁ []) ((ys.map c.outputAlphabet).reverseAux acc) b o⟩ := by
  induction ys with
  | nil =>
    intro acc
    change some (TM2.stepAux (grabG c) _ _) = _
    simp [grabG, TM2.stepAux, mkG, updG1] <;> rfl
  | cons y ys ih =>
    intro acc
    rw [List.length_cons, Function.iterate_succ_apply]
    have hs : flip bind (graphTM c).step (some ⟨some (.inr .grab), (i, none),
        mkG c (Function.update S c.tm.k₁ (y :: ys)) acc b o⟩) =
        some ⟨some (.inr .grab), (i, none),
          mkG c (Function.update S c.tm.k₁ ys) (c.outputAlphabet y :: acc) b o⟩ := by
      change some (TM2.stepAux (grabG c) _ _) = _
      simp [grabG, TM2.stepAux, mkG, updG1, updGA] <;> rfl
    rw [hs, ih]
    rfl

theorem phaseEmitY (i : c.tm.σ) (S : ∀ k, List (c.tm.Γ k)) (b : List Bool) (zs : List Bool) :
    ∀ o : List (Bool ⊕ Bool),
    (flip bind (graphTM c).step)^[zs.length + 1]
      (some ⟨some (.inr .emitY), (i, none), mkG c S zs b o⟩) =
      some ⟨some (.inr .emitX), (i, none), mkG c S [] b ((zs.map Sum.inr).reverseAux o)⟩ := by
  induction zs with
  | nil =>
    intro o
    change some (TM2.stepAux (emitYG c) _ _) = _
    simp [emitYG, TM2.stepAux, mkG, updGA] <;> rfl
  | cons z zs ih =>
    intro o
    rw [List.length_cons, Function.iterate_succ_apply]
    have hs : flip bind (graphTM c).step (some ⟨some (.inr .emitY), (i, none),
        mkG c S (z :: zs) b o⟩) =
        some ⟨some (.inr .emitY), (i, none), mkG c S zs b (Sum.inr z :: o)⟩ := by
      change some (TM2.stepAux (emitYG c) _ _) = _
      simp [emitYG, TM2.stepAux, mkG, updGA, updGO] <;> rfl
    rw [hs, ih]
    rfl

theorem phaseEmitX (i : c.tm.σ) (S : ∀ k, List (c.tm.Γ k)) (zs : List Bool) :
    ∀ o : List (Bool ⊕ Bool),
    (flip bind (graphTM c).step)^[zs.length + 1]
      (some ⟨some (.inr .emitX), (i, none), mkG c S [] zs o⟩) =
      some ⟨none, (i, none), mkG c S [] [] ((zs.map Sum.inl).reverseAux o)⟩ := by
  induction zs with
  | nil =>
    intro o
    change some (TM2.stepAux (emitXG c) _ _) = _
    simp [emitXG, TM2.stepAux, mkG, updGB] <;> rfl
  | cons z zs ih =>
    intro o
    rw [List.length_cons, Function.iterate_succ_apply]
    have hs : flip bind (graphTM c).step (some ⟨some (.inr .emitX), (i, none),
        mkG c S [] (z :: zs) o⟩) =
        some ⟨some (.inr .emitX), (i, none), mkG c S [] zs (Sum.inl z :: o)⟩ := by
      change some (TM2.stepAux (emitXG c) _ _) = _
      simp [emitXG, TM2.stepAux, mkG, updGB, updGO] <;> rfl
    rw [hs, ih]
    rfl

theorem initG (L : List (c.tm.Γ c.tm.k₀)) :
    initList (graphTM c) L =
      ⟨some (.inr .split), (c.tm.initialState, none),
        mkG c (Function.update (fun _ => []) c.tm.k₀ L) [] [] []⟩ := by
  show TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext j
  rcases j with j | j
  · by_cases h : j = c.tm.k₀
    · subst h; simp [initList, mkG, graphTM]; rfl
    · simp [initList, mkG, graphTM, h]
  · cases j <;> simp [initList, mkG, graphTM]

theorem haltG (P : List (Bool ⊕ Bool)) :
    (⟨none, (c.tm.initialState, none), mkG c (fun _ => []) [] [] P⟩ : (graphTM c).Cfg) =
      haltList (graphTM c) P := by
  show TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext j
  rcases j with j | j
  · simp [haltList, mkG, graphTM]
  · cases j <;> simp [haltList, mkG, graphTM] <;> rfl

/-- **The run.** If `c` turns `x` into `y` in `n` steps, `graphTM c` turns `x` into
`encodePair (x, y)` in exactly `3 * |x| + 2 * |y| + n + 5` steps. -/
theorem graph_run (x y : List Bool) (n : ℕ)
    (e : (flip bind c.tm.step)^[n] (some (initList c.tm (x.map c.inputAlphabet.symm))) =
      some (haltList c.tm (y.map c.outputAlphabet.symm))) :
    ∃ N, N = 3 * x.length + 2 * y.length + n + 5 ∧
      (flip bind (graphTM c).step)^[N] (some (initList (graphTM c) (x.map c.inputAlphabet.symm))) =
        some (haltList (graphTM c) (encodePair (x, y))) := by
  have e0 : Function.update (fun j => ([] : List (c.tm.Γ j))) c.tm.k₀ [] = fun _ => [] := by
    funext j; simp [Function.update_apply]
  have e1 : Function.update (fun j => ([] : List (c.tm.Γ j))) c.tm.k₁ [] = fun _ => [] := by
    funext j; simp [Function.update_apply]
  have s1 := phaseSplit (c := c) c.tm.initialState (fun _ => []) [] (x.map c.inputAlphabet.symm) [] []
  have hx : (x.map c.inputAlphabet.symm).map c.inputAlphabet = x := by
    simp [List.map_map, Function.comp_def]
  rw [hx, e0] at s1
  simp only [List.reverseAux_eq, List.append_nil, List.length_map] at s1
  have s2 := phaseRestore (c := c) c.tm.initialState (fun _ => []) x.reverse [] x.reverse []
  rw [e0] at s2
  have hx2 : (x.reverse.map c.inputAlphabet.symm).reverseAux [] = x.map c.inputAlphabet.symm := by
    simp [List.reverseAux_eq, List.map_reverse]
  rw [hx2] at s2
  have hS : liftCfgG [] x.reverse [] (initList c.tm (x.map c.inputAlphabet.symm)) =
      ⟨some (.inl c.tm.main), (c.tm.initialState, none),
        mkG c (Function.update (fun _ => []) c.tm.k₀ (x.map c.inputAlphabet.symm)) [] x.reverse []⟩ := by
    unfold liftCfgG; rw [initList_stk]; rfl
  rw [← hS] at s2
  have s3 := iter_sim _ _ _ (simG [] x.reverse []) n _ _ e
  have hH : liftCfgG [] x.reverse [] (haltList c.tm (y.map c.outputAlphabet.symm)) =
      ⟨some (.inr .grab), (c.tm.initialState, none),
        mkG c (Function.update (fun _ => []) c.tm.k₁ (y.map c.outputAlphabet.symm)) [] x.reverse []⟩ := by
    unfold liftCfgG; rw [haltList_stk]; rfl
  rw [hH] at s3
  have s4 := phaseGrab (c := c) c.tm.initialState (fun _ => []) x.reverse [] (y.map c.outputAlphabet.symm) []
  have hy : ((y.map c.outputAlphabet.symm).map c.outputAlphabet).reverseAux [] = y.reverse := by
    simp [List.reverseAux_eq, List.map_map, Function.comp_def]
  rw [hy, e1] at s4
  have s5 := phaseEmitY (c := c) c.tm.initialState (fun _ => []) x.reverse y.reverse []
  have hy2 : (y.reverse.map Sum.inr).reverseAux ([] : List (Bool ⊕ Bool)) = y.map Sum.inr := by
    simp [List.reverseAux_eq, List.map_reverse]
  rw [hy2] at s5
  have s6 := phaseEmitX (c := c) c.tm.initialState (fun _ => []) x.reverse (y.map Sum.inr)
  have hx3 : (x.reverse.map Sum.inl).reverseAux (y.map Sum.inr) = encodePair (x, y) := by
    simp [List.reverseAux_eq, List.map_reverse, encodePair]
  rw [hx3, haltG] at s6
  have hI := initG (c := c) (x.map c.inputAlphabet.symm)
  refine ⟨_, ?_, hI ▸ iter_trans _ (iter_trans _ (iter_trans _ (iter_trans _
    (iter_trans _ s1 s2) s3) s4) s5) s6⟩
  simp only [List.length_map, List.length_reverse]
  omega

end Graph

/-- **The graph writer, budget form.** A machine computing `g` within `T` steps gives one machine
for `x ↦ (x, g x)` into the hub's pair code within `T x + 2 * |g x| + 3 * |x| + 5` steps. -/
theorem computableWithin_graph (g : List Bool → List Bool) (T : List Bool → ℕ)
    (h : WithinA (fun x : List Bool => x) (fun x : List Bool => x) g T) :
    WithinA (fun x : List Bool => x) encodePair (fun x : List Bool => (x, g x))
      (fun x => T x + 2 * (g x).length + 3 * x.length + 5) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨⟨graphTM c, c.inputAlphabet, Equiv.refl (Bool ⊕ Bool)⟩, fun x => ?_⟩
  obtain ⟨⟨⟨n, e⟩, b⟩⟩ := hc x
  change n ≤ T x at b
  obtain ⟨N, hN, run⟩ := graph_run (c := c) x (g x) n e
  refine ⟨⟨⟨N, ?_⟩, ?_⟩⟩
  · have e2 := map_refl (encodePair (x, g x))
    exact run.trans (congrArg (fun l : List (Bool ⊕ Bool) => some (haltList (graphTM c) l)) e2.symm)
  · show N ≤ T x + 2 * (g x).length + 3 * x.length + 5
    omega

/-- **The graph writer, poly-time (the hub's definitions).** For EVERY `g` in the hub's
`ComputableInPolyTime (fun x => x) (fun x => x)`, `x ↦ (x, g x)` is poly-time from `Bool` into
the hub's pair code. -/
theorem computableInPolyTime_graph (g : List Bool → List Bool)
    (hg : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) g) :
    ComputableInPolyTime (fun x : List Bool => x) encodePair (fun x : List Bool => (x, g x)) := by
  obtain ⟨C, K', hC⟩ := computableInPolyTime_out_len_alpha _ _ g hg
  obtain ⟨p, hp⟩ := (computableInPolyTime_iff_alpha _ _ g).1 hg
  refine (computableInPolyTime_iff_alpha _ _ _).2
    ⟨p + Polynomial.C 2 * (Polynomial.C C * (Polynomial.X + 1) ^ K') +
        Polynomial.C 3 * Polynomial.X + Polynomial.C 5,
      withinA_mono _ _ _ _ _ (fun x => ?_) (computableWithin_graph g _ hp)⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one]
  have h1 : (g x).length ≤ C * (x.length + 1) ^ K' := hC x
  generalize C * (x.length + 1) ^ K' = t at *
  omega

/-- Break attempt: the writer is never onto (the pair `([], true :: g [])` is never hit). -/
theorem graph_not_surjective (g : List Bool → List Bool) :
    ¬ Function.Surjective (fun x : List Bool => (x, g x)) := by
  intro hs
  obtain ⟨x, hx⟩ := hs ([], true :: g [])
  have h1 : x = [] := congrArg Prod.fst hx
  subst h1
  have h2 := congrArg (fun p : List Bool × List Bool => p.2.length) hx
  simp at h2

/-! ### (2) Use over the hub's `P` -/

/-- Hub `DecidableInPolyTime` (PEqualNP.Library, body byte for byte). -/
def DecidableInPolyTime {α αΓ : Type} (ea : α → List αΓ) (S : Set α) : Prop :=
  ∃ f : α → Bool, (∀ a, a ∈ S ↔ f a = true) ∧ ComputableInPolyTime ea Computability.encodeBool f

/-- Hub `P` (body byte for byte). -/
def P : Set (Language Bool) :=
  {L | DecidableInPolyTime (fun x : List Bool => x) L}

/-- The hypothesis below is, word for word, the statement of vETM/CompAlpha.lean's
`computableInPolyTime_comp_alpha` ([Lean]+PASS there). -/
abbrev CompAlphaStmt : Prop :=
  ∀ {α β γ αΓ βΓ γΓ : Type} [Fintype βΓ] [Inhabited βΓ]
      (ea : α → List αΓ) (eb : β → List βΓ) (ec : γ → List γΓ) (g : α → β) (h : β → γ),
      ComputableInPolyTime ea eb g → ComputableInPolyTime eb ec h →
        ComputableInPolyTime ea ec (h ∘ g)

/-- (2) **Any computed witness, used.** If a hub verifier `R` (decided over the pair code)
accepts exactly `(x, g x)` for `x ∈ L`, with `g` poly-time, then `L` is in the hub's `P`:
write `(x, g x)`, then run the verifier. -/
theorem P_of_computed_witness (hComp : CompAlphaStmt) {L : Language Bool}
    {R : Set (List Bool × List Bool)} (hR : DecidableInPolyTime encodePair R)
    (g : List Bool → List Bool)
    (hg : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) g)
    (hL : ∀ x : List Bool, x ∈ L ↔ (x, g x) ∈ R) :
    L ∈ P := by
  obtain ⟨f, hf, hc⟩ := hR
  exact ⟨f ∘ (fun x : List Bool => (x, g x)), fun x => (hL x).trans (hf _),
    hComp (fun x : List Bool => x) encodePair Computability.encodeBool
      (fun x : List Bool => (x, g x)) f (computableInPolyTime_graph g hg) hc⟩

end VETM.Graph

#print axioms VETM.Graph.graph_run
#print axioms VETM.Graph.computableWithin_graph
#print axioms VETM.Graph.computableInPolyTime_graph
#print axioms VETM.Graph.graph_not_surjective
#print axioms VETM.Graph.P_of_computed_witness
