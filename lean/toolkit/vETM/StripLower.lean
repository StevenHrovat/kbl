import Mathlib

/-!
# VETM.StripLower: a LOWER bound for the bottom strip; a TM2 machine in `T` steps touches only the top `K * T` symbols of a stack

Built in council session pnp/2026-12-13-1703 (run-1703, Celestia executor, no worker ask).
Created with AI assistance.

Need [R]: kbl layers/pnp/DESK.md open step {Q-deskpnp-015}: "a LOWER bound for stripping a bottom 1
(no theorem says a TM2 machine cannot do it faster than linear; top: 1 step, bottom: `2|x| + 2`
steps, both upper bounds only)". vETM/StripLast.lean (README 2as) gives the upper bound
`2|x| + 2`; this file gives the lower bound.

English first:
* Locality (`outputs_locality`, the reusable brick): for every machine `tm` of Mathlib's `FinTM2`
  there is a number `K tm` (the most `pop`s on any one path through any one label's statement,
  `Finset.univ.sup`, finite because the label type is) such that a run of at most `T` steps from
  configuration `a` to the halting configuration `haltList tm out` leaves every stack as
  `p ++ (stack in a).drop (T * K tm)` for some new top `p`: below the top `T * K` symbols nothing
  is read away. One step pops at most `K` symbols per stack (`stepAux_ext`, `step_ext`), steps add
  (`Ext.trans`, `iterate_ext`).
* Lower bound (`outputs_stripLast_lower`): on the input `0^n 1` (the leading 1 at the BOTTOM,
  least-significant bit first, as StripLast), a machine that outputs `stripLast (0^n 1) = 0^n`
  within `T` steps has `n ≤ K * T`. Why: if `K * T < n`, the input stack still holds a coded 0 and
  the coded bottom 1 at the end of its suffix; the halting configuration's input stack is either
  empty (input stack ≠ output stack) or the output `0^n`, all one letter: either way a contradiction,
  since the input coding is injective.
* Over the hub's `ComputableWithin` (body byte for byte, as in vETM/VETM.lean and StripLast.lean):
  `stripLast_time_lower` (any machine computing `stripLast` within `T` has a `K` with
  `n ≤ K * T (0^n 1)` for every `n`: time at least `(|x| - 1) / K`, linear) and
  `stripLast_not_constTime` (no constant budget works). Together with StripLast's
  `computableWithin_stripLast` (`2|x| + 2`) the bottom strip is linear time, both ways, [Lean]+PASS.
* Contrast (top): StripLead strips a TOP 1 in one step, so the lower bound is specific to the
  bottom: what is far below the top cannot be reached in few steps.
* BREAK (`locality_needs_bound`): the locality depth is `T * K`, not `T`: one step can pop more
  than one symbol (here a one-label machine whose statement pops twice, `K = 2`, reads 2 symbols
  away in its single step), so "one symbol per step" would be false for TM2.

What this does NOT show [open]: the exact constant (the lower bound depends on the machine's `K`);
the pair-code case of StripPair (`encodeNat`) is not restated here (the same locality applies,
not written out).

DMP frame: COUNT = `K * T ≥ n`; WHY-LINK = a step is a bounded statement, so its reach into a stack
is bounded; TICKS = induction on the statement, then on the steps; BREAK = `locality_needs_bound`.
-/

namespace VETM.StripLower
open Turing

/-- Hub definition (`PEqualNP/Defs/CircuitLowerBounds.lean`, body byte for byte, as in VETM.lean). -/
def ComputableWithin {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (g : α → β)
    (T : α → ℕ) : Prop :=
  ∃ c : Turing.TM2ComputableAux Bool Bool,
    ∀ a, Nonempty (Turing.TM2OutputsInTime c.tm ((ea a).map c.inputAlphabet.invFun)
      (some ((eb (g a)).map c.outputAlphabet.invFun)) (T a))

/-- StripLast's strip (vETM/StripLast.lean, copied: toolkit files do not import each other). -/
def stripLast (l : List Bool) : List Bool :=
  if l.getLast? = some true then l.dropLast else l

theorem stripLast_append_true (l : List Bool) : stripLast (l ++ [true]) = l := by
  simp [stripLast]

/-! ## Suffix extension: `L'` keeps `L` below its top `m` symbols -/

/-- `Ext m L L'`: `L'` is some new top `p` on `L.drop m`. -/
def Ext {α : Type} (m : ℕ) (L L' : List α) : Prop := ∃ p, L' = p ++ L.drop m

theorem drop_mono {α : Type} (L : List α) {j j' : ℕ} (h : j ≤ j') :
    ∃ q, L.drop j = q ++ L.drop j' := by
  refine ⟨(L.drop j).take (j' - j), ?_⟩
  have e : L.drop j' = (L.drop j).drop (j' - j) := by
    rw [List.drop_drop]; congr 1; omega
  rw [e, List.take_append_drop]

theorem Ext.refl {α : Type} (L : List α) : Ext 0 L L := ⟨[], by simp⟩

theorem Ext.mono {α : Type} {m m' : ℕ} {L L' : List α} (h : Ext m L L') (hm : m ≤ m') :
    Ext m' L L' := by
  obtain ⟨p, rfl⟩ := h
  obtain ⟨q, hq⟩ := drop_mono L hm
  exact ⟨p ++ q, by rw [hq, List.append_assoc]⟩

theorem Ext.trans {α : Type} {m m' : ℕ} {L L' L'' : List α} (h : Ext m L L')
    (h' : Ext m' L' L'') : Ext (m + m') L L'' := by
  obtain ⟨p, rfl⟩ := h
  obtain ⟨p', rfl⟩ := h'
  rw [List.drop_append, List.drop_drop]
  obtain ⟨q, hq⟩ := drop_mono L (show m + (m' - p.length) ≤ m + m' by omega)
  refine ⟨p' ++ p.drop m' ++ q, ?_⟩
  rw [hq]; simp [List.append_assoc]

theorem Ext.cons {α : Type} (x : α) (L : List α) : Ext 0 L (x :: L) := ⟨[x], by simp⟩

theorem Ext.tail {α : Type} (L : List α) : Ext 1 L L.tail := ⟨[], by simp [List.drop_one]⟩

/-! ## One statement pops at most `pops q` symbols from each stack -/

section
variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- The most `pop`s on one path through a statement. -/
def pops : TM2.Stmt Γ Λ σ → ℕ
  | TM2.Stmt.push _ _ q => pops q
  | TM2.Stmt.peek _ _ q => pops q
  | TM2.Stmt.pop _ _ q => pops q + 1
  | TM2.Stmt.load _ q => pops q
  | TM2.Stmt.branch _ q₁ q₂ => max (pops q₁) (pops q₂)
  | TM2.Stmt.goto _ => 0
  | TM2.Stmt.halt => 0

theorem stepAux_ext (q : TM2.Stmt Γ Λ σ) :
    ∀ (v : σ) (S : ∀ k, List (Γ k)) (k : K), Ext (pops q) (S k) ((TM2.stepAux q v S).stk k) := by
  induction q with
  | push k' f q ih =>
    intro v S k
    have h0 : Ext 0 (S k) (Function.update S k' (f v :: S k') k) := by
      by_cases hk : k = k'
      · subst hk; simp only [Function.update_self]; exact Ext.cons _ _
      · rw [Function.update_of_ne hk]; exact Ext.refl _
    have := h0.trans (ih v _ k)
    simpa [pops, TM2.stepAux] using this
  | peek k' f q ih =>
    intro v S k
    simpa [pops, TM2.stepAux] using ih (f v (S k').head?) S k
  | pop k' f q ih =>
    intro v S k
    have h0 : Ext 1 (S k) (Function.update S k' (S k').tail k) := by
      by_cases hk : k = k'
      · subst hk; simp only [Function.update_self]; exact Ext.tail _
      · rw [Function.update_of_ne hk]; exact (Ext.refl _).mono (Nat.zero_le _)
    have := h0.trans (ih (f v (S k').head?) _ k)
    have e : 1 + pops q = pops (TM2.Stmt.pop k' f q) := by simp [pops]; omega
    rw [e] at this
    simpa [TM2.stepAux] using this
  | load a q ih =>
    intro v S k
    simpa [pops, TM2.stepAux] using ih (a v) S k
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v S k
    simp only [pops, TM2.stepAux]
    cases f v
    · exact (ih₂ v S k).mono (le_max_right _ _)
    · exact (ih₁ v S k).mono (le_max_left _ _)
  | goto f =>
    intro v S k
    simpa [pops, TM2.stepAux] using Ext.refl (S k)
  | halt =>
    intro v S k
    simpa [pops, TM2.stepAux] using Ext.refl (S k)

end

/-! ## Steps of a `FinTM2` -/

/-- The machine's pop bound: the most `pop`s on one path of any label's statement. -/
noncomputable def popBound (tm : FinTM2) : ℕ :=
  @Finset.sup _ _ _ _ (@Finset.univ tm.Λ tm.ΛFin) (fun l => pops (tm.m l))

theorem step_ext (tm : FinTM2) {c c' : tm.Cfg} (h : tm.step c = some c') (k : tm.K) :
    Ext (popBound tm) (c.stk k) (c'.stk k) := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [FinTM2.step, TM2.step] at h
  | some l =>
    simp only [FinTM2.step, TM2.step] at h
    have h' := Option.some.inj h
    subst h'
    have hle : pops (tm.m l) ≤ popBound tm :=
      @Finset.le_sup _ _ _ _ (@Finset.univ tm.Λ tm.ΛFin) (fun l => pops (tm.m l)) l
        (@Finset.mem_univ _ tm.ΛFin l)
    exact (stepAux_ext (tm.m l) v S k).mono hle

theorem iterate_ext (tm : FinTM2) (a : tm.Cfg) :
    ∀ (n : ℕ) (c : tm.Cfg), (flip bind tm.step)^[n] (some a) = some c →
      ∀ k, Ext (n * popBound tm) (a.stk k) (c.stk k) := by
  intro n
  induction n with
  | zero =>
    intro c h k
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
    subst h; simpa using Ext.refl (a.stk k)
  | succ n ih =>
    intro c h k
    rw [Function.iterate_succ_apply'] at h
    cases hb : (flip bind tm.step)^[n] (some a) with
    | none => rw [hb] at h; exact absurd h (by simp [flip, Option.bind])
    | some b =>
      rw [hb] at h
      have hs : tm.step b = some c := h
      have := (ih b hb k).trans (step_ext tm hs k)
      simpa [Nat.succ_mul] using this

/-- **Locality.** In at most `T` steps a `FinTM2` run changes each stack only in its top
`T * popBound tm` symbols. -/
theorem outputs_locality (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (out : List (tm.Γ tm.k₁)) (T : ℕ)
    (h : TM2OutputsInTime tm l (some out) T) (k : tm.K) :
    ∃ p, (haltList tm out).stk k = p ++ ((initList tm l).stk k).drop (T * popBound tm) := by
  have e := h.evals_in_steps
  have hx := iterate_ext tm (initList tm l) h.steps (haltList tm out) (by simpa using e) k
  exact hx.mono (Nat.mul_le_mul_right _ h.steps_le_m)

/-! ## The lower bound for the bottom strip -/

theorem initList_stk_k₀ (tm : FinTM2) (l : List (tm.Γ tm.k₀)) :
    (initList tm l).stk tm.k₀ = l := by
  simp [initList]

theorem haltList_replicate_allEq (tm : FinTM2) (n : ℕ) (e : tm.Γ tm.k₁) (k : tm.K) :
    ∀ x ∈ (haltList tm (List.replicate n e)).stk k,
      ∀ y ∈ (haltList tm (List.replicate n e)).stk k, x = y := by
  simp only [haltList]
  split_ifs with hk
  · subst hk
    intro x hx y hy
    simp only [eq_mpr_eq_cast, cast_eq] at hx hy
    rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy]
  · simp

/-- **Lower bound.** A machine that maps `0^n 1` (bottom 1) to `0^n` within `T` steps has
`n ≤ popBound * T`. -/
theorem outputs_stripLast_lower (c : TM2ComputableAux Bool Bool) (n T : ℕ)
    (h : TM2OutputsInTime c.tm ((List.replicate n false ++ [true]).map c.inputAlphabet.invFun)
      (some ((List.replicate n false).map c.outputAlphabet.invFun)) T) :
    n ≤ popBound c.tm * T := by
  by_contra hlt'
  have hlt := Nat.lt_of_not_le hlt'
  obtain ⟨p, hp⟩ := outputs_locality c.tm _ _ T h c.tm.k₀
  rw [initList_stk_k₀, List.map_replicate] at hp
  have hall := haltList_replicate_allEq c.tm n (c.outputAlphabet.invFun false) c.tm.k₀
  rw [hp] at hall
  set j := T * popBound c.tm with hj
  have hjn : j < n := by rw [hj, Nat.mul_comm]; exact hlt
  have hdrop : (List.replicate n false ++ [true]).drop j = List.replicate (n - j) false ++ [true] := by
    rw [List.drop_append_of_le_length (by simp; omega), List.drop_replicate]
  have m0 : c.inputAlphabet.invFun false ∈
      p ++ ((List.replicate n false ++ [true]).map c.inputAlphabet.invFun).drop j := by
    rw [← List.map_drop, hdrop]
    simp only [List.mem_append, List.mem_map, List.mem_replicate, List.mem_singleton]
    exact Or.inr ⟨false, Or.inl ⟨by omega, rfl⟩, rfl⟩
  have m1 : c.inputAlphabet.invFun true ∈
      p ++ ((List.replicate n false ++ [true]).map c.inputAlphabet.invFun).drop j := by
    rw [← List.map_drop, hdrop]
    simp only [List.mem_append, List.mem_map, List.mem_replicate, List.mem_singleton]
    exact Or.inr ⟨true, Or.inr rfl, rfl⟩
  have heq := hall _ m0 _ m1
  have : false = true := c.inputAlphabet.symm.injective heq
  exact absurd this (by decide)

/-- Over the hub's `ComputableWithin`: any machine for `stripLast` within `T` needs
`n ≤ K * T (0^n 1)` for every `n`, with `K` the machine's pop bound (time linear in `|x|`). -/
theorem stripLast_time_lower (T : List Bool → ℕ) (h : ComputableWithin id id stripLast T) :
    ∃ K : ℕ, ∀ n : ℕ, n ≤ K * T (List.replicate n false ++ [true]) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨popBound c.tm, fun n => ?_⟩
  obtain ⟨hr⟩ := hc (List.replicate n false ++ [true])
  simp only [id, stripLast_append_true] at hr
  exact outputs_stripLast_lower c n _ hr

/-- No constant budget computes the bottom strip. -/
theorem stripLast_not_constTime (C : ℕ) : ¬ ComputableWithin id id stripLast (fun _ => C) := by
  intro h
  obtain ⟨K, hK⟩ := stripLast_time_lower _ h
  have := hK (K * C + 1)
  simp at this

/-! ## BREAK: the locality depth is `T * K`, not `T` -/

/-- A one-label machine whose statement pops twice and halts. -/
def pop2 : TM2.Stmt (fun _ : Unit => Bool) Unit Unit :=
  TM2.Stmt.pop () (fun v _ => v) (TM2.Stmt.pop () (fun v _ => v) TM2.Stmt.halt)

theorem pop2_pops : pops pop2 = 2 := rfl

/-- One step of `pop2` reads two symbols away: "one symbol per step" is false for TM2. -/
theorem locality_needs_bound :
    (TM2.stepAux pop2 () (fun _ => [true, false, true])).stk () = [true] ∧
      ¬ Ext 1 [true, false, true] [true] := by
  refine ⟨rfl, ?_⟩
  rintro ⟨p, hp⟩
  have := congrArg List.length hp
  simp at this

end VETM.StripLower
