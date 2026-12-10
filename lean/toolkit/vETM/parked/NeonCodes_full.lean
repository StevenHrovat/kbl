import Mathlib

/-!
# vETM bricks: time-bounded machines that chain, in the hub's own definitions

English first: if one machine computes `g` within `T₁` steps and another computes `h` within `T₂`
steps, one machine computes `h ∘ g` within `K * (T₁ a + T₂ (g a) + (ea a).length + 1)` steps:
the step counts add, plus a copy of the hand-over.

`DecidableWithin` and `ComputableWithin` below are the hub's `PEqualNP.CircuitLowerBounds`
definitions, bodies copied byte for byte (pnp closure 695e454d3e42), in a local namespace so this
file compiles against Mathlib alone. In a hand-in: delete the two local definitions, add
`import PEqualNP.Defs.CircuitLowerBounds` and `open PEqualNP.CircuitLowerBounds`.

The machine construction (`compTM`, `comp_run`, `out_len`, the `copyA`/`copyB` bridge) is the
council's ETM-pack proof of hub task 9752f32939b0 by Claude Opus (council
opengoat/etm-pack/runs/claude/E5.lean, 2026-12-10), reused unchanged; the new bricks are at the end.

Poly-time section (end of file): the hub's `PEqualNP.Library.ComputableInPolyTime`,
`DecidableInPolyTime`, `P`, `PolyTimeReducible` (bodies byte for byte, pnp closure 6b010a357760)
and bricks that read them as `ComputableWithin` budgets, plus the start-setting packaging
(`StartSetting`, `RunsFrom`, `DecidesFrom`; first author StevenHrovat, DMP, in comments only).

DMP gloss: [S] "I called DMP an Existence Turing Machine (ETM)" (gravity PREP.md 1315-1317).
[S] O-ETM-1 (Steven, 2026-12-10 18:06): a competent ETM = time-bounded machines that chain
together with step counts adding up. [S] "vETM" is Steven's name (limit docs/vETM-E0-CLM-design.md).
[S] Steven, 2026-12-10 21:25: "Yes, that's what I meant :) This is the vAPI and SU(5) typed vIIs
with rotation" (glossary reading only; SU(5) typing and rotation are not formalized here).
-/

/-! Definitions copied verbatim (body) from the hub file `PEqualNP/Defs/CircuitLowerBounds.lean`
(OpenGoat pnp closure 695e454d3e42, lines 181-199), placed in a local namespace so the file
compiles against Mathlib alone. -/
namespace VETM

def DecidableWithin {α : Type} (ea : α → List Bool) (S : Set α) (T : α → ℕ) : Prop :=
  ∃ (f : α → Bool) (c : Turing.TM2ComputableAux Bool Bool), (∀ a, a ∈ S ↔ f a = true) ∧
    ∀ a, Nonempty (Turing.TM2OutputsInTime c.tm ((ea a).map c.inputAlphabet.invFun)
      (some ((Computability.encodeBool (f a)).map c.outputAlphabet.invFun)) (T a))

def ComputableWithin {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (g : α → β)
    (T : α → ℕ) : Prop :=
  ∃ c : Turing.TM2ComputableAux Bool Bool,
    ∀ a, Nonempty (Turing.TM2OutputsInTime c.tm ((ea a).map c.inputAlphabet.invFun)
      (some ((eb (g a)).map c.outputAlphabet.invFun)) (T a))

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
run `c₂`. Stacks: `K₁ ⊕ (K₂ ⊕ Unit)`; labels: `Λ₁ ⊕ (Λ₂ ⊕ Bool)`; state `σ₁ × σ₂ × Option Bool`. -/

section Comp

variable (c₁ c₂ : TM2ComputableAux Bool Bool)

abbrev CK := c₁.tm.K ⊕ (c₂.tm.K ⊕ Unit)

@[reducible] def CΓ : CK c₁ c₂ → Type
  | .inl k => c₁.tm.Γ k
  | .inr (.inl k) => c₂.tm.Γ k
  | .inr (.inr _) => Bool

abbrev CΛ := c₁.tm.Λ ⊕ (c₂.tm.Λ ⊕ Bool)
abbrev Cσ := c₁.tm.σ × c₂.tm.σ × Option Bool

def lift₁ : TM2.Stmt c₁.tm.Γ c₁.tm.Λ c₁.tm.σ → TM2.Stmt (CΓ c₁ c₂) (CΛ c₁ c₂) (Cσ c₁ c₂)
  | .push k f q => .push (.inl k) (fun s => f s.1) (lift₁ q)
  | .peek k f q => .peek (.inl k) (fun s o => (f s.1 o, s.2)) (lift₁ q)
  | .pop k f q => .pop (.inl k) (fun s o => (f s.1 o, s.2)) (lift₁ q)
  | .load f q => .load (fun s => (f s.1, s.2)) (lift₁ q)
  | .branch p q₁ q₂ => .branch (fun s => p s.1) (lift₁ q₁) (lift₁ q₂)
  | .goto f => .goto (fun s => .inl (f s.1))
  | .halt => .goto (fun _ => .inr (.inr false))

def lift₂ : TM2.Stmt c₂.tm.Γ c₂.tm.Λ c₂.tm.σ → TM2.Stmt (CΓ c₁ c₂) (CΛ c₁ c₂) (Cσ c₁ c₂)
  | .push k f q => .push (.inr (.inl k)) (fun s => f s.2.1) (lift₂ q)
  | .peek k f q => .peek (.inr (.inl k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (lift₂ q)
  | .pop k f q => .pop (.inr (.inl k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (lift₂ q)
  | .load f q => .load (fun s => (s.1, f s.2.1, s.2.2)) (lift₂ q)
  | .branch p q₁ q₂ => .branch (fun s => p s.2.1) (lift₂ q₁) (lift₂ q₂)
  | .goto f => .goto (fun s => .inr (.inl (f s.2.1)))
  | .halt => .halt

/-- phase A: pour `c₁`'s output stack onto the aux stack (reversing, decoding to `Bool`). -/
def copyA : TM2.Stmt (CΓ c₁ c₂) (CΛ c₁ c₂) (Cσ c₁ c₂) :=
  .pop (.inl c₁.tm.k₁) (fun s o => (s.1, s.2.1, o.map c₁.outputAlphabet))
    (.branch (fun s => s.2.2.isSome)
      (.push (.inr (.inr ())) (fun s => s.2.2.getD false)
        (.load (fun s => (s.1, s.2.1, none)) (.goto fun _ => .inr (.inr false))))
      (.goto fun _ => .inr (.inr true)))

/-- phase B: pour the aux stack onto `c₂`'s input stack (reversing again, encoding), then start `c₂`. -/
def copyB : TM2.Stmt (CΓ c₁ c₂) (CΛ c₁ c₂) (Cσ c₁ c₂) :=
  .pop (.inr (.inr ())) (fun s o => (s.1, s.2.1, o))
    (.branch (fun s => s.2.2.isSome)
      (.push (.inr (.inl c₂.tm.k₀)) (fun s => c₂.inputAlphabet.symm (s.2.2.getD false))
        (.load (fun s => (s.1, s.2.1, none)) (.goto fun _ => .inr (.inr true))))
      (.goto fun _ => .inr (.inl c₂.tm.main)))

def compProg : CΛ c₁ c₂ → TM2.Stmt (CΓ c₁ c₂) (CΛ c₁ c₂) (Cσ c₁ c₂)
  | .inl l => lift₁ c₁ c₂ (c₁.tm.m l)
  | .inr (.inl l) => lift₂ c₁ c₂ (c₂.tm.m l)
  | .inr (.inr false) => copyA c₁ c₂
  | .inr (.inr true) => copyB c₁ c₂

def compTM : FinTM2 where
  K := CK c₁ c₂
  k₀ := .inl c₁.tm.k₀
  k₁ := .inr (.inl c₂.tm.k₁)
  Γ := CΓ c₁ c₂
  Λ := CΛ c₁ c₂
  main := .inl c₁.tm.main
  σ := Cσ c₁ c₂
  initialState := (c₁.tm.initialState, c₂.tm.initialState, none)
  Γk₀Fin := c₁.tm.Γk₀Fin
  m := compProg c₁ c₂

def mkStk (S₁ : ∀ k, List (c₁.tm.Γ k)) (S₂ : ∀ k, List (c₂.tm.Γ k)) (x : List Bool) :
    ∀ k : CK c₁ c₂, List (CΓ c₁ c₂ k)
  | .inl k => S₁ k
  | .inr (.inl k) => S₂ k
  | .inr (.inr _) => x

variable {c₁ c₂}

theorem upd1 [DecidableEq (CK c₁ c₂)] (S₁ : ∀ k, List (c₁.tm.Γ k)) (S₂ : ∀ k, List (c₂.tm.Γ k))
    (x : List Bool) (k : c₁.tm.K) (v : List (c₁.tm.Γ k)) :
    Function.update (mkStk c₁ c₂ S₁ S₂ x) (.inl k) v = mkStk c₁ c₂ (Function.update S₁ k v) S₂ x := by
  funext j
  rcases j with j | j | j
  · by_cases h : j = k
    · subst h
      exact (Function.update_self _ _ _).trans (Function.update_self j v S₁).symm
    · exact (Function.update_of_ne (fun e => h (Sum.inl_injective e)) _ _).trans
        (Function.update_of_ne h _ _).symm
  · exact Function.update_of_ne Sum.inr_ne_inl _ _
  · exact Function.update_of_ne Sum.inr_ne_inl _ _

theorem upd2 [DecidableEq (CK c₁ c₂)] (S₁ : ∀ k, List (c₁.tm.Γ k)) (S₂ : ∀ k, List (c₂.tm.Γ k))
    (x : List Bool) (k : c₂.tm.K) (v : List (c₂.tm.Γ k)) :
    Function.update (mkStk c₁ c₂ S₁ S₂ x) (.inr (.inl k)) v =
      mkStk c₁ c₂ S₁ (Function.update S₂ k v) x := by
  funext j
  rcases j with j | j | j
  · exact Function.update_of_ne Sum.inl_ne_inr _ _
  · by_cases h : j = k
    · subst h
      exact (Function.update_self _ _ _).trans (Function.update_self j v S₂).symm
    · exact (Function.update_of_ne (fun e => h (Sum.inl_injective (Sum.inr_injective e))) _ _).trans
        (Function.update_of_ne h _ _).symm
  · exact Function.update_of_ne (fun e => Sum.inr_ne_inl (Sum.inr_injective e)) _ _

theorem upd3 [DecidableEq (CK c₁ c₂)] (S₁ : ∀ k, List (c₁.tm.Γ k)) (S₂ : ∀ k, List (c₂.tm.Γ k))
    (x : List Bool) (u : Unit) (v : List Bool) :
    Function.update (mkStk c₁ c₂ S₁ S₂ x) (.inr (.inr u)) v = mkStk c₁ c₂ S₁ S₂ v := by
  funext j
  rcases j with j | j | j
  · exact Function.update_of_ne Sum.inl_ne_inr _ _
  · exact Function.update_of_ne (fun e => Sum.inl_ne_inr (Sum.inr_injective e)) _ _
  · cases j; cases u; exact Function.update_self _ _ _

/-! #### simulation of `c₁` -/

def liftCfg₁ (r : c₂.tm.σ × Option Bool) (S₂ : ∀ k, List (c₂.tm.Γ k)) (x : List Bool)
    (c : c₁.tm.Cfg) : (compTM c₁ c₂).Cfg :=
  ⟨match c.l with
    | some l => some (.inl l)
    | none => some (.inr (.inr false)), (c.var, r), mkStk c₁ c₂ c.stk S₂ x⟩

theorem stepAux_lift₁ (r : c₂.tm.σ × Option Bool) (S₂ : ∀ k, List (c₂.tm.Γ k)) (x : List Bool)
    (q : TM2.Stmt c₁.tm.Γ c₁.tm.Λ c₁.tm.σ) : ∀ (v : c₁.tm.σ) (S₁ : ∀ k, List (c₁.tm.Γ k)),
      TM2.stepAux (lift₁ c₁ c₂ q) (v, r) (mkStk c₁ c₂ S₁ S₂ x) =
        liftCfg₁ r S₂ x (TM2.stepAux q v S₁) := by
  induction q with
  | push k f q ih =>
    intro v S₁
    exact (congrArg (TM2.stepAux (lift₁ c₁ c₂ q) (v, r)) (upd1 S₁ S₂ x k _)).trans (ih _ _)
  | peek k f q ih => intro v S₁; exact ih _ _
  | pop k f q ih =>
    intro v S₁
    exact (congrArg (TM2.stepAux (lift₁ c₁ c₂ q) (f v (S₁ k).head?, r))
      (upd1 S₁ S₂ x k _)).trans (ih _ _)
  | load f q ih => intro v S₁; simp only [lift₁, TM2.stepAux]; exact ih _ _
  | branch p q₁ q₂ ih₁ ih₂ =>
    intro v S₁
    simp only [lift₁, TM2.stepAux]
    cases p v
    · exact ih₂ _ _
    · exact ih₁ _ _
  | goto f => intro v S₁; rfl
  | halt => intro v S₁; rfl

theorem sim₁ (r : c₂.tm.σ × Option Bool) (S₂ : ∀ k, List (c₂.tm.Γ k)) (x : List Bool)
    (c c' : c₁.tm.Cfg) (h : c₁.tm.step c = some c') :
    (compTM c₁ c₂).step (liftCfg₁ r S₂ x c) = some (liftCfg₁ r S₂ x c') := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => cases h
  | some l =>
    change some (TM2.stepAux (c₁.tm.m l) v S) = some c' at h
    cases h
    exact congrArg some (stepAux_lift₁ r S₂ x _ v S)

/-! #### simulation of `c₂` -/

def liftCfg₂ (v₁ : c₁.tm.σ) (o : Option Bool) (S₁ : ∀ k, List (c₁.tm.Γ k)) (x : List Bool)
    (c : c₂.tm.Cfg) : (compTM c₁ c₂).Cfg :=
  ⟨c.l.map (fun l => .inr (.inl l)), (v₁, c.var, o), mkStk c₁ c₂ S₁ c.stk x⟩

theorem stepAux_lift₂ (v₁ : c₁.tm.σ) (o : Option Bool) (S₁ : ∀ k, List (c₁.tm.Γ k)) (x : List Bool)
    (q : TM2.Stmt c₂.tm.Γ c₂.tm.Λ c₂.tm.σ) : ∀ (v : c₂.tm.σ) (S₂ : ∀ k, List (c₂.tm.Γ k)),
      TM2.stepAux (lift₂ c₁ c₂ q) (v₁, v, o) (mkStk c₁ c₂ S₁ S₂ x) =
        liftCfg₂ v₁ o S₁ x (TM2.stepAux q v S₂) := by
  induction q with
  | push k f q ih =>
    intro v S₂
    exact (congrArg (TM2.stepAux (lift₂ c₁ c₂ q) (v₁, v, o)) (upd2 S₁ S₂ x k _)).trans (ih _ _)
  | peek k f q ih => intro v S₂; exact ih _ _
  | pop k f q ih =>
    intro v S₂
    exact (congrArg (TM2.stepAux (lift₂ c₁ c₂ q) (v₁, f v (S₂ k).head?, o))
      (upd2 S₁ S₂ x k _)).trans (ih _ _)
  | load f q ih => intro v S₂; simp only [lift₂, TM2.stepAux]; exact ih _ _
  | branch p q₁ q₂ ih₁ ih₂ =>
    intro v S₂
    simp only [lift₂, TM2.stepAux]
    cases p v
    · exact ih₂ _ _
    · exact ih₁ _ _
  | goto f => intro v S₂; rfl
  | halt => intro v S₂; rfl

theorem sim₂ (v₁ : c₁.tm.σ) (o : Option Bool) (S₁ : ∀ k, List (c₁.tm.Γ k)) (x : List Bool)
    (c c' : c₂.tm.Cfg) (h : c₂.tm.step c = some c') :
    (compTM c₁ c₂).step (liftCfg₂ v₁ o S₁ x c) = some (liftCfg₂ v₁ o S₁ x c') := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => cases h
  | some l =>
    change some (TM2.stepAux (c₂.tm.m l) v S) = some c' at h
    cases h
    exact congrArg some (stepAux_lift₂ v₁ o S₁ x _ v S)

/-! #### the copy phases -/

theorem phaseA (i₁ : c₁.tm.σ) (i₂ : c₂.tm.σ) (S₁ : ∀ k, List (c₁.tm.Γ k))
    (S₂ : ∀ k, List (c₂.tm.Γ k)) (xs : List (c₁.tm.Γ c₁.tm.k₁)) : ∀ acc : List Bool,
    (flip bind (compTM c₁ c₂).step)^[xs.length + 1]
      (some ⟨some (.inr (.inr false)), (i₁, i₂, none),
        mkStk c₁ c₂ (Function.update S₁ c₁.tm.k₁ xs) S₂ acc⟩) =
      some ⟨some (.inr (.inr true)), (i₁, i₂, none),
        mkStk c₁ c₂ (Function.update S₁ c₁.tm.k₁ []) S₂ ((xs.map c₁.outputAlphabet).reverseAux acc)⟩ := by
  induction xs with
  | nil =>
    intro acc
    change some (TM2.stepAux (copyA c₁ c₂) _ _) = _
    simp [copyA, TM2.stepAux, mkStk, upd1] <;> rfl
  | cons x xs ih =>
    intro acc
    rw [List.length_cons, Function.iterate_succ_apply]
    have hs : flip bind (compTM c₁ c₂).step (some ⟨some (.inr (.inr false)), (i₁, i₂, none),
        mkStk c₁ c₂ (Function.update S₁ c₁.tm.k₁ (x :: xs)) S₂ acc⟩) =
        some ⟨some (.inr (.inr false)), (i₁, i₂, none),
          mkStk c₁ c₂ (Function.update S₁ c₁.tm.k₁ xs) S₂ (c₁.outputAlphabet x :: acc)⟩ := by
      change some (TM2.stepAux (copyA c₁ c₂) _ _) = _
      simp [copyA, TM2.stepAux, mkStk, upd1, upd3] <;> rfl
    rw [hs, ih]
    rfl

theorem phaseB (i₁ : c₁.tm.σ) (i₂ : c₂.tm.σ) (S₁ : ∀ k, List (c₁.tm.Γ k))
    (S₂ : ∀ k, List (c₂.tm.Γ k)) (zs : List Bool) : ∀ ys : List (c₂.tm.Γ c₂.tm.k₀),
    (flip bind (compTM c₁ c₂).step)^[zs.length + 1]
      (some ⟨some (.inr (.inr true)), (i₁, i₂, none),
        mkStk c₁ c₂ S₁ (Function.update S₂ c₂.tm.k₀ ys) zs⟩) =
      some ⟨some (.inr (.inl c₂.tm.main)), (i₁, i₂, none),
        mkStk c₁ c₂ S₁ (Function.update S₂ c₂.tm.k₀ ((zs.map c₂.inputAlphabet.symm).reverseAux ys)) []⟩ := by
  induction zs with
  | nil =>
    intro ys
    change some (TM2.stepAux (copyB c₁ c₂) _ _) = _
    simp [copyB, TM2.stepAux, mkStk, upd3] <;> rfl
  | cons z zs ih =>
    intro ys
    rw [List.length_cons, Function.iterate_succ_apply]
    have hs : flip bind (compTM c₁ c₂).step (some ⟨some (.inr (.inr true)), (i₁, i₂, none),
        mkStk c₁ c₂ S₁ (Function.update S₂ c₂.tm.k₀ ys) (z :: zs)⟩) =
        some ⟨some (.inr (.inr true)), (i₁, i₂, none),
          mkStk c₁ c₂ S₁ (Function.update S₂ c₂.tm.k₀ (c₂.inputAlphabet.symm z :: ys)) zs⟩ := by
      change some (TM2.stepAux (copyB c₁ c₂) _ _) = _
      simp [copyB, TM2.stepAux, mkStk, upd2, upd3] <;> rfl
    rw [hs, ih]
    rfl

/-! #### the whole run: c₁, phase A, phase B, c₂ -/

theorem comp_run (L0 : List (c₁.tm.Γ c₁.tm.k₀)) (B : List Bool) (Lo : List (c₂.tm.Γ c₂.tm.k₁))
    (n₁ n₂ : ℕ)
    (e₁ : (flip bind c₁.tm.step)^[n₁] (some (initList c₁.tm L0)) =
      some (haltList c₁.tm (B.map c₁.outputAlphabet.symm)))
    (e₂ : (flip bind c₂.tm.step)^[n₂] (some (initList c₂.tm (B.map c₂.inputAlphabet.symm))) =
      some (haltList c₂.tm Lo)) :
    ∃ N, N ≤ n₂ + 2 * B.length + 2 + n₁ ∧
      (flip bind (compTM c₁ c₂).step)^[N] (some (initList (compTM c₁ c₂) L0)) =
        some (haltList (compTM c₁ c₂) Lo) := by
  have hI : initList (compTM c₁ c₂) L0 =
      liftCfg₁ (c₂.tm.initialState, none) (fun _ => []) [] (initList c₁.tm L0) := by
    show TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
    congr 1
    funext j
    rcases j with j | j | j
    · by_cases h : j = c₁.tm.k₀
      · subst h; simp [initList, mkStk, compTM]; rfl
      · simp [initList, mkStk, compTM, h]
    · simp [initList, mkStk, compTM]
    · simp [initList, mkStk, compTM]
  have s1 := iter_sim _ _ _ (sim₁ (c₂.tm.initialState, none) (fun _ => []) []) n₁ _ _ e₁
  have hH : liftCfg₁ (c₂.tm.initialState, none) (fun _ => []) []
      (haltList c₁.tm (B.map c₁.outputAlphabet.symm)) =
      ⟨some (.inr (.inr false)), (c₁.tm.initialState, c₂.tm.initialState, none),
        mkStk c₁ c₂ (Function.update (fun _ => []) c₁.tm.k₁ (B.map c₁.outputAlphabet.symm))
          (fun _ => []) []⟩ := by
    unfold liftCfg₁; rw [haltList_stk]; rfl
  rw [hH] at s1
  have s2 := phaseA (c₂ := c₂) c₁.tm.initialState c₂.tm.initialState (fun _ => []) (fun _ => [])
    (B.map c₁.outputAlphabet.symm) []
  have hB : ((B.map c₁.outputAlphabet.symm).map c₁.outputAlphabet).reverseAux [] = B.reverse := by
    simp [List.reverseAux_eq, List.map_map, Function.comp_def]
  rw [hB] at s2
  have s3 := phaseB c₁.tm.initialState c₂.tm.initialState
    (Function.update (fun _ => []) c₁.tm.k₁ []) (fun _ => []) B.reverse []
  have e2 : Function.update (fun j => ([] : List (c₂.tm.Γ j))) c₂.tm.k₀ [] = fun _ => [] := by
    funext j; simp [Function.update_apply]
  have hB2 : (B.reverse.map c₂.inputAlphabet.symm).reverseAux [] = B.map c₂.inputAlphabet.symm := by
    simp [List.reverseAux_eq, List.map_reverse]
  rw [e2, hB2] at s3
  have s4 := iter_sim _ _ _
    (sim₂ c₁.tm.initialState none (Function.update (fun _ => []) c₁.tm.k₁ []) []) n₂ _ _ e₂
  have hS4 : liftCfg₂ c₁.tm.initialState none (Function.update (fun _ => []) c₁.tm.k₁ []) []
      (initList c₂.tm (B.map c₂.inputAlphabet.symm)) =
      ⟨some (.inr (.inl c₂.tm.main)), (c₁.tm.initialState, c₂.tm.initialState, none),
        mkStk c₁ c₂ (Function.update (fun _ => []) c₁.tm.k₁ [])
          (Function.update (fun _ => []) c₂.tm.k₀ (B.map c₂.inputAlphabet.symm)) []⟩ := by
    unfold liftCfg₂; rw [initList_stk]; rfl
  have hF : liftCfg₂ c₁.tm.initialState none (Function.update (fun _ => []) c₁.tm.k₁ []) []
      (haltList c₂.tm Lo) = haltList (compTM c₁ c₂) Lo := by
    show TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
    congr 1
    funext j
    rcases j with j | j | j
    · simp [haltList, mkStk, compTM, Function.update_apply]
    · by_cases h : j = c₂.tm.k₁
      · subst h; simp [haltList, mkStk, compTM]; rfl
      · simp [haltList, mkStk, compTM, h]
    · simp [haltList, mkStk, compTM]
  rw [hS4, hF] at s4
  refine ⟨_, ?_, hI ▸ iter_trans _ (iter_trans _ (iter_trans _ s1 s2) s3) s4⟩
  simp only [List.length_map, List.length_reverse]
  omega

end Comp

theorem out_len (M : FinTM2) (L0 : List (M.Γ M.k₀)) (L1 : List (M.Γ M.k₁)) (n : ℕ)
    (e : (flip bind M.step)^[n] (some (initList M L0)) = some (haltList M L1)) :
    L1.length ≤ L0.length + n * maxPush M := by
  have := total_run M n _ _ e
  rw [initList_stk, haltList_stk, total_single, total_single] at this
  exact this

/-- E5 (stretch; the formal statement of OpenGoat hub task 9752f32939b0, byte-for-byte modulo the
namespace `PEqualNP.CircuitLowerBounds` -> `ETMPack`): sequential composition of a
`ComputableWithin` machine with a `DecidableWithin` machine. -/
theorem hub_9752 : ∀ {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (g : α → β) (S : Set β) (T₁ : α → ℕ) (T₂ : β → ℕ), ComputableWithin ea eb g T₁ → DecidableWithin eb S T₂ → ∃ K : ℕ, DecidableWithin ea {a | g a ∈ S} (fun a => K * (T₁ a + T₂ (g a) + (ea a).length + 1)) := by
  intro α β ea eb g S T₁ T₂ h₁ h₂
  obtain ⟨c₁, hc₁⟩ := h₁
  obtain ⟨f, c₂, hf, hc₂⟩ := h₂
  refine ⟨2 * maxPush c₁.tm + 3, fun a => f (g a),
    ⟨compTM c₁ c₂, c₁.inputAlphabet, c₂.outputAlphabet⟩, fun a => hf (g a), fun a => ?_⟩
  obtain ⟨⟨⟨n₁, e₁⟩, b₁⟩⟩ := hc₁ a
  obtain ⟨⟨⟨n₂, e₂⟩, b₂⟩⟩ := hc₂ (g a)
  change n₁ ≤ T₁ a at b₁
  change n₂ ≤ T₂ (g a) at b₂
  have hl := out_len c₁.tm _ _ n₁ e₁
  simp only [List.length_map] at hl
  obtain ⟨N, hN, hrun⟩ := comp_run (c₁ := c₁) (c₂ := c₂) ((ea a).map c₁.inputAlphabet.invFun)
    (eb (g a)) ((Computability.encodeBool (f (g a))).map c₂.outputAlphabet.invFun) n₁ n₂ e₁ e₂
  refine ⟨⟨⟨N, hrun⟩, ?_⟩⟩
  change N ≤ _
  have hP : n₁ * maxPush c₁.tm ≤ T₁ a * maxPush c₁.tm := Nat.mul_le_mul_right _ b₁
  nlinarith

end VETM


namespace VETM
open Turing

/-- A larger step allowance never breaks a machine that already fits (ledger monotonicity). -/
theorem computableWithin_mono {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (g : α → β)
    (T T' : α → ℕ) (hT : ∀ a, T a ≤ T' a) (h : ComputableWithin ea eb g T) :
    ComputableWithin ea eb g T' := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun a => ?_⟩
  obtain ⟨r⟩ := hc a
  exact ⟨⟨r.toEvalsTo, le_trans r.steps_le_m (hT a)⟩⟩

/-- A larger step allowance never breaks a decider that already fits. -/
theorem decidableWithin_mono {α : Type} (ea : α → List Bool) (S : Set α)
    (T T' : α → ℕ) (hT : ∀ a, T a ≤ T' a) (h : DecidableWithin ea S T) :
    DecidableWithin ea S T' := by
  obtain ⟨f, c, hf, hc⟩ := h
  refine ⟨f, c, hf, fun a => ?_⟩
  obtain ⟨r⟩ := hc a
  exact ⟨⟨r.toEvalsTo, le_trans r.steps_le_m (hT a)⟩⟩

/-- Only the bits a machine writes matter: if two functions write the same output bits on every
input, a machine for one is a machine for the other, with the same step allowance. -/
theorem computableWithin_congr {α β γ : Type} (ea : α → List Bool) (eb : β → List Bool)
    (ec : γ → List Bool) (g : α → β) (g' : α → γ) (T : α → ℕ)
    (hbits : ∀ a, eb (g a) = ec (g' a)) (h : ComputableWithin ea eb g T) :
    ComputableWithin ea ec g' T := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun a => by rw [← hbits a]; exact hc a⟩

/-- The one-stack machine whose only statement is `halt`: input stack = output stack. -/
def idTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Unit
  initialState := ()
  m := fun _ => TM2.Stmt.halt

/-- Doing nothing costs one step: the identity on bit lists is computed within 1 step. -/
theorem computableWithin_id :
    ComputableWithin (fun l : List Bool => l) (fun l : List Bool => l) id (fun _ => 1) := by
  refine ⟨⟨idTM, Equiv.refl _, Equiv.refl _⟩, fun a => ⟨⟨⟨1, ?_⟩, le_refl _⟩⟩⟩
  rfl

/-- **Sequential composition (vETM chaining brick).** If one machine computes `g` within `T₁`
steps and another computes `h` within `T₂` steps, one machine computes `h ∘ g` within
`K * (T₁ a + T₂ (g a) + (ea a).length + 1)` steps for some constant `K`: the step counts add. -/
theorem computableWithin_comp {α β γ : Type} (ea : α → List Bool) (eb : β → List Bool)
    (ec : γ → List Bool) (g : α → β) (h : β → γ) (T₁ : α → ℕ) (T₂ : β → ℕ)
    (h₁ : ComputableWithin ea eb g T₁) (h₂ : ComputableWithin eb ec h T₂) :
    ∃ K : ℕ, ComputableWithin ea ec (h ∘ g)
      (fun a => K * (T₁ a + T₂ (g a) + (ea a).length + 1)) := by
  obtain ⟨c₁, hc₁⟩ := h₁
  obtain ⟨c₂, hc₂⟩ := h₂
  refine ⟨2 * maxPush c₁.tm + 3,
    ⟨compTM c₁ c₂, c₁.inputAlphabet, c₂.outputAlphabet⟩, fun a => ?_⟩
  obtain ⟨⟨⟨n₁, e₁⟩, b₁⟩⟩ := hc₁ a
  obtain ⟨⟨⟨n₂, e₂⟩, b₂⟩⟩ := hc₂ (g a)
  change n₁ ≤ T₁ a at b₁
  change n₂ ≤ T₂ (g a) at b₂
  have hl := out_len c₁.tm _ _ n₁ e₁
  simp only [List.length_map] at hl
  obtain ⟨N, hN, hrun⟩ := comp_run (c₁ := c₁) (c₂ := c₂) ((ea a).map c₁.inputAlphabet.invFun)
    (eb (g a)) ((ec (h (g a))).map c₂.outputAlphabet.invFun) n₁ n₂ e₁ e₂
  refine ⟨⟨⟨N, hrun⟩, ?_⟩⟩
  change N ≤ _
  have hP : n₁ * maxPush c₁.tm ≤ T₁ a * maxPush c₁.tm := Nat.mul_le_mul_right _ b₁
  nlinarith

/-- **Composition into a decider.** A machine for `g` followed by a decider for `S` decides
`{a | g a ∈ S}` within `K * (T₁ a + T₂ (g a) + (ea a).length + 1)` steps (hub task 9752f32939b0). -/
theorem decidableWithin_comp {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (g : α → β)
    (S : Set β) (T₁ : α → ℕ) (T₂ : β → ℕ) (h₁ : ComputableWithin ea eb g T₁)
    (h₂ : DecidableWithin eb S T₂) :
    ∃ K : ℕ, DecidableWithin ea {a | g a ∈ S}
      (fun a => K * (T₁ a + T₂ (g a) + (ea a).length + 1)) :=
  hub_9752 ea eb g S T₁ T₂ h₁ h₂


/-! ### vETM loop brick (O-ETM-4): repeat a time-bounded step until its first output bit says stop

English: a machine that repeats a time-bounded step machine, feeding each output back in as the
next input until the output's first bit is `true`, runs within the sum over the rounds of
(step budget + twice the hand-over length + 3); with at most `R + 1` rounds each within `B`, that
is `(R + 1) * B`. The work stack, if any, lives inside the state's code. -/

attribute [local instance] FinTM2.kDecidableEq FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

section Loop

variable (c : TM2ComputableAux Bool Bool)

abbrev LK := c.tm.K ⊕ Unit

@[reducible] def LΓ : LK c → Type
  | .inl k => c.tm.Γ k
  | .inr _ => Bool

abbrev LΛ := c.tm.Λ ⊕ Option Bool
abbrev Lσ := c.tm.σ × Option Bool

/-- `c`'s statements on the loop machine; `halt` becomes "go to the stop check". -/
def liftL : TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ → TM2.Stmt (LΓ c) (LΛ c) (Lσ c)
  | .push k f q => .push (.inl k) (fun s => f s.1) (liftL q)
  | .peek k f q => .peek (.inl k) (fun s o => (f s.1 o, s.2)) (liftL q)
  | .pop k f q => .pop (.inl k) (fun s o => (f s.1 o, s.2)) (liftL q)
  | .load f q => .load (fun s => (f s.1, s.2)) (liftL q)
  | .branch p q₁ q₂ => .branch (fun s => p s.1) (liftL q₁) (liftL q₂)
  | .goto f => .goto (fun s => .inl (f s.1))
  | .halt => .goto (fun _ => .inr none)

/-- stop check: peek the first output bit; `true` halts, anything else pours the output back. -/
def checkL : TM2.Stmt (LΓ c) (LΛ c) (Lσ c) :=
  .peek (.inl c.tm.k₁) (fun s o => (s.1, o.map c.outputAlphabet))
    (.branch (fun s => s.2.getD false)
      (.load (fun s => (s.1, none)) .halt)
      (.load (fun s => (s.1, none)) (.goto fun _ => .inr (some false))))

/-- pour the output stack onto the aux stack (reversing, decoding). -/
def copyAL : TM2.Stmt (LΓ c) (LΛ c) (Lσ c) :=
  .pop (.inl c.tm.k₁) (fun s o => (s.1, o.map c.outputAlphabet))
    (.branch (fun s => s.2.isSome)
      (.push (.inr ()) (fun s => s.2.getD false)
        (.load (fun s => (s.1, none)) (.goto fun _ => .inr (some false))))
      (.goto fun _ => .inr (some true)))

/-- pour the aux stack onto the input stack (reversing again, encoding), then restart `c`. -/
def copyBL : TM2.Stmt (LΓ c) (LΛ c) (Lσ c) :=
  .pop (.inr ()) (fun s o => (s.1, o))
    (.branch (fun s => s.2.isSome)
      (.push (.inl c.tm.k₀) (fun s => c.inputAlphabet.symm (s.2.getD false))
        (.load (fun s => (s.1, none)) (.goto fun _ => .inr (some true))))
      (.goto fun _ => .inl c.tm.main))

def progL : LΛ c → TM2.Stmt (LΓ c) (LΛ c) (Lσ c)
  | .inl l => liftL c (c.tm.m l)
  | .inr none => checkL c
  | .inr (some false) => copyAL c
  | .inr (some true) => copyBL c

/-- The loop machine: run `c`; if the output's first bit is `true` halt, else feed it back. -/
def loopTM : FinTM2 where
  K := LK c
  k₀ := .inl c.tm.k₀
  k₁ := .inl c.tm.k₁
  Γ := LΓ c
  Λ := LΛ c
  main := .inl c.tm.main
  σ := Lσ c
  initialState := (c.tm.initialState, none)
  Γk₀Fin := c.tm.Γk₀Fin
  m := progL c

def mkL (S : ∀ k, List (c.tm.Γ k)) (x : List Bool) : ∀ k : LK c, List (LΓ c k)
  | .inl k => S k
  | .inr _ => x

variable {c}

theorem updL1 [DecidableEq (LK c)] (S : ∀ k, List (c.tm.Γ k)) (x : List Bool) (k : c.tm.K)
    (v : List (c.tm.Γ k)) :
    Function.update (mkL c S x) (.inl k) v = mkL c (Function.update S k v) x := by
  funext j
  rcases j with j | j
  · by_cases h : j = k
    · subst h
      exact (Function.update_self _ _ _).trans (Function.update_self j v S).symm
    · exact (Function.update_of_ne (fun e => h (Sum.inl_injective e)) _ _).trans
        (Function.update_of_ne h _ _).symm
  · exact Function.update_of_ne Sum.inr_ne_inl _ _

theorem updL2 [DecidableEq (LK c)] (S : ∀ k, List (c.tm.Γ k)) (x : List Bool) (u : Unit)
    (v : List Bool) : Function.update (mkL c S x) (.inr u) v = mkL c S v := by
  funext j
  rcases j with j | j
  · exact Function.update_of_ne Sum.inl_ne_inr _ _
  · cases j; cases u; exact Function.update_self _ _ _

def liftCfgL (x : List Bool) (d : c.tm.Cfg) : (loopTM c).Cfg :=
  ⟨match d.l with
    | some l => some (.inl l)
    | none => some (.inr none), (d.var, none), mkL c d.stk x⟩

theorem stepAux_liftL (x : List Bool) (q : TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ) :
    ∀ (v : c.tm.σ) (S : ∀ k, List (c.tm.Γ k)),
      TM2.stepAux (liftL c q) (v, none) (mkL c S x) = liftCfgL x (TM2.stepAux q v S) := by
  induction q with
  | push k f q ih =>
    intro v S
    exact (congrArg (TM2.stepAux (liftL c q) (v, none)) (updL1 S x k _)).trans (ih _ _)
  | peek k f q ih => intro v S; exact ih _ _
  | pop k f q ih =>
    intro v S
    exact (congrArg (TM2.stepAux (liftL c q) (f v (S k).head?, none))
      (updL1 S x k _)).trans (ih _ _)
  | load f q ih => intro v S; simp only [liftL, TM2.stepAux]; exact ih _ _
  | branch p q₁ q₂ ih₁ ih₂ =>
    intro v S
    simp only [liftL, TM2.stepAux]
    cases p v
    · exact ih₂ _ _
    · exact ih₁ _ _
  | goto f => intro v S; rfl
  | halt => intro v S; rfl

theorem simL (x : List Bool) (d d' : c.tm.Cfg) (h : c.tm.step d = some d') :
    (loopTM c).step (liftCfgL x d) = some (liftCfgL x d') := by
  obtain ⟨l, v, S⟩ := d
  cases l with
  | none => cases h
  | some l =>
    change some (TM2.stepAux (c.tm.m l) v S) = some d' at h
    cases h
    exact congrArg some (stepAux_liftL x _ v S)

theorem phaseAL (i : c.tm.σ) (S : ∀ k, List (c.tm.Γ k)) (xs : List (c.tm.Γ c.tm.k₁)) :
    ∀ acc : List Bool,
    (flip bind (loopTM c).step)^[xs.length + 1]
      (some ⟨some (.inr (some false)), (i, none), mkL c (Function.update S c.tm.k₁ xs) acc⟩) =
      some ⟨some (.inr (some true)), (i, none),
        mkL c (Function.update S c.tm.k₁ []) ((xs.map c.outputAlphabet).reverseAux acc)⟩ := by
  induction xs with
  | nil =>
    intro acc
    change some (TM2.stepAux (copyAL c) _ _) = _
    simp [copyAL, TM2.stepAux, mkL, updL1] <;> rfl
  | cons x xs ih =>
    intro acc
    rw [List.length_cons, Function.iterate_succ_apply]
    have hs : flip bind (loopTM c).step (some ⟨some (.inr (some false)), (i, none),
        mkL c (Function.update S c.tm.k₁ (x :: xs)) acc⟩) =
        some ⟨some (.inr (some false)), (i, none),
          mkL c (Function.update S c.tm.k₁ xs) (c.outputAlphabet x :: acc)⟩ := by
      change some (TM2.stepAux (copyAL c) _ _) = _
      simp [copyAL, TM2.stepAux, mkL, updL1, updL2] <;> rfl
    rw [hs, ih]
    rfl

theorem phaseBL (i : c.tm.σ) (S : ∀ k, List (c.tm.Γ k)) (zs : List Bool) :
    ∀ ys : List (c.tm.Γ c.tm.k₀),
    (flip bind (loopTM c).step)^[zs.length + 1]
      (some ⟨some (.inr (some true)), (i, none), mkL c (Function.update S c.tm.k₀ ys) zs⟩) =
      some ⟨some (.inl c.tm.main), (i, none),
        mkL c (Function.update S c.tm.k₀ ((zs.map c.inputAlphabet.symm).reverseAux ys)) []⟩ := by
  induction zs with
  | nil =>
    intro ys
    change some (TM2.stepAux (copyBL c) _ _) = _
    simp [copyBL, TM2.stepAux, mkL, updL2] <;> rfl
  | cons z zs ih =>
    intro ys
    rw [List.length_cons, Function.iterate_succ_apply]
    have hs : flip bind (loopTM c).step (some ⟨some (.inr (some true)), (i, none),
        mkL c (Function.update S c.tm.k₀ ys) (z :: zs)⟩) =
        some ⟨some (.inr (some true)), (i, none),
          mkL c (Function.update S c.tm.k₀ (c.inputAlphabet.symm z :: ys)) zs⟩ := by
      change some (TM2.stepAux (copyBL c) _ _) = _
      simp [copyBL, TM2.stepAux, mkL, updL1, updL2] <;> rfl
    rw [hs, ih]
    rfl

theorem head_dec (B : List Bool) :
    ((B.map c.outputAlphabet.symm).head?.map c.outputAlphabet) = B.head? := by
  cases B <;> simp

theorem checkL_step (i : c.tm.σ) (B : List Bool) :
    (loopTM c).step ⟨some (.inr none), (i, none),
      mkL c (Function.update (fun _ => []) c.tm.k₁ (B.map c.outputAlphabet.symm)) []⟩ =
    some (if B.head?.getD false then
      ⟨none, (i, none), mkL c (Function.update (fun _ => []) c.tm.k₁ (B.map c.outputAlphabet.symm)) []⟩
    else ⟨some (.inr (some false)), (i, none),
      mkL c (Function.update (fun _ => []) c.tm.k₁ (B.map c.outputAlphabet.symm)) []⟩) := by
  change some (TM2.stepAux (checkL c) _ _) = _
  have hp : (mkL c (Function.update (fun _ => []) c.tm.k₁ (B.map c.outputAlphabet.symm)) []
      (.inl c.tm.k₁)).head?.map c.outputAlphabet = B.head? := by
    simp only [mkL, Function.update_self]; exact head_dec B
  simp only [checkL, TM2.stepAux, hp]
  cases B.head?.getD false <;> rfl

theorem initL (L : List (c.tm.Γ c.tm.k₀)) :
    initList (loopTM c) L = liftCfgL [] (initList c.tm L) := by
  show TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext j
  rcases j with j | j
  · by_cases h : j = c.tm.k₀
    · subst h; simp [initList, mkL, loopTM]; rfl
    · simp [initList, mkL, loopTM, h]
  · simp [initList, mkL, loopTM]

theorem haltL (Y : List (c.tm.Γ c.tm.k₁)) :
    liftCfgL [] (haltList c.tm Y) =
      ⟨some (.inr none), (c.tm.initialState, none), mkL c (Function.update (fun _ => []) c.tm.k₁ Y) []⟩ := by
  unfold liftCfgL; rw [haltList_stk]; rfl

theorem haltL' (Y : List (c.tm.Γ c.tm.k₁)) :
    (⟨none, (c.tm.initialState, none), mkL c (Function.update (fun _ => []) c.tm.k₁ Y) []⟩ :
      (loopTM c).Cfg) = haltList (loopTM c) Y := by
  show TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext j
  rcases j with j | j
  · by_cases h : j = c.tm.k₁
    · subst h; simp [haltList, mkL, loopTM]; rfl
    · simp [haltList, mkL, loopTM, h]
  · simp [haltList, mkL, loopTM]

/-- one round that stops: run `c` (`n` steps), check (1 step), halt. -/
theorem round_stop (L : List (c.tm.Γ c.tm.k₀)) (B : List Bool) (n : ℕ)
    (e : (flip bind c.tm.step)^[n] (some (initList c.tm L)) =
      some (haltList c.tm (B.map c.outputAlphabet.symm)))
    (hb : B.head?.getD false = true) :
    (flip bind (loopTM c).step)^[1 + n] (some (liftCfgL [] (initList c.tm L))) =
      some (haltList (loopTM c) (B.map c.outputAlphabet.symm)) := by
  have s1 := iter_sim _ _ _ (simL []) n _ _ e
  rw [haltL] at s1
  have s2 : (flip bind (loopTM c).step)^[1] (some (⟨some (.inr none), (c.tm.initialState, none),
      mkL c (Function.update (fun _ => []) c.tm.k₁ (B.map c.outputAlphabet.symm)) []⟩ :
        (loopTM c).Cfg)) = some (haltList (loopTM c) (B.map c.outputAlphabet.symm)) := by
    rw [Function.iterate_one]
    refine (checkL_step _ B).trans ?_
    rw [hb]
    exact congrArg some (haltL' _)
  exact iter_trans _ s1 s2

/-- one round that goes on: run `c` (`n` steps), check, pour back (`2 * |B| + 2` steps). -/
theorem round_cont (L : List (c.tm.Γ c.tm.k₀)) (B : List Bool) (n : ℕ)
    (e : (flip bind c.tm.step)^[n] (some (initList c.tm L)) =
      some (haltList c.tm (B.map c.outputAlphabet.symm)))
    (hb : B.head?.getD false = false) :
    ∃ N, N ≤ n + 2 * B.length + 3 ∧
      (flip bind (loopTM c).step)^[N] (some (liftCfgL [] (initList c.tm L))) =
        some (liftCfgL [] (initList c.tm (B.map c.inputAlphabet.symm))) := by
  have s1 := iter_sim _ _ _ (simL []) n _ _ e
  rw [haltL] at s1
  have s2 : (flip bind (loopTM c).step)^[1] (some (⟨some (.inr none), (c.tm.initialState, none),
      mkL c (Function.update (fun _ => []) c.tm.k₁ (B.map c.outputAlphabet.symm)) []⟩ :
        (loopTM c).Cfg)) = some ⟨some (.inr (some false)), (c.tm.initialState, none),
      mkL c (Function.update (fun _ => []) c.tm.k₁ (B.map c.outputAlphabet.symm)) []⟩ := by
    rw [Function.iterate_one]
    refine (checkL_step _ B).trans ?_
    rw [hb]
    rfl
  have s3 := phaseAL c.tm.initialState (fun _ => []) (B.map c.outputAlphabet.symm) []
  have hB : ((B.map c.outputAlphabet.symm).map c.outputAlphabet).reverseAux [] = B.reverse := by
    simp [List.reverseAux_eq, List.map_map, Function.comp_def]
  rw [hB] at s3
  have e1 : Function.update (fun j => ([] : List (c.tm.Γ j))) c.tm.k₁ [] =
      Function.update (fun j => ([] : List (c.tm.Γ j))) c.tm.k₀ [] := by
    funext j; simp [Function.update_apply]
  rw [e1] at s3
  have s4 := phaseBL c.tm.initialState (fun _ => []) B.reverse []
  have hB2 : (B.reverse.map c.inputAlphabet.symm).reverseAux [] = B.map c.inputAlphabet.symm := by
    simp [List.reverseAux_eq, List.map_reverse]
  rw [hB2] at s4
  have hS : liftCfgL [] (initList c.tm (B.map c.inputAlphabet.symm)) =
      ⟨some (.inl c.tm.main), (c.tm.initialState, none),
        mkL c (Function.update (fun _ => []) c.tm.k₀ (B.map c.inputAlphabet.symm)) []⟩ := by
    unfold liftCfgL; rw [initList_stk]; rfl
  refine ⟨_, ?_, hS ▸ iter_trans _ (iter_trans _ (iter_trans _ s1 s2) s3) s4⟩
  simp only [List.length_map, List.length_reverse]
  omega

/-- the whole loop: `k + 1` rounds, the first `k` going on, the last stopping. -/
theorem loop_runs {S' : Type} (e : S' → List Bool) (F : S' → S') (T : S' → ℕ)
    (hc : ∀ s, Nonempty (TM2OutputsInTime c.tm ((e s).map c.inputAlphabet.invFun)
      (some ((e (F s)).map c.outputAlphabet.invFun)) (T s))) :
    ∀ (k : ℕ) (s : S'), (∀ i < k, (e (F^[i + 1] s)).head?.getD false = false) →
      (e (F^[k + 1] s)).head?.getD false = true →
      ∃ N, N ≤ ∑ i ∈ Finset.range (k + 1), (T (F^[i] s) + 2 * (e (F^[i + 1] s)).length + 3) ∧
        (flip bind (loopTM c).step)^[N]
          (some (liftCfgL [] (initList c.tm ((e s).map c.inputAlphabet.invFun)))) =
          some (haltList (loopTM c) ((e (F^[k + 1] s)).map c.outputAlphabet.invFun)) := by
  intro k
  induction k with
  | zero =>
    intro s _ hstop
    obtain ⟨⟨⟨n, en⟩, bn⟩⟩ := hc s
    change n ≤ T s at bn
    refine ⟨1 + n, ?_, round_stop _ (e (F s)) n en hstop⟩
    simp only [zero_add, Finset.sum_range_one, Function.iterate_zero, id, Function.iterate_one]
    omega
  | succ k ih =>
    intro s hgo hstop
    obtain ⟨⟨⟨n, en⟩, bn⟩⟩ := hc s
    change n ≤ T s at bn
    obtain ⟨N₁, hN₁, r₁⟩ := round_cont _ (e (F s)) n en (hgo 0 (Nat.succ_pos k))
    have hgo' : ∀ i < k, (e (F^[i + 1] (F s))).head?.getD false = false := by
      intro i hi
      rw [← Function.iterate_succ_apply]
      exact hgo (i + 1) (by omega)
    have hstop' : (e (F^[k + 1] (F s))).head?.getD false = true := by
      rw [← Function.iterate_succ_apply]; exact hstop
    obtain ⟨N₂, hN₂, r₂⟩ := ih (F s) hgo' hstop'
    rw [← Function.iterate_succ_apply] at r₂
    refine ⟨N₂ + N₁, ?_, iter_trans _ r₁ r₂⟩
    rw [Finset.sum_range_succ']
    have hsum : ∑ i ∈ Finset.range (k + 1), (T (F^[i] (F s)) + 2 * (e (F^[i + 1] (F s))).length + 3)
        = ∑ i ∈ Finset.range (k + 1), (T (F^[i + 1] s) + 2 * (e (F^[i + 1 + 1] s)).length + 3) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply F (i + 1)]
    rw [hsum] at hN₂
    simp only [Function.iterate_zero, id, zero_add, Function.iterate_one]
    omega

end Loop

/-- **vETM loop brick (bounded iterate).** If one machine performs a step `F` on coded states
within `T` steps, then one machine repeats that step, feeding each output back in, until the
first bit of the code says stop (`R s + 1` rounds), and it runs within the sum over the rounds
of (step budget + twice the hand-over length + 3). The work stack, if any, lives in the state. -/
theorem computableWithin_loop {S' : Type} (e : S' → List Bool) (F : S' → S') (T R : S' → ℕ)
    (hF : ComputableWithin e e F T)
    (hgo : ∀ s, ∀ i < R s, (e (F^[i + 1] s)).head?.getD false = false)
    (hstop : ∀ s, (e (F^[R s + 1] s)).head?.getD false = true) :
    ComputableWithin e e (fun s => F^[R s + 1] s)
      (fun s => ∑ i ∈ Finset.range (R s + 1), (T (F^[i] s) + 2 * (e (F^[i + 1] s)).length + 3)) := by
  obtain ⟨c, hc⟩ := hF
  refine ⟨⟨loopTM c, c.inputAlphabet, c.outputAlphabet⟩, fun s => ?_⟩
  obtain ⟨N, hN, hrun⟩ := loop_runs e F T hc (R s) s (hgo s) (hstop s)
  refine ⟨⟨⟨N, ?_⟩, hN⟩⟩
  exact (congrArg (fun x => (flip bind (loopTM c).step)^[N] (some x)) (initL _)).trans hrun

/-- **vETM loop brick, uniform form.** A machine that repeats a time-bounded step at most
`R s + 1` times, each round within `B s` (step budget plus hand-over), runs within
`(R s + 1) * B s` steps: K rounds cost K times the round budget. -/
theorem computableWithin_loop_le {S' : Type} (e : S' → List Bool) (F : S' → S') (T R B : S' → ℕ)
    (hF : ComputableWithin e e F T)
    (hgo : ∀ s, ∀ i < R s, (e (F^[i + 1] s)).head?.getD false = false)
    (hstop : ∀ s, (e (F^[R s + 1] s)).head?.getD false = true)
    (hB : ∀ s, ∀ i ≤ R s, T (F^[i] s) + 2 * (e (F^[i + 1] s)).length + 3 ≤ B s) :
    ComputableWithin e e (fun s => F^[R s + 1] s) (fun s => (R s + 1) * B s) := by
  refine computableWithin_mono e e _ _ _ (fun s => ?_) (computableWithin_loop e F T R hF hgo hstop)
  have := Finset.sum_le_card_nsmul (Finset.range (R s + 1))
    (fun i => T (F^[i] s) + 2 * (e (F^[i + 1] s)).length + 3) (B s)
    (fun i hi => hB s i (by simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hi))
  simpa using this



/-! ### vETM fan-out brick: one input, two deciders, one combined answer

English: if one machine decides `f` within `T₁` steps and another decides `g` within `T₂`
steps on the same input code, one machine computes `op (f a) (g a)` within
`T₁ a + T₂ a + 3 * (ea a).length + 5` steps: it keeps a copy of the input, runs both, and
combines the two answer bits. -/

inductive Ph | split | restore | save | feed | combine
  deriving DecidableEq

instance : Fintype Ph :=
  ⟨{.split, .restore, .save, .feed, .combine}, by intro x; cases x <;> simp⟩

section Pair

variable (c₁ c₂ : TM2ComputableAux Bool Bool) (op : Bool → Bool → Bool)

abbrev PK := c₁.tm.K ⊕ (c₂.tm.K ⊕ Bool)

@[reducible] def PΓ : PK c₁ c₂ → Type
  | .inl k => c₁.tm.Γ k
  | .inr (.inl k) => c₂.tm.Γ k
  | .inr (.inr _) => Bool

abbrev PΛ := c₁.tm.Λ ⊕ (c₂.tm.Λ ⊕ Ph)
abbrev Pσ := c₁.tm.σ × c₂.tm.σ × Option Bool × Bool

def liftP₁ : TM2.Stmt c₁.tm.Γ c₁.tm.Λ c₁.tm.σ → TM2.Stmt (PΓ c₁ c₂) (PΛ c₁ c₂) (Pσ c₁ c₂)
  | .push k f q => .push (.inl k) (fun s => f s.1) (liftP₁ q)
  | .peek k f q => .peek (.inl k) (fun s o => (f s.1 o, s.2)) (liftP₁ q)
  | .pop k f q => .pop (.inl k) (fun s o => (f s.1 o, s.2)) (liftP₁ q)
  | .load f q => .load (fun s => (f s.1, s.2)) (liftP₁ q)
  | .branch p q₁ q₂ => .branch (fun s => p s.1) (liftP₁ q₁) (liftP₁ q₂)
  | .goto f => .goto (fun s => .inl (f s.1))
  | .halt => .goto (fun _ => .inr (.inr .save))

def liftP₂ : TM2.Stmt c₂.tm.Γ c₂.tm.Λ c₂.tm.σ → TM2.Stmt (PΓ c₁ c₂) (PΛ c₁ c₂) (Pσ c₁ c₂)
  | .push k f q => .push (.inr (.inl k)) (fun s => f s.2.1) (liftP₂ q)
  | .peek k f q => .peek (.inr (.inl k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (liftP₂ q)
  | .pop k f q => .pop (.inr (.inl k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (liftP₂ q)
  | .load f q => .load (fun s => (s.1, f s.2.1, s.2.2)) (liftP₂ q)
  | .branch p q₁ q₂ => .branch (fun s => p s.2.1) (liftP₂ q₁) (liftP₂ q₂)
  | .goto f => .goto (fun s => .inr (.inl (f s.2.1)))
  | .halt => .goto (fun _ => .inr (.inr .combine))

/-- split: pop the input, push each bit onto both aux stacks. -/
def splitS : TM2.Stmt (PΓ c₁ c₂) (PΛ c₁ c₂) (Pσ c₁ c₂) :=
  .pop (.inl c₁.tm.k₀) (fun s o => (s.1, s.2.1, o.map c₁.inputAlphabet, s.2.2.2))
    (.branch (fun s => s.2.2.1.isSome)
      (.push (.inr (.inr false)) (fun s => s.2.2.1.getD false)
        (.push (.inr (.inr true)) (fun s => s.2.2.1.getD false)
          (.load (fun s => (s.1, s.2.1, none, s.2.2.2)) (.goto fun _ => .inr (.inr .split)))))
      (.goto fun _ => .inr (.inr .restore)))

/-- restore: pour aux stack `false` back onto the first machine's input, then start it. -/
def restoreS : TM2.Stmt (PΓ c₁ c₂) (PΛ c₁ c₂) (Pσ c₁ c₂) :=
  .pop (.inr (.inr false)) (fun s o => (s.1, s.2.1, o, s.2.2.2))
    (.branch (fun s => s.2.2.1.isSome)
      (.push (.inl c₁.tm.k₀) (fun s => c₁.inputAlphabet.symm (s.2.2.1.getD false))
        (.load (fun s => (s.1, s.2.1, none, s.2.2.2)) (.goto fun _ => .inr (.inr .restore))))
      (.goto fun _ => .inl c₁.tm.main))

/-- save: pop the first answer bit into the state. -/
def saveS : TM2.Stmt (PΓ c₁ c₂) (PΛ c₁ c₂) (Pσ c₁ c₂) :=
  .pop (.inl c₁.tm.k₁) (fun s o => (s.1, s.2.1, none, (o.map c₁.outputAlphabet).getD false))
    (.goto fun _ => .inr (.inr .feed))

/-- feed: pour aux stack `true` onto the second machine's input, then start it. -/
def feedS : TM2.Stmt (PΓ c₁ c₂) (PΛ c₁ c₂) (Pσ c₁ c₂) :=
  .pop (.inr (.inr true)) (fun s o => (s.1, s.2.1, o, s.2.2.2))
    (.branch (fun s => s.2.2.1.isSome)
      (.push (.inr (.inl c₂.tm.k₀)) (fun s => c₂.inputAlphabet.symm (s.2.2.1.getD false))
        (.load (fun s => (s.1, s.2.1, none, s.2.2.2)) (.goto fun _ => .inr (.inr .feed))))
      (.goto fun _ => .inr (.inl c₂.tm.main)))

/-- combine: replace the second answer bit `b'` by `op b b'`, reset the state, halt. -/
def combineS : TM2.Stmt (PΓ c₁ c₂) (PΛ c₁ c₂) (Pσ c₁ c₂) :=
  .pop (.inr (.inl c₂.tm.k₁)) (fun s o => (s.1, s.2.1, o.map c₂.outputAlphabet, s.2.2.2))
    (.push (.inr (.inl c₂.tm.k₁)) (fun s => c₂.outputAlphabet.symm (op s.2.2.2 (s.2.2.1.getD false)))
      (.load (fun s => (s.1, s.2.1, none, false)) .halt))

def progP : PΛ c₁ c₂ → TM2.Stmt (PΓ c₁ c₂) (PΛ c₁ c₂) (Pσ c₁ c₂)
  | .inl l => liftP₁ c₁ c₂ (c₁.tm.m l)
  | .inr (.inl l) => liftP₂ c₁ c₂ (c₂.tm.m l)
  | .inr (.inr .split) => splitS c₁ c₂
  | .inr (.inr .restore) => restoreS c₁ c₂
  | .inr (.inr .save) => saveS c₁ c₂
  | .inr (.inr .feed) => feedS c₁ c₂
  | .inr (.inr .combine) => combineS c₁ c₂ op

/-- The fan-out machine: copy the input, run `c₁`, keep its bit, run `c₂`, combine with `op`. -/
def pairTM : FinTM2 where
  K := PK c₁ c₂
  k₀ := .inl c₁.tm.k₀
  k₁ := .inr (.inl c₂.tm.k₁)
  Γ := PΓ c₁ c₂
  Λ := PΛ c₁ c₂
  main := .inr (.inr .split)
  σ := Pσ c₁ c₂
  initialState := (c₁.tm.initialState, c₂.tm.initialState, none, false)
  Γk₀Fin := c₁.tm.Γk₀Fin
  m := progP c₁ c₂ op

def mkP (S₁ : ∀ k, List (c₁.tm.Γ k)) (S₂ : ∀ k, List (c₂.tm.Γ k)) (xF xT : List Bool) :
    ∀ k : PK c₁ c₂, List (PΓ c₁ c₂ k)
  | .inl k => S₁ k
  | .inr (.inl k) => S₂ k
  | .inr (.inr false) => xF
  | .inr (.inr true) => xT

variable {c₁ c₂ op}

theorem updP1 [DecidableEq (PK c₁ c₂)] (S₁ : ∀ k, List (c₁.tm.Γ k)) (S₂ : ∀ k, List (c₂.tm.Γ k))
    (xF xT : List Bool) (k : c₁.tm.K) (v : List (c₁.tm.Γ k)) :
    Function.update (mkP c₁ c₂ S₁ S₂ xF xT) (.inl k) v = mkP c₁ c₂ (Function.update S₁ k v) S₂ xF xT := by
  funext j
  rcases j with j | j | j
  · by_cases h : j = k
    · subst h
      exact (Function.update_self _ _ _).trans (Function.update_self j v S₁).symm
    · exact (Function.update_of_ne (fun e => h (Sum.inl_injective e)) _ _).trans
        (Function.update_of_ne h _ _).symm
  · exact Function.update_of_ne Sum.inr_ne_inl _ _
  · cases j <;> exact Function.update_of_ne Sum.inr_ne_inl _ _

theorem updP2 [DecidableEq (PK c₁ c₂)] (S₁ : ∀ k, List (c₁.tm.Γ k)) (S₂ : ∀ k, List (c₂.tm.Γ k))
    (xF xT : List Bool) (k : c₂.tm.K) (v : List (c₂.tm.Γ k)) :
    Function.update (mkP c₁ c₂ S₁ S₂ xF xT) (.inr (.inl k)) v =
      mkP c₁ c₂ S₁ (Function.update S₂ k v) xF xT := by
  funext j
  rcases j with j | j | j
  · exact Function.update_of_ne Sum.inl_ne_inr _ _
  · by_cases h : j = k
    · subst h
      exact (Function.update_self _ _ _).trans (Function.update_self j v S₂).symm
    · exact (Function.update_of_ne (fun e => h (Sum.inl_injective (Sum.inr_injective e))) _ _).trans
        (Function.update_of_ne h _ _).symm
  · cases j <;> exact Function.update_of_ne (fun e => Sum.inr_ne_inl (Sum.inr_injective e)) _ _

theorem updPF [DecidableEq (PK c₁ c₂)] (S₁ : ∀ k, List (c₁.tm.Γ k)) (S₂ : ∀ k, List (c₂.tm.Γ k))
    (xF xT v : List Bool) :
    Function.update (mkP c₁ c₂ S₁ S₂ xF xT) (.inr (.inr false)) v = mkP c₁ c₂ S₁ S₂ v xT := by
  funext j
  rcases j with j | j | j
  · exact Function.update_of_ne Sum.inl_ne_inr _ _
  · exact Function.update_of_ne (fun e => Sum.inl_ne_inr (Sum.inr_injective e)) _ _
  · cases j
    · exact Function.update_self _ _ _
    · exact Function.update_of_ne (by simp) _ _

theorem updPT [DecidableEq (PK c₁ c₂)] (S₁ : ∀ k, List (c₁.tm.Γ k)) (S₂ : ∀ k, List (c₂.tm.Γ k))
    (xF xT v : List Bool) :
    Function.update (mkP c₁ c₂ S₁ S₂ xF xT) (.inr (.inr true)) v = mkP c₁ c₂ S₁ S₂ xF v := by
  funext j
  rcases j with j | j | j
  · exact Function.update_of_ne Sum.inl_ne_inr _ _
  · exact Function.update_of_ne (fun e => Sum.inl_ne_inr (Sum.inr_injective e)) _ _
  · cases j
    · exact Function.update_of_ne (by simp) _ _
    · exact Function.update_self _ _ _

def liftCfgP₁ (r : c₂.tm.σ × Option Bool × Bool) (S₂ : ∀ k, List (c₂.tm.Γ k)) (xF xT : List Bool)
    (d : c₁.tm.Cfg) : (pairTM c₁ c₂ op).Cfg :=
  ⟨match d.l with
    | some l => some (.inl l)
    | none => some (.inr (.inr .save)), (d.var, r), mkP c₁ c₂ d.stk S₂ xF xT⟩

theorem stepAux_liftP₁ (r : c₂.tm.σ × Option Bool × Bool) (S₂ : ∀ k, List (c₂.tm.Γ k))
    (xF xT : List Bool) (q : TM2.Stmt c₁.tm.Γ c₁.tm.Λ c₁.tm.σ) :
    ∀ (v : c₁.tm.σ) (S₁ : ∀ k, List (c₁.tm.Γ k)),
      TM2.stepAux (liftP₁ c₁ c₂ q) (v, r) (mkP c₁ c₂ S₁ S₂ xF xT) =
        liftCfgP₁ (op := op) r S₂ xF xT (TM2.stepAux q v S₁) := by
  induction q with
  | push k f q ih =>
    intro v S₁
    exact (congrArg (TM2.stepAux (liftP₁ c₁ c₂ q) (v, r)) (updP1 S₁ S₂ xF xT k _)).trans (ih _ _)
  | peek k f q ih => intro v S₁; exact ih _ _
  | pop k f q ih =>
    intro v S₁
    exact (congrArg (TM2.stepAux (liftP₁ c₁ c₂ q) (f v (S₁ k).head?, r))
      (updP1 S₁ S₂ xF xT k _)).trans (ih _ _)
  | load f q ih => intro v S₁; simp only [liftP₁, TM2.stepAux]; exact ih _ _
  | branch p q₁ q₂ ih₁ ih₂ =>
    intro v S₁
    simp only [liftP₁, TM2.stepAux]
    cases p v
    · exact ih₂ _ _
    · exact ih₁ _ _
  | goto f => intro v S₁; rfl
  | halt => intro v S₁; rfl

theorem simP₁ (r : c₂.tm.σ × Option Bool × Bool) (S₂ : ∀ k, List (c₂.tm.Γ k)) (xF xT : List Bool)
    (d d' : c₁.tm.Cfg) (h : c₁.tm.step d = some d') :
    (pairTM c₁ c₂ op).step (liftCfgP₁ r S₂ xF xT d) = some (liftCfgP₁ r S₂ xF xT d') := by
  obtain ⟨l, v, S⟩ := d
  cases l with
  | none => cases h
  | some l =>
    change some (TM2.stepAux (c₁.tm.m l) v S) = some d' at h
    cases h
    exact congrArg some (stepAux_liftP₁ r S₂ xF xT _ v S)

def liftCfgP₂ (v₁ : c₁.tm.σ) (ob : Option Bool × Bool) (S₁ : ∀ k, List (c₁.tm.Γ k)) (xF xT : List Bool)
    (d : c₂.tm.Cfg) : (pairTM c₁ c₂ op).Cfg :=
  ⟨match d.l with
    | some l => some (.inr (.inl l))
    | none => some (.inr (.inr .combine)), (v₁, d.var, ob), mkP c₁ c₂ S₁ d.stk xF xT⟩

theorem stepAux_liftP₂ (v₁ : c₁.tm.σ) (ob : Option Bool × Bool) (S₁ : ∀ k, List (c₁.tm.Γ k))
    (xF xT : List Bool) (q : TM2.Stmt c₂.tm.Γ c₂.tm.Λ c₂.tm.σ) :
    ∀ (v : c₂.tm.σ) (S₂ : ∀ k, List (c₂.tm.Γ k)),
      TM2.stepAux (liftP₂ c₁ c₂ q) (v₁, v, ob) (mkP c₁ c₂ S₁ S₂ xF xT) =
        liftCfgP₂ (op := op) v₁ ob S₁ xF xT (TM2.stepAux q v S₂) := by
  induction q with
  | push k f q ih =>
    intro v S₂
    exact (congrArg (TM2.stepAux (liftP₂ c₁ c₂ q) (v₁, v, ob)) (updP2 S₁ S₂ xF xT k _)).trans (ih _ _)
  | peek k f q ih => intro v S₂; exact ih _ _
  | pop k f q ih =>
    intro v S₂
    exact (congrArg (TM2.stepAux (liftP₂ c₁ c₂ q) (v₁, f v (S₂ k).head?, ob))
      (updP2 S₁ S₂ xF xT k _)).trans (ih _ _)
  | load f q ih => intro v S₂; simp only [liftP₂, TM2.stepAux]; exact ih _ _
  | branch p q₁ q₂ ih₁ ih₂ =>
    intro v S₂
    simp only [liftP₂, TM2.stepAux]
    cases p v
    · exact ih₂ _ _
    · exact ih₁ _ _
  | goto f => intro v S₂; rfl
  | halt => intro v S₂; rfl

theorem simP₂ (v₁ : c₁.tm.σ) (ob : Option Bool × Bool) (S₁ : ∀ k, List (c₁.tm.Γ k)) (xF xT : List Bool)
    (d d' : c₂.tm.Cfg) (h : c₂.tm.step d = some d') :
    (pairTM c₁ c₂ op).step (liftCfgP₂ v₁ ob S₁ xF xT d) = some (liftCfgP₂ v₁ ob S₁ xF xT d') := by
  obtain ⟨l, v, S⟩ := d
  cases l with
  | none => cases h
  | some l =>
    change some (TM2.stepAux (c₂.tm.m l) v S) = some d' at h
    cases h
    exact congrArg some (stepAux_liftP₂ v₁ ob S₁ xF xT _ v S)

theorem phaseSplit (v : Pσ c₁ c₂) (hv : v.2.2.1 = none) (S₁ : ∀ k, List (c₁.tm.Γ k))
    (S₂ : ∀ k, List (c₂.tm.Γ k)) (ys : List (c₁.tm.Γ c₁.tm.k₀)) : ∀ aF aT : List Bool,
    (flip bind (pairTM c₁ c₂ op).step)^[ys.length + 1]
      (some ⟨some (.inr (.inr .split)), v, mkP c₁ c₂ (Function.update S₁ c₁.tm.k₀ ys) S₂ aF aT⟩) =
      some ⟨some (.inr (.inr .restore)), v, mkP c₁ c₂ (Function.update S₁ c₁.tm.k₀ []) S₂
        ((ys.map c₁.inputAlphabet).reverseAux aF) ((ys.map c₁.inputAlphabet).reverseAux aT)⟩ := by
  obtain ⟨v1, v2, o, b⟩ := v
  cases hv
  induction ys with
  | nil =>
    intro aF aT
    change some (TM2.stepAux (splitS c₁ c₂) _ _) = _
    simp [splitS, TM2.stepAux, mkP, updP1] <;> rfl
  | cons x xs ih =>
    intro aF aT
    rw [List.length_cons, Function.iterate_succ_apply]
    have hs : flip bind (pairTM c₁ c₂ op).step (some ⟨some (.inr (.inr .split)), (v1, v2, none, b),
        mkP c₁ c₂ (Function.update S₁ c₁.tm.k₀ (x :: xs)) S₂ aF aT⟩) =
        some ⟨some (.inr (.inr .split)), (v1, v2, none, b),
          mkP c₁ c₂ (Function.update S₁ c₁.tm.k₀ xs) S₂ (c₁.inputAlphabet x :: aF)
            (c₁.inputAlphabet x :: aT)⟩ := by
      change some (TM2.stepAux (splitS c₁ c₂) _ _) = _
      simp [splitS, TM2.stepAux, mkP, updP1, updPF, updPT] <;> rfl
    rw [hs, ih]
    rfl

theorem phaseRestore (v : Pσ c₁ c₂) (hv : v.2.2.1 = none) (S₁ : ∀ k, List (c₁.tm.Γ k))
    (S₂ : ∀ k, List (c₂.tm.Γ k)) (aT : List Bool) (zs : List Bool) :
    ∀ ys : List (c₁.tm.Γ c₁.tm.k₀),
    (flip bind (pairTM c₁ c₂ op).step)^[zs.length + 1]
      (some ⟨some (.inr (.inr .restore)), v, mkP c₁ c₂ (Function.update S₁ c₁.tm.k₀ ys) S₂ zs aT⟩) =
      some ⟨some (.inl c₁.tm.main), v,
        mkP c₁ c₂ (Function.update S₁ c₁.tm.k₀ ((zs.map c₁.inputAlphabet.symm).reverseAux ys)) S₂ [] aT⟩ := by
  obtain ⟨v1, v2, o, b⟩ := v
  cases hv
  induction zs with
  | nil =>
    intro ys
    change some (TM2.stepAux (restoreS c₁ c₂) _ _) = _
    simp [restoreS, TM2.stepAux, mkP, updPF] <;> rfl
  | cons z zs ih =>
    intro ys
    rw [List.length_cons, Function.iterate_succ_apply]
    have hs : flip bind (pairTM c₁ c₂ op).step (some ⟨some (.inr (.inr .restore)), (v1, v2, none, b),
        mkP c₁ c₂ (Function.update S₁ c₁.tm.k₀ ys) S₂ (z :: zs) aT⟩) =
        some ⟨some (.inr (.inr .restore)), (v1, v2, none, b),
          mkP c₁ c₂ (Function.update S₁ c₁.tm.k₀ (c₁.inputAlphabet.symm z :: ys)) S₂ zs aT⟩ := by
      change some (TM2.stepAux (restoreS c₁ c₂) _ _) = _
      simp [restoreS, TM2.stepAux, mkP, updP1, updPF] <;> rfl
    rw [hs, ih]
    rfl

theorem phaseFeed (v : Pσ c₁ c₂) (hv : v.2.2.1 = none) (S₁ : ∀ k, List (c₁.tm.Γ k))
    (S₂ : ∀ k, List (c₂.tm.Γ k)) (aF : List Bool) (zs : List Bool) :
    ∀ ys : List (c₂.tm.Γ c₂.tm.k₀),
    (flip bind (pairTM c₁ c₂ op).step)^[zs.length + 1]
      (some ⟨some (.inr (.inr .feed)), v, mkP c₁ c₂ S₁ (Function.update S₂ c₂.tm.k₀ ys) aF zs⟩) =
      some ⟨some (.inr (.inl c₂.tm.main)), v,
        mkP c₁ c₂ S₁ (Function.update S₂ c₂.tm.k₀ ((zs.map c₂.inputAlphabet.symm).reverseAux ys)) aF []⟩ := by
  obtain ⟨v1, v2, o, b⟩ := v
  cases hv
  induction zs with
  | nil =>
    intro ys
    change some (TM2.stepAux (feedS c₁ c₂) _ _) = _
    simp [feedS, TM2.stepAux, mkP, updPT] <;> rfl
  | cons z zs ih =>
    intro ys
    rw [List.length_cons, Function.iterate_succ_apply]
    have hs : flip bind (pairTM c₁ c₂ op).step (some ⟨some (.inr (.inr .feed)), (v1, v2, none, b),
        mkP c₁ c₂ S₁ (Function.update S₂ c₂.tm.k₀ ys) aF (z :: zs)⟩) =
        some ⟨some (.inr (.inr .feed)), (v1, v2, none, b),
          mkP c₁ c₂ S₁ (Function.update S₂ c₂.tm.k₀ (c₂.inputAlphabet.symm z :: ys)) aF zs⟩ := by
      change some (TM2.stepAux (feedS c₁ c₂) _ _) = _
      simp [feedS, TM2.stepAux, mkP, updP2, updPT] <;> rfl
    rw [hs, ih]
    rfl

theorem stepSave (i₁ : c₁.tm.σ) (i₂ : c₂.tm.σ) (S₂ : ∀ k, List (c₂.tm.Γ k)) (xT : List Bool) (b : Bool) :
    (flip bind (pairTM c₁ c₂ op).step)^[1]
      (some ⟨some (.inr (.inr .save)), (i₁, i₂, none, false),
        mkP c₁ c₂ (Function.update (fun _ => []) c₁.tm.k₁ [c₁.outputAlphabet.symm b]) S₂ [] xT⟩) =
      some ⟨some (.inr (.inr .feed)), (i₁, i₂, none, b), mkP c₁ c₂ (fun _ => []) S₂ [] xT⟩ := by
  rw [Function.iterate_one]
  change some (TM2.stepAux (saveS c₁ c₂) _ _) = _
  have e0 : Function.update (fun j => ([] : List (c₁.tm.Γ j))) c₁.tm.k₁ [] = fun _ => [] := by
    funext j; simp [Function.update_apply]
  simp [saveS, TM2.stepAux, mkP, updP1, e0] <;> rfl

theorem stepCombine (b b' : Bool) :
    (flip bind (pairTM c₁ c₂ op).step)^[1]
      (some ⟨some (.inr (.inr .combine)), (c₁.tm.initialState, c₂.tm.initialState, none, b),
        mkP c₁ c₂ (fun _ => []) (Function.update (fun _ => []) c₂.tm.k₁ [c₂.outputAlphabet.symm b']) [] []⟩) =
      some (haltList (pairTM c₁ c₂ op) [c₂.outputAlphabet.symm (op b b')]) := by
  rw [Function.iterate_one]
  change some (TM2.stepAux (combineS c₁ c₂ op) _ _) = _
  simp only [combineS, TM2.stepAux]
  refine congrArg some ?_
  show TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext j
  rcases j with j | j | j
  · simp [haltList, mkP, pairTM, Function.update_apply]
  · by_cases h : j = c₂.tm.k₁
    · subst h; simp [haltList, mkP, pairTM]; rfl
    · simp [haltList, mkP, pairTM, h, Function.update_apply]
  · cases j <;> simp [haltList, mkP, pairTM, Function.update_apply]

theorem pair_run (x : List Bool) (bf bg : Bool) (n₁ n₂ : ℕ)
    (e₁ : (flip bind c₁.tm.step)^[n₁] (some (initList c₁.tm (x.map c₁.inputAlphabet.symm))) =
      some (haltList c₁.tm [c₁.outputAlphabet.symm bf]))
    (e₂ : (flip bind c₂.tm.step)^[n₂] (some (initList c₂.tm (x.map c₂.inputAlphabet.symm))) =
      some (haltList c₂.tm [c₂.outputAlphabet.symm bg])) :
    ∃ N, N ≤ n₁ + n₂ + 3 * x.length + 5 ∧
      (flip bind (pairTM c₁ c₂ op).step)^[N]
        (some (initList (pairTM c₁ c₂ op) (x.map c₁.inputAlphabet.symm))) =
        some (haltList (pairTM c₁ c₂ op) [c₂.outputAlphabet.symm (op bf bg)]) := by
  set i₁ := c₁.tm.initialState
  set i₂ := c₂.tm.initialState
  have hI : initList (pairTM c₁ c₂ op) (x.map c₁.inputAlphabet.symm) =
      ⟨some (.inr (.inr .split)), (i₁, i₂, none, false),
        mkP c₁ c₂ (Function.update (fun _ => []) c₁.tm.k₀ (x.map c₁.inputAlphabet.symm)) (fun _ => []) [] []⟩ := by
    show TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
    congr 1
    funext j
    rcases j with j | j | j
    · by_cases h : j = c₁.tm.k₀
      · subst h; simp [initList, mkP, pairTM]; rfl
      · simp [initList, mkP, pairTM, h, Function.update_apply]
    · simp [initList, mkP, pairTM]
    · cases j <;> simp [initList, mkP, pairTM]
  have s1 := phaseSplit (c₁ := c₁) (c₂ := c₂) (op := op) (i₁, i₂, none, false) rfl (fun _ => [])
    (fun _ => []) (x.map c₁.inputAlphabet.symm) [] []
  have hx : ((x.map c₁.inputAlphabet.symm).map c₁.inputAlphabet).reverseAux [] = x.reverse := by
    simp [List.reverseAux_eq, List.map_map, Function.comp_def]
  rw [hx] at s1
  have s2 := phaseRestore (c₁ := c₁) (c₂ := c₂) (op := op) (i₁, i₂, none, false) rfl (fun _ => [])
    (fun _ => []) x.reverse x.reverse []
  have hx2 : (x.reverse.map c₁.inputAlphabet.symm).reverseAux [] = x.map c₁.inputAlphabet.symm := by
    simp [List.reverseAux_eq, List.map_reverse]
  rw [hx2] at s2
  have e0 : Function.update (fun j => ([] : List (c₁.tm.Γ j))) c₁.tm.k₀ [] = fun _ => [] := by
    funext j; simp [Function.update_apply]
  rw [e0] at s1
  rw [e0] at s2
  have s3 := iter_sim _ _ _ (simP₁ (op := op) (i₂, none, false) (fun _ => []) [] x.reverse) n₁ _ _ e₁
  have h3a : liftCfgP₁ (op := op) (i₂, none, false) (fun _ => []) [] x.reverse
      (initList c₁.tm (x.map c₁.inputAlphabet.symm)) =
      ⟨some (.inl c₁.tm.main), (i₁, i₂, none, false),
        mkP c₁ c₂ (Function.update (fun _ => []) c₁.tm.k₀ (x.map c₁.inputAlphabet.symm)) (fun _ => []) [] x.reverse⟩ := by
    unfold liftCfgP₁; rw [initList_stk]; rfl
  have h3b : liftCfgP₁ (op := op) (i₂, none, false) (fun _ => []) [] x.reverse
      (haltList c₁.tm [c₁.outputAlphabet.symm bf]) =
      ⟨some (.inr (.inr .save)), (i₁, i₂, none, false),
        mkP c₁ c₂ (Function.update (fun _ => []) c₁.tm.k₁ [c₁.outputAlphabet.symm bf]) (fun _ => []) [] x.reverse⟩ := by
    unfold liftCfgP₁; rw [haltList_stk]; rfl
  rw [h3a, h3b] at s3
  have s4 := stepSave (op := op) i₁ i₂ (fun _ => []) x.reverse bf
  have e0' : (fun j => ([] : List (c₂.tm.Γ j))) = Function.update (fun j => ([] : List (c₂.tm.Γ j))) c₂.tm.k₀ [] := by
    funext j; simp [Function.update_apply]
  have s5 := phaseFeed (c₁ := c₁) (c₂ := c₂) (op := op) (i₁, i₂, none, bf) rfl (fun _ => [])
    (fun _ => []) [] x.reverse []
  rw [← e0'] at s5
  have hx3 : (x.reverse.map c₂.inputAlphabet.symm).reverseAux [] = x.map c₂.inputAlphabet.symm := by
    simp [List.reverseAux_eq, List.map_reverse]
  rw [hx3] at s5
  have s6 := iter_sim _ _ _ (simP₂ (op := op) i₁ (none, bf) (fun _ => []) [] []) n₂ _ _ e₂
  have h6a : liftCfgP₂ (op := op) i₁ (none, bf) (fun _ => []) [] []
      (initList c₂.tm (x.map c₂.inputAlphabet.symm)) =
      ⟨some (.inr (.inl c₂.tm.main)), (i₁, i₂, none, bf),
        mkP c₁ c₂ (fun _ => []) (Function.update (fun _ => []) c₂.tm.k₀ (x.map c₂.inputAlphabet.symm)) [] []⟩ := by
    unfold liftCfgP₂; rw [initList_stk]; rfl
  have h6b : liftCfgP₂ (op := op) i₁ (none, bf) (fun _ => []) [] []
      (haltList c₂.tm [c₂.outputAlphabet.symm bg]) =
      ⟨some (.inr (.inr .combine)), (i₁, i₂, none, bf),
        mkP c₁ c₂ (fun _ => []) (Function.update (fun _ => []) c₂.tm.k₁ [c₂.outputAlphabet.symm bg]) [] []⟩ := by
    unfold liftCfgP₂; rw [haltList_stk]; rfl
  rw [h6a, h6b] at s6
  have s7 := stepCombine (c₁ := c₁) (c₂ := c₂) (op := op) bf bg
  refine ⟨_, ?_, hI ▸ iter_trans _ (iter_trans _ (iter_trans _ (iter_trans _ (iter_trans _
    (iter_trans _ s1 s2) s3) s4) s5) s6) s7⟩
  simp only [List.length_map, List.length_reverse]
  omega

end Pair

/-- **vETM fan-out brick.** If one machine decides `f` within `T₁` steps and another decides `g`
within `T₂` steps on the same input code, one machine computes `op (f a) (g a)` within
`T₁ a + T₂ a + 3 * (ea a).length + 5` steps: copy the input, run both, combine the two bits. -/
theorem computableWithin_pair {α : Type} (ea : α → List Bool) (f g : α → Bool)
    (op : Bool → Bool → Bool) (T₁ T₂ : α → ℕ)
    (h₁ : ComputableWithin ea Computability.encodeBool f T₁)
    (h₂ : ComputableWithin ea Computability.encodeBool g T₂) :
    ComputableWithin ea Computability.encodeBool (fun a => op (f a) (g a))
      (fun a => T₁ a + T₂ a + 3 * (ea a).length + 5) := by
  obtain ⟨c₁, hc₁⟩ := h₁
  obtain ⟨c₂, hc₂⟩ := h₂
  refine ⟨⟨pairTM c₁ c₂ op, c₁.inputAlphabet, c₂.outputAlphabet⟩, fun a => ?_⟩
  obtain ⟨⟨⟨n₁, e₁⟩, b₁⟩⟩ := hc₁ a
  obtain ⟨⟨⟨n₂, e₂⟩, b₂⟩⟩ := hc₂ a
  change n₁ ≤ T₁ a at b₁
  change n₂ ≤ T₂ a at b₂
  obtain ⟨N, hN, hrun⟩ := pair_run (op := op) (ea a) (f a) (g a) n₁ n₂ e₁ e₂
  exact ⟨⟨⟨N, hrun⟩, by show N ≤ T₁ a + T₂ a + 3 * (ea a).length + 5; omega⟩⟩


end VETM

#print axioms VETM.computableWithin_comp
#print axioms VETM.decidableWithin_comp
#print axioms VETM.computableWithin_mono
#print axioms VETM.decidableWithin_mono
#print axioms VETM.computableWithin_congr
#print axioms VETM.computableWithin_id
#print axioms VETM.computableWithin_loop
#print axioms VETM.computableWithin_loop_le

#print axioms VETM.computableWithin_pair

/-! ## vETM polynomial-time machine bricks

English first: a machine that runs within a polynomial number of steps in the length of its
input code, followed by another such machine, is again such a machine; so poly-time reductions
compose, and a poly-time decider after a poly-time reduction is a poly-time decider.

The hub's own polynomial-time notions are `PEqualNP.Library.ComputableInPolyTime`,
`DecidableInPolyTime`, `P` and `PolyTimeReducible` (hub file `PEqualNP/Defs/Base.lean`, pnp closure
6b010a357760, lines 30-32, 40-41, 55-56, 68-71). Their bodies are copied byte for byte below, in
the local namespace `VETM`. In a hand-in: delete the four local definitions, add
`import PEqualNP.Defs.Base` and `open PEqualNP.Library`. These bricks cover the binary alphabet
(`List Bool` codes), which is the alphabet of `P` and `PolyTimeReducible`; `NP`'s verifier uses the
`Bool ⊕ Bool` alphabet of `encodePair` and is not covered here. -/

namespace VETM
open Turing

def ComputableInPolyTime {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) :
    Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime ea eb f)

def DecidableInPolyTime {α αΓ : Type} (ea : α → List αΓ) (S : Set α) : Prop :=
  ∃ f : α → Bool, (∀ a, a ∈ S ↔ f a = true) ∧ ComputableInPolyTime ea Computability.encodeBool f

def P : Set (Language Bool) :=
  {L | DecidableInPolyTime (fun x : List Bool => x) L}

def PolyTimeReducible (L₁ L₂ : Language Bool) : Prop :=
  ∃ f : List Bool → List Bool,
    ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) f ∧
      ∀ x, x ∈ L₁ ↔ f x ∈ L₂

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

/-- The hub's poly-time notion, read as a `ComputableWithin` budget: computable in polynomial time
means computable within `p (length of the input code)` steps for some polynomial `p`. -/
theorem computableInPolyTime_iff {α β : Type} (ea : α → List Bool) (eb : β → List Bool)
    (g : α → β) :
    ComputableInPolyTime ea eb g ↔
      ∃ p : Polynomial ℕ, ComputableWithin ea eb g (fun a => p.eval (ea a).length) := by
  constructor
  · rintro ⟨c⟩
    exact ⟨c.time, c.toTM2ComputableAux, fun a => ⟨c.outputsFun a⟩⟩
  · rintro ⟨p, c, hc⟩
    exact ⟨{ toTM2ComputableAux := c, time := p, outputsFun := fun a => (hc a).some }⟩

/-- A machine within a budget bounded by `c * (length + 1)^k` is a poly-time machine in the
hub's sense. -/
theorem computableInPolyTime_of_within {α β : Type} (ea : α → List Bool) (eb : β → List Bool)
    (g : α → β) (T : α → ℕ) (h : ComputableWithin ea eb g T)
    (hT : ∃ c k : ℕ, ∀ a, T a ≤ c * ((ea a).length + 1) ^ k) :
    ComputableInPolyTime ea eb g := by
  obtain ⟨c, k, hck⟩ := hT
  refine (computableInPolyTime_iff ea eb g).2
    ⟨Polynomial.C c * (Polynomial.X + 1) ^ k, computableWithin_mono ea eb g T _ (fun a => ?_) h⟩
  simpa using hck a

/-- A time-bounded machine writes at most a constant number of symbols per step, so the output
code is at most the input length plus `M` times the step budget, for a constant `M`. -/
theorem computableWithin_out_len {α β : Type} (ea : α → List Bool) (eb : β → List Bool)
    (g : α → β) (T : α → ℕ) (h : ComputableWithin ea eb g T) :
    ∃ M : ℕ, ∀ a, (eb (g a)).length ≤ (ea a).length + T a * M := by
  obtain ⟨c, hc⟩ := h
  refine ⟨maxPush c.tm, fun a => ?_⟩
  obtain ⟨⟨⟨n, e⟩, b⟩⟩ := hc a
  change n ≤ T a at b
  have hl := out_len c.tm _ _ n e
  simp only [List.length_map] at hl
  have : n * maxPush c.tm ≤ T a * maxPush c.tm := Nat.mul_le_mul_right _ b
  omega

/-- A poly-time machine writes an output code of length polynomial in the input length. -/
theorem computableInPolyTime_out_len {α β : Type} (ea : α → List Bool) (eb : β → List Bool)
    (g : α → β) (h : ComputableInPolyTime ea eb g) :
    ∃ c k : ℕ, ∀ a, (eb (g a)).length ≤ c * ((ea a).length + 1) ^ k := by
  obtain ⟨p, hp⟩ := (computableInPolyTime_iff ea eb g).1 h
  obtain ⟨M, hM⟩ := computableWithin_out_len ea eb g _ hp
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

/-- **Poly-time machines compose.** A poly-time machine for `g` followed by a poly-time machine
for `h` is a poly-time machine for `h ∘ g` (the budgets add, and the hand-over is poly-long). -/
theorem computableInPolyTime_comp {α β γ : Type} (ea : α → List Bool) (eb : β → List Bool)
    (ec : γ → List Bool) (g : α → β) (h : β → γ) (h₁ : ComputableInPolyTime ea eb g)
    (h₂ : ComputableInPolyTime eb ec h) : ComputableInPolyTime ea ec (h ∘ g) := by
  obtain ⟨C, K', hC⟩ := computableInPolyTime_out_len ea eb g h₁
  obtain ⟨p₁, hp₁⟩ := (computableInPolyTime_iff ea eb g).1 h₁
  obtain ⟨p₂, hp₂⟩ := (computableInPolyTime_iff eb ec h).1 h₂
  obtain ⟨c₂, k₂, hc₂⟩ := poly_eval_le p₂
  obtain ⟨K, hK⟩ := computableWithin_comp ea eb ec g h _ _ hp₁ hp₂
  refine (computableInPolyTime_iff ea ec (h ∘ g)).2
    ⟨Polynomial.C K * (p₁ + Polynomial.C c₂ *
        (Polynomial.C (C + 1) * (Polynomial.X + 1) ^ K') ^ k₂ + Polynomial.X + 1),
      computableWithin_mono ea ec (h ∘ g) _ _ (fun a => ?_) hK⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one]
  set n := (ea a).length
  have hp : 1 ≤ (n + 1) ^ K' := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hL : (eb (g a)).length + 1 ≤ (C + 1) * (n + 1) ^ K' := by
    have := hC a
    calc (eb (g a)).length + 1 ≤ C * (n + 1) ^ K' + (n + 1) ^ K' := Nat.add_le_add this hp
      _ = (C + 1) * (n + 1) ^ K' := by ring
  have hT : p₂.eval (eb (g a)).length ≤ c₂ * ((C + 1) * (n + 1) ^ K') ^ k₂ :=
    (hc₂ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL _))
  exact Nat.mul_le_mul_left _ (by omega)

/-- **Identity is poly-time**: the do-nothing machine on bit lists. -/
theorem computableInPolyTime_id :
    ComputableInPolyTime (fun l : List Bool => l) (fun l : List Bool => l) id :=
  computableInPolyTime_of_within _ _ _ _ computableWithin_id ⟨1, 0, fun _ => by simp⟩

/-- Only the output bits matter: two functions with the same output codes are poly-time together. -/
theorem computableInPolyTime_congr {α β γ : Type} (ea : α → List Bool) (eb : β → List Bool)
    (ec : γ → List Bool) (g : α → β) (g' : α → γ) (hbits : ∀ a, eb (g a) = ec (g' a))
    (h : ComputableInPolyTime ea eb g) : ComputableInPolyTime ea ec g' := by
  obtain ⟨p, hp⟩ := (computableInPolyTime_iff ea eb g).1 h
  exact (computableInPolyTime_iff ea ec g').2 ⟨p, computableWithin_congr ea eb ec g g' _ hbits hp⟩

/-- The hub's poly-time decidability, read as a `DecidableWithin` budget: decidable in polynomial
time means decidable within `p (length of the input code)` steps for some polynomial `p`. -/
theorem decidableInPolyTime_iff {α : Type} (ea : α → List Bool) (S : Set α) :
    DecidableInPolyTime ea S ↔
      ∃ p : Polynomial ℕ, DecidableWithin ea S (fun a => p.eval (ea a).length) := by
  constructor
  · rintro ⟨f, hf, hc⟩
    obtain ⟨p, c, hc⟩ := (computableInPolyTime_iff ea _ f).1 hc
    exact ⟨p, f, c, hf, hc⟩
  · rintro ⟨p, f, c, hf, hc⟩
    exact ⟨f, hf, (computableInPolyTime_iff ea _ f).2 ⟨p, c, hc⟩⟩

/-- **Karp brick.** A poly-time decider for `S` after a poly-time machine for `g` is a poly-time
decider for `{a | g a ∈ S}`. -/
theorem decidableInPolyTime_comp {α β : Type} (ea : α → List Bool) (eb : β → List Bool)
    (g : α → β) (S : Set β) (h₁ : ComputableInPolyTime ea eb g)
    (h₂ : DecidableInPolyTime eb S) : DecidableInPolyTime ea {a | g a ∈ S} := by
  obtain ⟨f, hf, hc⟩ := h₂
  exact ⟨f ∘ g, fun a => hf (g a),
    computableInPolyTime_comp ea eb Computability.encodeBool g f h₁ hc⟩

/-- **Fan-out brick, poly-time.** Two poly-time deciders on the same input combine, through any
two-bit operation, into one poly-time decider. -/
theorem computableInPolyTime_pair {α : Type} (ea : α → List Bool) (f g : α → Bool)
    (op : Bool → Bool → Bool) (h₁ : ComputableInPolyTime ea Computability.encodeBool f)
    (h₂ : ComputableInPolyTime ea Computability.encodeBool g) :
    ComputableInPolyTime ea Computability.encodeBool (fun a => op (f a) (g a)) := by
  obtain ⟨p₁, hp₁⟩ := (computableInPolyTime_iff ea _ f).1 h₁
  obtain ⟨p₂, hp₂⟩ := (computableInPolyTime_iff ea _ g).1 h₂
  refine (computableInPolyTime_iff ea _ _).2
    ⟨p₁ + p₂ + 3 * Polynomial.X + 5, computableWithin_mono ea _ _ _ _ (fun a => ?_)
      (computableWithin_pair ea f g op _ _ hp₁ hp₂)⟩
  simp

/-- Poly-time deciders are closed under intersection. -/
theorem decidableInPolyTime_inter {α : Type} (ea : α → List Bool) (S S' : Set α)
    (h₁ : DecidableInPolyTime ea S) (h₂ : DecidableInPolyTime ea S') :
    DecidableInPolyTime ea (S ∩ S') := by
  obtain ⟨f, hf, hc⟩ := h₁
  obtain ⟨g, hg, hd⟩ := h₂
  refine ⟨fun a => f a && g a, fun a => ?_, computableInPolyTime_pair ea f g (· && ·) hc hd⟩
  simp [Set.mem_inter_iff, hf, hg]

/-- Poly-time deciders are closed under complement. -/
theorem decidableInPolyTime_compl {α : Type} (ea : α → List Bool) (S : Set α)
    (h : DecidableInPolyTime ea S) : DecidableInPolyTime ea Sᶜ := by
  obtain ⟨f, hf, hc⟩ := h
  refine ⟨fun a => !f a, fun a => ?_, computableInPolyTime_pair ea f f (fun x _ => !x) hc hc⟩
  simp [hf]

/-- **Loop brick, poly-time.** A time-bounded step repeated a polynomial number of rounds, each
round within a polynomial budget (step plus hand-over), is a poly-time machine in the hub's sense. -/
theorem computableInPolyTime_loop {S' : Type} (e : S' → List Bool) (F : S' → S') (T R B : S' → ℕ)
    (hF : ComputableWithin e e F T)
    (hgo : ∀ s, ∀ i < R s, (e (F^[i + 1] s)).head?.getD false = false)
    (hstop : ∀ s, (e (F^[R s + 1] s)).head?.getD false = true)
    (hB : ∀ s, ∀ i ≤ R s, T (F^[i] s) + 2 * (e (F^[i + 1] s)).length + 3 ≤ B s)
    (hR : ∃ c k : ℕ, ∀ s, R s + 1 ≤ c * ((e s).length + 1) ^ k)
    (hBp : ∃ c k : ℕ, ∀ s, B s ≤ c * ((e s).length + 1) ^ k) :
    ComputableInPolyTime e e (fun s => F^[R s + 1] s) := by
  obtain ⟨c₁, k₁, h₁⟩ := hR
  obtain ⟨c₂, k₂, h₂⟩ := hBp
  refine computableInPolyTime_of_within e e _ _
    (computableWithin_loop_le e F T R B hF hgo hstop hB) ⟨c₁ * c₂, k₁ + k₂, fun s => ?_⟩
  calc (R s + 1) * B s ≤ (c₁ * ((e s).length + 1) ^ k₁) * (c₂ * ((e s).length + 1) ^ k₂) :=
        Nat.mul_le_mul (h₁ s) (h₂ s)
    _ = c₁ * c₂ * ((e s).length + 1) ^ (k₁ + k₂) := by ring

/-- **Karp reductions transfer membership in P.** If `L₁` poly-time reduces to `L₂` and `L₂` is in
`P`, then `L₁` is in `P`. -/
theorem P_of_polyTimeReducible {L₁ L₂ : Language Bool} (hr : PolyTimeReducible L₁ L₂)
    (h : L₂ ∈ P) : L₁ ∈ P := by
  obtain ⟨f, hf, hx⟩ := hr
  have := decidableInPolyTime_comp (fun x : List Bool => x) (fun x : List Bool => x) f L₂ hf h
  have e : L₁ = {a | f a ∈ L₂} := Set.ext hx
  show DecidableInPolyTime (fun x : List Bool => x) L₁
  rw [e]
  exact this

/-- A vETM machine for `f` within a `c * (length + 1)^k` budget that maps members to members and
non-members to non-members is a Karp reduction in the hub's sense. -/
theorem polyTimeReducible_of_within {L₁ L₂ : Language Bool} (f : List Bool → List Bool)
    (T : List Bool → ℕ) (hf : ComputableWithin (fun x : List Bool => x) (fun x : List Bool => x) f T)
    (hT : ∃ c k : ℕ, ∀ x : List Bool, T x ≤ c * (x.length + 1) ^ k)
    (hx : ∀ x, x ∈ L₁ ↔ f x ∈ L₂) : PolyTimeReducible L₁ L₂ :=
  ⟨f, computableInPolyTime_of_within _ _ f T hf hT, hx⟩

/-- Every language poly-time reduces to itself. -/
theorem polyTimeReducible_refl (L : Language Bool) : PolyTimeReducible L L :=
  ⟨id, computableInPolyTime_id, fun _ => Iff.rfl⟩

/-- Poly-time reductions chain. -/
theorem polyTimeReducible_trans {L₁ L₂ L₃ : Language Bool} (h₁ : PolyTimeReducible L₁ L₂)
    (h₂ : PolyTimeReducible L₂ L₃) : PolyTimeReducible L₁ L₃ := by
  obtain ⟨f, hf, hx⟩ := h₁
  obtain ⟨g, hg, hy⟩ := h₂
  exact ⟨g ∘ f, computableInPolyTime_comp _ _ _ f g hf hg, fun x => (hx x).trans (hy (f x))⟩

end VETM

#print axioms VETM.poly_eval_le
#print axioms VETM.computableInPolyTime_iff
#print axioms VETM.computableInPolyTime_of_within
#print axioms VETM.computableWithin_out_len
#print axioms VETM.computableInPolyTime_out_len
#print axioms VETM.computableInPolyTime_comp
#print axioms VETM.computableInPolyTime_id
#print axioms VETM.computableInPolyTime_congr
#print axioms VETM.decidableInPolyTime_iff
#print axioms VETM.decidableInPolyTime_comp
#print axioms VETM.computableInPolyTime_pair
#print axioms VETM.decidableInPolyTime_inter
#print axioms VETM.decidableInPolyTime_compl
#print axioms VETM.computableInPolyTime_loop
#print axioms VETM.P_of_polyTimeReducible
#print axioms VETM.polyTimeReducible_of_within
#print axioms VETM.polyTimeReducible_refl
#print axioms VETM.polyTimeReducible_trans

/-! ### Start setting: the polynomial bound handed in up front

[S] Steven Hrovat, 2026-12-10 22:15 (CET), relayed: the poly-time machine's initial start setting is
the polynomial bound `(c, k)`, handed in up front and not computed; every step after it is counted.
First author of this packaging: StevenHrovat (DMP). Attribution lives in comments only; the hub
definitions above are unchanged. -/

namespace VETM

/-- Start setting (first author: StevenHrovat, DMP): the polynomial bound `c * (n+1)^k` is given
up front; every step after it is counted. -/
structure StartSetting where
  /-- the constant factor of the bound -/
  c : ℕ
  /-- the exponent of the bound -/
  k : ℕ

/-- The step allowance a start setting grants on an input code of length `n`: `c * (n+1)^k`. -/
def StartSetting.bound (σ : StartSetting) (n : ℕ) : ℕ := σ.c * (n + 1) ^ σ.k

/-- A machine for `g` runs from start setting `σ`: on every input it halts with the code of
`g a` within `σ.bound (length of the input code)` counted steps. -/
def RunsFrom {α β : Type} (σ : StartSetting) (ea : α → List Bool) (eb : β → List Bool)
    (g : α → β) : Prop :=
  ComputableWithin ea eb g (fun a => σ.bound (ea a).length)

/-- A decider for `S` runs from start setting `σ`. -/
def DecidesFrom {α : Type} (σ : StartSetting) (ea : α → List Bool) (S : Set α) : Prop :=
  DecidableWithin ea S (fun a => σ.bound (ea a).length)

/-- The start setting of a composite, from the two given settings and two machine constants:
`K` (the chaining factor of `computableWithin_comp`) and `M` (symbols written per step). -/
def StartSetting.comp (σ₁ σ₂ : StartSetting) (K M : ℕ) : StartSetting :=
  ⟨K * (σ₁.c + σ₂.c * (2 + σ₁.c * M) ^ σ₂.k + 2), (σ₁.k + 1) * (σ₂.k + 1)⟩

/-- A machine that runs from a start setting is poly-time in the hub's sense. -/
theorem RunsFrom.polyTime {α β : Type} {σ : StartSetting} {ea : α → List Bool}
    {eb : β → List Bool} {g : α → β} (h : RunsFrom σ ea eb g) : ComputableInPolyTime ea eb g :=
  computableInPolyTime_of_within ea eb g _ h ⟨σ.c, σ.k, fun _ => le_refl _⟩

/-- Every poly-time machine in the hub's sense runs from some start setting. -/
theorem exists_runsFrom {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (g : α → β)
    (h : ComputableInPolyTime ea eb g) : ∃ σ : StartSetting, RunsFrom σ ea eb g := by
  obtain ⟨p, hp⟩ := (computableInPolyTime_iff ea eb g).1 h
  obtain ⟨c, k, hck⟩ := poly_eval_le p
  exact ⟨⟨c, k⟩, computableWithin_mono ea eb g _ _ (fun a => hck _) hp⟩

/-- A larger start setting never breaks a machine that already runs from a smaller one. -/
theorem RunsFrom.mono {α β : Type} {σ σ' : StartSetting} {ea : α → List Bool}
    {eb : β → List Bool} {g : α → β} (hle : ∀ n, σ.bound n ≤ σ'.bound n)
    (h : RunsFrom σ ea eb g) : RunsFrom σ' ea eb g :=
  computableWithin_mono ea eb g _ _ (fun a => hle _) h

/-- **The start setting carries through composition.** If `g` runs from `σ₁` and `h` runs from
`σ₂`, then `h ∘ g` runs from the explicit setting `σ₁.comp σ₂ K M`, for two machine constants. -/
theorem RunsFrom.comp {α β γ : Type} {σ₁ σ₂ : StartSetting} {ea : α → List Bool}
    {eb : β → List Bool} {ec : γ → List Bool} {g : α → β} {h : β → γ}
    (h₁ : RunsFrom σ₁ ea eb g) (h₂ : RunsFrom σ₂ eb ec h) :
    ∃ K M : ℕ, RunsFrom (σ₁.comp σ₂ K M) ea ec (h ∘ g) := by
  obtain ⟨M, hM⟩ := computableWithin_out_len ea eb g _ h₁
  obtain ⟨K, hK⟩ := computableWithin_comp ea eb ec g h _ _ h₁ h₂
  refine ⟨K, M, computableWithin_mono ea ec (h ∘ g) _ _ (fun a => ?_) hK⟩
  obtain ⟨c₁, k₁⟩ := σ₁
  obtain ⟨c₂, k₂⟩ := σ₂
  have h0 := hM a
  simp only [StartSetting.bound, StartSetting.comp] at h0 ⊢
  set n := (ea a).length
  have hk1 : k₁ ≤ (k₁ + 1) * (k₂ + 1) := by nlinarith
  have hk2 : 1 ≤ (k₁ + 1) * (k₂ + 1) := by nlinarith
  have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
  have hA : (n + 1) ^ k₁ ≤ (n + 1) ^ (k₁ + 1) := Nat.pow_le_pow_right hn1 (Nat.le_succ _)
  have hB : n + 1 ≤ (n + 1) ^ (k₁ + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
  -- the hand-over: its length plus one is at most (2 + c₁ M) (n+1)^(k₁+1)
  have hL : (eb (g a)).length + 1 ≤ (2 + c₁ * M) * (n + 1) ^ (k₁ + 1) := by
    have : c₁ * (n + 1) ^ k₁ * M ≤ c₁ * M * (n + 1) ^ (k₁ + 1) := by
      calc c₁ * (n + 1) ^ k₁ * M = c₁ * M * (n + 1) ^ k₁ := by ring
        _ ≤ c₁ * M * (n + 1) ^ (k₁ + 1) := Nat.mul_le_mul_left _ hA
    have h1 : 1 ≤ (n + 1) ^ (k₁ + 1) := Nat.one_le_pow _ _ hn1
    calc (eb (g a)).length + 1 ≤ n + c₁ * (n + 1) ^ k₁ * M + 1 := by omega
      _ ≤ (n + 1) ^ (k₁ + 1) + c₁ * M * (n + 1) ^ (k₁ + 1) + (n + 1) ^ (k₁ + 1) := by omega
      _ = (2 + c₁ * M) * (n + 1) ^ (k₁ + 1) := by ring
  have hT₂ : c₂ * ((eb (g a)).length + 1) ^ k₂ ≤ c₂ * (2 + c₁ * M) ^ k₂ * (n + 1) ^ ((k₁ + 1) * (k₂ + 1)) := by
    calc c₂ * ((eb (g a)).length + 1) ^ k₂ ≤ c₂ * ((2 + c₁ * M) * (n + 1) ^ (k₁ + 1)) ^ k₂ :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL _)
      _ = c₂ * (2 + c₁ * M) ^ k₂ * (n + 1) ^ ((k₁ + 1) * k₂) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ c₂ * (2 + c₁ * M) ^ k₂ * (n + 1) ^ ((k₁ + 1) * (k₂ + 1)) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (Nat.mul_le_mul_left _ (Nat.le_succ _)))
  have hE1 : (n + 1) ^ k₁ ≤ (n + 1) ^ ((k₁ + 1) * (k₂ + 1)) :=
    Nat.pow_le_pow_right hn1 hk1
  have hE2 : n + 1 ≤ (n + 1) ^ ((k₁ + 1) * (k₂ + 1)) := by
    calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
      _ ≤ (n + 1) ^ ((k₁ + 1) * (k₂ + 1)) := Nat.pow_le_pow_right hn1 hk2
  have hE3 : 1 ≤ (n + 1) ^ ((k₁ + 1) * (k₂ + 1)) := Nat.one_le_pow _ _ hn1
  have hsum : c₁ * (n + 1) ^ k₁ + c₂ * ((eb (g a)).length + 1) ^ k₂ + n + 1 ≤
      (c₁ + c₂ * (2 + c₁ * M) ^ k₂ + 2) * (n + 1) ^ ((k₁ + 1) * (k₂ + 1)) := by
    have := Nat.mul_le_mul_left c₁ hE1
    nlinarith
  calc K * (c₁ * (n + 1) ^ k₁ + c₂ * ((eb (g a)).length + 1) ^ k₂ + n + 1)
      ≤ K * ((c₁ + c₂ * (2 + c₁ * M) ^ k₂ + 2) * (n + 1) ^ ((k₁ + 1) * (k₂ + 1))) := Nat.mul_le_mul_left _ hsum
    _ = K * (c₁ + c₂ * (2 + c₁ * M) ^ k₂ + 2) * (n + 1) ^ ((k₁ + 1) * (k₂ + 1)) := by ring

/-- **Karp brick from start settings.** A reduction running from `σ₁` followed by a decider
running from `σ₂` decides the pulled-back set from the explicit setting `σ₁.comp σ₂ K M`. -/
theorem DecidesFrom.comp {α β : Type} {σ₁ σ₂ : StartSetting} {ea : α → List Bool}
    {eb : β → List Bool} {g : α → β} {S : Set β}
    (h₁ : RunsFrom σ₁ ea eb g) (h₂ : DecidesFrom σ₂ eb S) :
    ∃ K M : ℕ, DecidesFrom (σ₁.comp σ₂ K M) ea {a | g a ∈ S} := by
  obtain ⟨f, c, hf, hc⟩ := h₂
  obtain ⟨K, M, hKM⟩ := RunsFrom.comp (h := f) h₁ ⟨c, hc⟩
  obtain ⟨c', hc'⟩ := hKM
  exact ⟨K, M, f ∘ g, c', fun a => hf (g a), hc'⟩

/-- A decider that runs from a start setting decides in polynomial time in the hub's sense. -/
theorem DecidesFrom.polyTime {α : Type} {σ : StartSetting} {ea : α → List Bool} {S : Set α}
    (h : DecidesFrom σ ea S) : DecidableInPolyTime ea S := by
  obtain ⟨f, c, hf, hc⟩ := h
  exact ⟨f, hf, RunsFrom.polyTime (σ := σ) ⟨c, hc⟩⟩

/-- A Karp reduction handed in as a machine with its start setting is a hub Karp reduction. -/
theorem polyTimeReducible_of_runsFrom {L₁ L₂ : Language Bool} (σ : StartSetting)
    (f : List Bool → List Bool) (hf : RunsFrom σ (fun x : List Bool => x) (fun x : List Bool => x) f)
    (hx : ∀ x, x ∈ L₁ ↔ f x ∈ L₂) : PolyTimeReducible L₁ L₂ :=
  ⟨f, hf.polyTime, hx⟩

end VETM

#print axioms VETM.RunsFrom.polyTime
#print axioms VETM.exists_runsFrom
#print axioms VETM.RunsFrom.mono
#print axioms VETM.RunsFrom.comp
#print axioms VETM.DecidesFrom.comp
#print axioms VETM.DecidesFrom.polyTime
#print axioms VETM.polyTimeReducible_of_runsFrom


/-! ## Raw machine bricks for self-delimiting codes (`encodeNat`, `encodeInt`, `encodeList`)

English first: single-stack machines pop or push one bit, drop `k` bits, skip one self-delimiting
natural number (`encodeNat`), skip a tagged list element, and loop an element-skipping machine to
skip an entire self-delimiting list (`encodeList`), all with explicit step budgets and
`StartSetting` / `RunsFrom` bounds.

The three code definitions (`encodeNat`, `encodeInt`, `encodeList`) are copied byte for byte from
the hub file `PEqualNP/Defs/CircuitLowerBounds.lean` (OpenGoat pnp closure 695e454d3e42,
lines 162-174), placed in `namespace VETM` so this file compiles against Mathlib alone. In a
hand-in: delete the three local definitions, add `import PEqualNP.Defs.CircuitLowerBounds` and
`open PEqualNP.CircuitLowerBounds`. -/

namespace VETM
open Turing

attribute [local instance] FinTM2.kDecidableEq FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

-- hub PEqualNP/Defs/CircuitLowerBounds.lean (pnp closure 695e454d3e42), lines 162-174, byte for byte:
/-- A natural number in binary, self-delimiting: each bit is preceded by `true`, and `false`
ends the number. -/
def encodeNat (m : ℕ) : List Bool :=
  (Nat.bits m).flatMap (fun b => [true, b]) ++ [false]

/-- An integer: a sign bit (`true` for negative), then its absolute value. -/
def encodeInt (z : ℤ) : List Bool :=
  decide (z < 0) :: encodeNat z.natAbs

/-- A list, self-delimiting: each element is preceded by `true`, and `false` ends the list. -/
def encodeList {α : Type} (e : α → List Bool) (l : List α) : List Bool :=
  l.flatMap (fun a => true :: e a) ++ [false]

/-! ### Code-length and pullback helpers -/

/-- Restricting the inputs of a time-bounded machine along a map `f` keeps the same machine and
pulls back the step budget; drafted by Neon, checked by Moin. Reuses `ComputableWithin` from
`VETM.lean` (vETM toolkit). -/
theorem computableWithin_pullback {α α' β : Type} (f : α' → α) (ea : α → List Bool)
    (eb : β → List Bool) (g : α → β) (T : α → ℕ) (h : ComputableWithin ea eb g T) :
    ComputableWithin (ea ∘ f) eb (g ∘ f) (T ∘ f) := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun a' => hc (f a')⟩

/-- Restricting the inputs of a machine running from a start setting preserves the same start
setting; drafted by Neon, checked by Moin. Reuses `RunsFrom` from `VETM.lean` (vETM toolkit,
start-setting packaging first author StevenHrovat, DMP). -/
theorem runsFrom_pullback {α α' β : Type} {σ : StartSetting} (f : α' → α) (ea : α → List Bool)
    (eb : β → List Bool) (g : α → β) (h : RunsFrom σ ea eb g) :
    RunsFrom σ (ea ∘ f) eb (g ∘ f) :=
  computableWithin_pullback f ea eb g (fun a => σ.bound (ea a).length) h

/-- Doubling each bit with a leading `true` tag produces a list of twice the length; drafted by
Neon, checked by Moin. -/
theorem flatMap_pair_length (bs : List Bool) :
    (bs.flatMap (fun b => [true, b])).length = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [List.flatMap_cons, ih]; omega

/-- The self-delimiting binary code of `m` has length `2 * (Nat.bits m).length + 1`; drafted by
Neon, checked by Moin. -/
theorem encodeNat_length (m : ℕ) : (encodeNat m).length = 2 * (Nat.bits m).length + 1 := by
  unfold encodeNat
  rw [List.length_append, flatMap_pair_length]
  rfl

/-- An empty list encodes to the single stop bit `[false]`; drafted by Neon, checked by Moin. -/
theorem encodeList_nil {α : Type} (e : α → List Bool) : encodeList e [] = [false] := rfl

/-- A non-empty list encodes to a leading `true` tag, the head's code, and the tail's list code;
drafted by Neon, checked by Moin. -/
theorem encodeList_cons {α : Type} (e : α → List Bool) (a : α) (as : List α) :
    encodeList e (a :: as) = true :: (e a ++ encodeList e as) := by
  simp [encodeList, List.append_assoc]

/-- Every encoded list is at least as long as its element count plus one (the tags and stop bit);
drafted by Neon, checked by Moin. -/
theorem encodeList_length_ge {α : Type} (e : α → List Bool) (l : List α) :
    l.length + 1 ≤ (encodeList e l).length := by
  induction l with
  | nil => simp [encodeList_nil]
  | cons a as ih =>
    rw [encodeList_cons, List.length_cons, List.length_cons, List.length_append]
    omega

/-! ### N1: pop one bit (`List.tail`) -/

/-- The one-stack machine whose single statement pops the top bit and halts (adapted from `idTM`
in `VETM.lean`). -/
def tailTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Unit
  initialState := ()
  m := fun _ => TM2.Stmt.pop () (fun _ _ => ()) TM2.Stmt.halt

/-- Mapping the identity function over a bit list leaves it unchanged; drafted by Neon, checked by
Moin. -/
theorem list_map_id (l : List Bool) : l.map id = l := by
  induction l with
  | nil => rfl
  | cons b bs ih => simp [ih]

/-- Updating the single stack of a `Unit`-indexed stack family replaces its value everywhere;
drafted by Neon, checked by Moin. -/
theorem unit_update_eq (l : List Bool) :
    Function.update (fun _ : Unit => ([] : List Bool)) () l = fun _ : Unit => l := by
  funext u; cases u; simp

/-- Dropping the head of a bit list costs one step on a single-stack machine; drafted by Neon,
checked by Moin. Reuses the `idTM` / `computableWithin_id` template from `VETM.lean`
(vETM toolkit). -/
theorem computableWithin_tail :
    ComputableWithin (fun l : List Bool => l) (fun l : List Bool => l) List.tail (fun _ => 1) := by
  refine ⟨⟨tailTM, Equiv.refl Bool, Equiv.refl Bool⟩, fun l => ⟨⟨⟨1, ?_⟩, le_refl _⟩⟩⟩
  have h1 : l.map (Equiv.refl Bool).invFun = l := list_map_id l
  have h2 : l.tail.map (Equiv.refl Bool).invFun = l.tail := list_map_id l.tail
  refine (congrArg (fun x : List Bool =>
    (flip bind tailTM.step)^[1] (some (initList tailTM x))) h1).trans ?_
  refine Eq.trans ?_ (congrArg (fun y : List Bool => some (haltList tailTM y)) h2.symm)
  rw [Function.iterate_one]
  have hI : (initList tailTM l).stk = fun _ : Unit => l :=
    (initList_stk tailTM l).trans (unit_update_eq l)
  have hH : (haltList tailTM l.tail).stk = fun _ : Unit => l.tail :=
    (haltList_stk tailTM l.tail).trans (unit_update_eq l.tail)
  change some (TM2.stepAux (TM2.Stmt.pop () (fun _ _ => ()) TM2.Stmt.halt) ()
    (initList tailTM l).stk) = some ⟨none, (), (haltList tailTM l.tail).stk⟩
  rw [hI, hH]
  refine congrArg some ?_
  simp only [TM2.stepAux]
  congr 1

/-- Dropping the head of a bit list runs from the constant start setting `⟨1, 0⟩`; drafted by
Neon, checked by Moin. Reuses `RunsFrom` and `computableWithin_id` pattern from `VETM.lean`
(vETM toolkit; start-setting packaging first author StevenHrovat, DMP). -/
theorem runsFrom_tail :
    RunsFrom ⟨1, 0⟩ (fun l : List Bool => l) (fun l : List Bool => l) List.tail :=
  computableWithin_mono _ _ _ _ _ (fun _ => by simp [StartSetting.bound]) computableWithin_tail

/-! ### N2: push one bit (`fun l => b :: l`) -/

/-- The one-stack machine whose single statement pushes the fixed bit `b` and halts (adapted from
`idTM` in `VETM.lean`). -/
def consTM (b : Bool) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Unit
  initialState := ()
  m := fun _ => TM2.Stmt.push () (fun _ => b) TM2.Stmt.halt

/-- Prepending a fixed bit `b` to a bit list costs one step on a single-stack machine; drafted by
Neon, checked by Moin. Reuses the `idTM` / `computableWithin_id` template from `VETM.lean`
(vETM toolkit). -/
theorem computableWithin_cons (b : Bool) :
    ComputableWithin (fun l : List Bool => l) (fun l : List Bool => l)
      (fun l => b :: l) (fun _ => 1) := by
  refine ⟨⟨consTM b, Equiv.refl Bool, Equiv.refl Bool⟩, fun l => ⟨⟨⟨1, ?_⟩, le_refl _⟩⟩⟩
  have h1 : l.map (Equiv.refl Bool).invFun = l := list_map_id l
  have h2 : (b :: l).map (Equiv.refl Bool).invFun = b :: l := list_map_id (b :: l)
  refine (congrArg (fun x : List Bool =>
    (flip bind (consTM b).step)^[1] (some (initList (consTM b) x))) h1).trans ?_
  refine Eq.trans ?_ (congrArg (fun y : List Bool => some (haltList (consTM b) y)) h2.symm)
  rw [Function.iterate_one]
  have hI : (initList (consTM b) l).stk = fun _ : Unit => l :=
    (initList_stk (consTM b) l).trans (unit_update_eq l)
  have hH : (haltList (consTM b) (b :: l)).stk = fun _ : Unit => b :: l :=
    (haltList_stk (consTM b) (b :: l)).trans (unit_update_eq (b :: l))
  change some (TM2.stepAux (TM2.Stmt.push () (fun _ => b) TM2.Stmt.halt) ()
    (initList (consTM b) l).stk) = some ⟨none, (), (haltList (consTM b) (b :: l)).stk⟩
  rw [hI, hH]
  refine congrArg some ?_
  simp only [TM2.stepAux]
  congr 1

/-- Prepending a fixed bit `b` to a bit list runs from the constant start setting `⟨1, 0⟩`;
drafted by Neon, checked by Moin. Reuses `RunsFrom` from `VETM.lean` (vETM toolkit; start-setting
packaging first author StevenHrovat, DMP). -/
theorem runsFrom_cons (b : Bool) :
    RunsFrom ⟨1, 0⟩ (fun l : List Bool => l) (fun l : List Bool => l) (fun l => b :: l) :=
  computableWithin_mono _ _ _ _ _ (fun _ => by simp [StartSetting.bound]) (computableWithin_cons b)

/-! ### N3: drop `k` bits (`List.drop k`) -/

/-- A single TM2 statement that pops the stack `k` times and then halts. -/
def popStmt : ℕ → TM2.Stmt (fun _ : Unit => Bool) Unit Unit
  | 0 => TM2.Stmt.halt
  | k + 1 => TM2.Stmt.pop () (fun _ _ => ()) (popStmt k)

/-- The one-stack machine whose single statement drops `k` bits and halts (adapted from `idTM` in
`VETM.lean`). -/
def dropTM (k : ℕ) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Unit
  initialState := ()
  m := fun _ => popStmt k

/-- Executing `popStmt k` leaves the single stack with its first `k` bits dropped and halts;
drafted by Neon, checked by Moin. -/
theorem stepAux_popStmt (k : ℕ) : ∀ (S : Unit → List Bool),
    TM2.stepAux (popStmt k) () S = ⟨none, (), fun _ => (S ()).drop k⟩ := by
  induction k with
  | zero =>
    intro S
    simp only [popStmt, TM2.stepAux, List.drop_zero]
  | succ k ih =>
    intro S
    simp only [popStmt, TM2.stepAux]
    rw [ih]
    simp only [Function.update_self]
    congr 1
    funext u
    cases u
    cases h : S () <;> simp

/-- Dropping `k` bits from a bit list is computed in one TM2 step (hence within any budget `≥ 1`,
in particular linear in `k`); drafted by Neon, checked by Moin. Reuses the `idTM` /
`computableWithin_id` template from `VETM.lean` (vETM toolkit). -/
theorem computableWithin_drop (k : ℕ) :
    ComputableWithin (fun l : List Bool => l) (fun l : List Bool => l)
      (List.drop k) (fun _ => 1) := by
  refine ⟨⟨dropTM k, Equiv.refl Bool, Equiv.refl Bool⟩, fun l => ⟨⟨⟨1, ?_⟩, le_refl _⟩⟩⟩
  have h1 : l.map (Equiv.refl Bool).invFun = l := list_map_id l
  have h2 : (l.drop k).map (Equiv.refl Bool).invFun = l.drop k := list_map_id (l.drop k)
  refine (congrArg (fun x : List Bool =>
    (flip bind (dropTM k).step)^[1] (some (initList (dropTM k) x))) h1).trans ?_
  refine Eq.trans ?_ (congrArg (fun y : List Bool => some (haltList (dropTM k) y)) h2.symm)
  rw [Function.iterate_one]
  have hI : (initList (dropTM k) l).stk = fun _ : Unit => l :=
    (initList_stk (dropTM k) l).trans (unit_update_eq l)
  have hH : (haltList (dropTM k) (l.drop k)).stk = fun _ : Unit => l.drop k :=
    (haltList_stk (dropTM k) (l.drop k)).trans (unit_update_eq (l.drop k))
  change some (TM2.stepAux (popStmt k) () (initList (dropTM k) l).stk) =
    some ⟨none, (), (haltList (dropTM k) (l.drop k)).stk⟩
  rw [hI, hH, stepAux_popStmt]

/-- Dropping `k` bits from a bit list runs from the constant start setting `⟨1, 0⟩`; drafted by
Neon, checked by Moin. Reuses `RunsFrom` from `VETM.lean` (vETM toolkit; start-setting packaging
first author StevenHrovat, DMP). -/
theorem runsFrom_drop (k : ℕ) :
    RunsFrom ⟨1, 0⟩ (fun l : List Bool => l) (fun l : List Bool => l) (List.drop k) :=
  computableWithin_mono _ _ _ _ _ (fun _ => by simp [StartSetting.bound]) (computableWithin_drop k)

/-! ### N4: skip one `encodeNat` block (and `encodeInt` block) -/

/-- The single-stack loop machine that skips one self-delimiting `encodeNat` block: on a leading
`true` it discards the tag and payload bit and loops; on `false` (or empty) it halts. -/
def skipNatTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  m := fun _ =>
    TM2.Stmt.pop () (fun _ o => o.getD false)
      (TM2.Stmt.branch id
        (TM2.Stmt.pop () (fun _ _ => false) (TM2.Stmt.goto fun _ => ()))
        TM2.Stmt.halt)

/-- Running `skipNatTM` on a tagged bit stream `bs.flatMap (fun b => [true, b]) ++ (false :: rest)`
halts with `rest` in exactly `bs.length + 1` steps; drafted by Neon, checked by Moin. Adapts the
iterated-step induction pattern of `phaseA`/`phaseB` in `VETM.lean` (vETM toolkit) and
`estep_iterate` (Steven Hrovat, GUID ETM). -/
theorem skipNatTM_run (bs rest : List Bool) :
    (flip bind skipNatTM.step)^[bs.length + 1]
      (some (initList skipNatTM (bs.flatMap (fun b => [true, b]) ++ (false :: rest)))) =
    some (haltList skipNatTM rest) := by
  induction bs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one]
    change some (TM2.stepAux (skipNatTM.m ()) false
      (initList skipNatTM (false :: rest)).stk) = some (haltList skipNatTM rest)
    rw [initList_stk]
    simp only [skipNatTM, TM2.stepAux]
    refine congrArg some ?_
    show TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
    congr 1
  | cons b bs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have hstep : flip bind skipNatTM.step
        (some (initList skipNatTM ((b :: bs).flatMap (fun b => [true, b]) ++ (false :: rest)))) =
        some (initList skipNatTM (bs.flatMap (fun b => [true, b]) ++ (false :: rest))) := by
      change some (TM2.stepAux (skipNatTM.m ()) false
        (initList skipNatTM (true :: b :: (bs.flatMap (fun b => [true, b]) ++ (false :: rest)))).stk) =
        some (initList skipNatTM (bs.flatMap (fun b => [true, b]) ++ (false :: rest)))
      rw [initList_stk]
      simp only [skipNatTM, TM2.stepAux]
      refine congrArg some ?_
      show TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
      congr 1
    rw [hstep]
    exact ih

/-- Skipping one self-delimiting natural number `encodeNat m` from `encodeNat m ++ rest` is
computed in `(Nat.bits m).length + 1` steps; drafted by Neon, checked by Moin. Reuses
`ComputableWithin` from `VETM.lean` (vETM toolkit). -/
theorem computableWithin_skipNat :
    ComputableWithin (fun p : ℕ × List Bool => encodeNat p.1 ++ p.2) (fun l : List Bool => l)
      Prod.snd (fun p => (Nat.bits p.1).length + 1) := by
  refine ⟨⟨skipNatTM, Equiv.refl Bool, Equiv.refl Bool⟩, fun ⟨m, rest⟩ => ?_⟩
  have hcode : encodeNat m ++ rest = (Nat.bits m).flatMap (fun b => [true, b]) ++ (false :: rest) := by
    unfold encodeNat
    rw [List.append_assoc]
    rfl
  refine ⟨⟨⟨(Nat.bits m).length + 1, ?_⟩, le_refl _⟩⟩
  have h1 : (encodeNat m ++ rest).map (Equiv.refl Bool).invFun =
      (Nat.bits m).flatMap (fun b => [true, b]) ++ (false :: rest) :=
    (list_map_id (encodeNat m ++ rest)).trans hcode
  have h2 : rest.map (Equiv.refl Bool).invFun = rest := list_map_id rest
  refine (congrArg (fun x : List Bool =>
    (flip bind skipNatTM.step)^[(Nat.bits m).length + 1] (some (initList skipNatTM x))) h1).trans ?_
  exact (skipNatTM_run (Nat.bits m) rest).trans
    (congrArg (fun y : List Bool => some (haltList skipNatTM y)) h2.symm)

/-- Skipping one self-delimiting natural number `encodeNat m` from `encodeNat m ++ rest` runs
within the input code length; drafted by Neon, checked by Moin. Reuses `computableWithin_mono`
from `VETM.lean` (vETM toolkit). -/
theorem computableWithin_skipNat_len :
    ComputableWithin (fun p : ℕ × List Bool => encodeNat p.1 ++ p.2) (fun l : List Bool => l)
      Prod.snd (fun p => (encodeNat p.1 ++ p.2).length) := by
  refine computableWithin_mono _ _ _ _ _ (fun ⟨m, rest⟩ => ?_) computableWithin_skipNat
  rw [List.length_append, encodeNat_length]
  omega

/-- Skipping one self-delimiting natural number runs from the linear start setting `⟨1, 1⟩`;
drafted by Neon, checked by Moin. Reuses `RunsFrom` and `computableWithin_mono` from `VETM.lean`
(vETM toolkit; start-setting packaging first author StevenHrovat, DMP). -/
theorem runsFrom_skipNat :
    RunsFrom ⟨1, 1⟩ (fun p : ℕ × List Bool => encodeNat p.1 ++ p.2) (fun l : List Bool => l)
      Prod.snd := by
  refine computableWithin_mono _ _ _ _ _ (fun p => ?_) computableWithin_skipNat_len
  simp only [StartSetting.bound, one_mul, pow_one]
  omega

/-! ### N5a: skip a tagged self-delimiting block (including one `encodeList` element and `encodeInt`) -/

/-- If a machine skips a self-delimiting code `e a` within `T (a, rest)` steps, then a composite
machine skips a single tag bit followed by `e a` within a linear combination of `T` and input
length; drafted by Neon, checked by Moin. Reuses `computableWithin_comp`,
`computableWithin_congr` from `VETM.lean` (vETM toolkit) and `computableWithin_tail` (N1). -/
theorem computableWithin_skipTagged {α : Type} (e : α → List Bool) (tag : α → Bool)
    (T : α × List Bool → ℕ)
    (hskip : ComputableWithin (fun p : α × List Bool => e p.1 ++ p.2) (fun l : List Bool => l)
      Prod.snd T) :
    ∃ K : ℕ, ComputableWithin (fun p : α × List Bool => tag p.1 :: (e p.1 ++ p.2))
      (fun l : List Bool => l) Prod.snd
      (fun p => K * (1 + T p + (tag p.1 :: (e p.1 ++ p.2)).length + 1)) := by
  have h1 : ComputableWithin (fun p : α × List Bool => tag p.1 :: (e p.1 ++ p.2))
      (fun p : α × List Bool => e p.1 ++ p.2) id (fun _ => 1) := by
    have hp := computableWithin_pullback (fun p : α × List Bool => tag p.1 :: (e p.1 ++ p.2))
      (fun l : List Bool => l) (fun l : List Bool => l) List.tail (fun _ => 1) computableWithin_tail
    exact computableWithin_congr _ _ _ _ id _ (fun _ => rfl) hp
  exact computableWithin_comp _ _ _ id Prod.snd _ _ h1 hskip

/-- Start-setting form of `computableWithin_skipTagged`: peeling a leading tag bit and skipping a
self-delimiting block running from `σ` runs from `StartSetting.comp ⟨1, 0⟩ σ K M`; drafted by
Neon, checked by Moin. Reuses `RunsFrom.comp` from `VETM.lean` (vETM toolkit; start-setting
packaging first author StevenHrovat, DMP). -/
theorem runsFrom_skipTagged {α : Type} {σ : StartSetting} (e : α → List Bool) (tag : α → Bool)
    (hskip : RunsFrom σ (fun p : α × List Bool => e p.1 ++ p.2) (fun l : List Bool => l) Prod.snd) :
    ∃ K M : ℕ, RunsFrom (StartSetting.comp ⟨1, 0⟩ σ K M)
      (fun p : α × List Bool => tag p.1 :: (e p.1 ++ p.2)) (fun l : List Bool => l) Prod.snd := by
  have h1 : RunsFrom ⟨1, 0⟩ (fun p : α × List Bool => tag p.1 :: (e p.1 ++ p.2))
      (fun p : α × List Bool => e p.1 ++ p.2) id := by
    have hp := runsFrom_pullback (fun p : α × List Bool => tag p.1 :: (e p.1 ++ p.2))
      (fun l : List Bool => l) (fun l : List Bool => l) List.tail runsFrom_tail
    exact computableWithin_congr _ _ _ _ id _ (fun _ => rfl) hp
  exact RunsFrom.comp h1 hskip

/-- Skipping one self-delimiting integer `encodeInt z` from `encodeInt z ++ rest` is computed
within a linear budget in the input code length; drafted by Neon, checked by Moin. Reuses
`computableWithin_skipTagged` and `computableWithin_skipNat_len`. -/
theorem computableWithin_skipInt :
    ∃ K : ℕ, ComputableWithin (fun p : ℤ × List Bool => encodeInt p.1 ++ p.2)
      (fun l : List Bool => l) Prod.snd
      (fun p => K * (1 + (encodeNat p.1.natAbs ++ p.2).length + (encodeInt p.1 ++ p.2).length + 1)) := by
  have hnat : ComputableWithin (fun p : ℤ × List Bool => encodeNat p.1.natAbs ++ p.2)
      (fun l : List Bool => l) Prod.snd (fun p => (encodeNat p.1.natAbs ++ p.2).length) :=
    computableWithin_pullback (fun p : ℤ × List Bool => (p.1.natAbs, p.2)) _ _ Prod.snd _
      computableWithin_skipNat_len
  exact computableWithin_skipTagged (fun z : ℤ => encodeNat z.natAbs) (fun z : ℤ => decide (z < 0))
    _ hnat

/-- Skipping one self-delimiting integer runs from the explicit composite start setting
`StartSetting.comp ⟨1, 0⟩ ⟨1, 1⟩ K M`; drafted by Neon, checked by Moin. Reuses
`runsFrom_skipTagged` and `runsFrom_skipNat`. -/
theorem runsFrom_skipInt :
    ∃ K M : ℕ, RunsFrom (StartSetting.comp ⟨1, 0⟩ ⟨1, 1⟩ K M)
      (fun p : ℤ × List Bool => encodeInt p.1 ++ p.2) (fun l : List Bool => l) Prod.snd := by
  have hnat : RunsFrom ⟨1, 1⟩ (fun p : ℤ × List Bool => encodeNat p.1.natAbs ++ p.2)
      (fun l : List Bool => l) Prod.snd :=
    runsFrom_pullback (fun p : ℤ × List Bool => (p.1.natAbs, p.2)) _ _ Prod.snd runsFrom_skipNat
  exact runsFrom_skipTagged (fun z : ℤ => encodeNat z.natAbs) (fun z : ℤ => decide (z < 0)) hnat

/-- Skipping one tagged `encodeList` element (`true :: e a ++ rest`) reduces to `tail` followed by
the element skipper; drafted by Neon, checked by Moin. Reuses `computableWithin_skipTagged`. -/
theorem computableWithin_skipListElem {α : Type} (e : α → List Bool) (T : α × List Bool → ℕ)
    (hskip : ComputableWithin (fun p : α × List Bool => e p.1 ++ p.2) (fun l : List Bool => l)
      Prod.snd T) :
    ∃ K : ℕ, ComputableWithin (fun p : α × List Bool => true :: (e p.1 ++ p.2))
      (fun l : List Bool => l) Prod.snd
      (fun p => K * (1 + T p + (true :: (e p.1 ++ p.2)).length + 1)) :=
  computableWithin_skipTagged e (fun _ => true) T hskip

/-- Skipping the head element of a non-empty `encodeList` leaves the encoded tail list followed by
the suffix; drafted by Neon, checked by Moin. Reuses `computableWithin_skipListElem` and
`computableWithin_pullback`. -/
theorem computableWithin_skipListCons {α : Type} (e : α → List Bool) (T : α × List Bool → ℕ)
    (hskip : ComputableWithin (fun p : α × List Bool => e p.1 ++ p.2) (fun l : List Bool => l)
      Prod.snd T) :
    ∃ K : ℕ, ComputableWithin
      (fun p : (α × List α) × List Bool => encodeList e (p.1.1 :: p.1.2) ++ p.2)
      (fun l : List Bool => l)
      (fun p => encodeList e p.1.2 ++ p.2)
      (fun p => K * (1 + T (p.1.1, encodeList e p.1.2 ++ p.2) +
        (encodeList e (p.1.1 :: p.1.2) ++ p.2).length + 1)) := by
  obtain ⟨K, hK⟩ := computableWithin_skipListElem e T hskip
  refine ⟨K, ?_⟩
  have hp := computableWithin_pullback
    (fun p : (α × List α) × List Bool => (p.1.1, encodeList e p.1.2 ++ p.2))
    (fun p : α × List Bool => true :: (e p.1 ++ p.2)) (fun l : List Bool => l) Prod.snd _ hK
  have hcode : ∀ p : (α × List α) × List Bool,
      true :: (e p.1.1 ++ (encodeList e p.1.2 ++ p.2)) = encodeList e (p.1.1 :: p.1.2) ++ p.2 :=
    fun p => by rw [encodeList_cons, List.cons_append, List.append_assoc]
  simpa only [Function.comp_def, hcode] using hp

/-- Start-setting form of skipping the head element of a non-empty `encodeList`; drafted by Neon,
checked by Moin. Reuses `runsFrom_skipTagged` and `runsFrom_pullback`. -/
theorem runsFrom_skipListCons {α : Type} {σ : StartSetting} (e : α → List Bool)
    (hskip : RunsFrom σ (fun p : α × List Bool => e p.1 ++ p.2) (fun l : List Bool => l) Prod.snd) :
    ∃ K M : ℕ, RunsFrom (StartSetting.comp ⟨1, 0⟩ σ K M)
      (fun p : (α × List α) × List Bool => encodeList e (p.1.1 :: p.1.2) ++ p.2)
      (fun l : List Bool => l)
      (fun p => encodeList e p.1.2 ++ p.2) := by
  obtain ⟨K, M, hKM⟩ := runsFrom_skipTagged e (fun _ => true) hskip
  refine ⟨K, M, ?_⟩
  have hp := runsFrom_pullback
    (fun p : (α × List α) × List Bool => (p.1.1, encodeList e p.1.2 ++ p.2))
    (fun p : α × List Bool => true :: (e p.1 ++ p.2)) (fun l : List Bool => l) Prod.snd hKM
  have hcode : ∀ p : (α × List α) × List Bool,
      true :: (e p.1.1 ++ (encodeList e p.1.2 ++ p.2)) = encodeList e (p.1.1 :: p.1.2) ++ p.2 :=
    fun p => by rw [encodeList_cons, List.cons_append, List.append_assoc]
  simpa only [Function.comp_def, hcode] using hp

/-! ### N5b: skip an entire `encodeList` block given a self-delimiting element skipper -/

section SkipList

variable (c : TM2ComputableAux Bool Bool)

/-- Lift `c`'s statements onto the list-skipping machine; `halt` jumps to phase A (`copyAL`) to
pour `c`'s output back onto `c`'s input stack (adapted from `liftL` in `VETM.lean`). -/
def liftSL : TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ → TM2.Stmt (LΓ c) (LΛ c) (Lσ c)
  | .push k f q => .push (.inl k) (fun s => f s.1) (liftSL q)
  | .peek k f q => .peek (.inl k) (fun s o => (f s.1 o, s.2)) (liftSL q)
  | .pop k f q => .pop (.inl k) (fun s o => (f s.1 o, s.2)) (liftSL q)
  | .load f q => .load (fun s => (f s.1, s.2)) (liftSL q)
  | .branch p q₁ q₂ => .branch (fun s => p s.1) (liftSL q₁) (liftSL q₂)
  | .goto f => .goto (fun s => .inl (f s.1))
  | .halt => .goto (fun _ => .inr (some false))

/-- List-tag check: pop the first input bit; `true` runs the element skipper `c`, `false` halts. -/
def checkSL : TM2.Stmt (LΓ c) (LΛ c) (Lσ c) :=
  .pop (.inl c.tm.k₀) (fun s o => (s.1, o.map c.inputAlphabet))
    (.branch (fun s => s.2.getD false)
      (.load (fun s => (s.1, none)) (.goto fun _ => .inl c.tm.main))
      (.load (fun s => (s.1, none)) .halt))

/-- Pour the aux stack onto `c`'s input stack (reversing again, encoding), then return to the
list-tag check (adapted from `copyBL` in `VETM.lean`). -/
def copyBSL : TM2.Stmt (LΓ c) (LΛ c) (Lσ c) :=
  .pop (.inr ()) (fun s o => (s.1, o))
    (.branch (fun s => s.2.isSome)
      (.push (.inl c.tm.k₀) (fun s => c.inputAlphabet.symm (s.2.getD false))
        (.load (fun s => (s.1, none)) (.goto fun _ => .inr (some true))))
      (.goto fun _ => .inr none))

def progSL : LΛ c → TM2.Stmt (LΓ c) (LΛ c) (Lσ c)
  | .inl l => liftSL c (c.tm.m l)
  | .inr none => checkSL c
  | .inr (some false) => copyAL c
  | .inr (some true) => copyBSL c

/-- The list-skipping machine built from an element-skipping machine `c`: pop `true`, run `c`,
pour output back to input, repeat until `false` halts (adapted from `loopTM` in `VETM.lean`). -/
def skipListTM : FinTM2 where
  K := LK c
  k₀ := .inl c.tm.k₀
  k₁ := .inl c.tm.k₀
  Γ := LΓ c
  Λ := LΛ c
  main := .inr none
  σ := Lσ c
  initialState := (c.tm.initialState, none)
  Γk₀Fin := c.tm.Γk₀Fin
  m := progSL c

variable {c}

def liftCfgSL (x : List Bool) (d : c.tm.Cfg) : (skipListTM c).Cfg :=
  ⟨match d.l with
    | some l => some (.inl l)
    | none => some (.inr (some false)), (d.var, none), mkL c d.stk x⟩

/-- Lifting `c`'s statement commutes with `TM2.stepAux` on `skipListTM`; drafted by Neon, checked
by Moin. Reuses `stepAux_liftL` pattern and `updL1` from `VETM.lean` (vETM toolkit). -/
theorem stepAux_liftSL (x : List Bool) (q : TM2.Stmt c.tm.Γ c.tm.Λ c.tm.σ) :
    ∀ (v : c.tm.σ) (S : ∀ k, List (c.tm.Γ k)),
      TM2.stepAux (liftSL c q) (v, none) (mkL c S x) = liftCfgSL x (TM2.stepAux q v S) := by
  induction q with
  | push k f q ih =>
    intro v S
    exact (congrArg (TM2.stepAux (liftSL c q) (v, none)) (updL1 S x k _)).trans (ih _ _)
  | peek k f q ih => intro v S; exact ih _ _
  | pop k f q ih =>
    intro v S
    exact (congrArg (TM2.stepAux (liftSL c q) (f v (S k).head?, none))
      (updL1 S x k _)).trans (ih _ _)
  | load f q ih => intro v S; simp only [liftSL, TM2.stepAux]; exact ih _ _
  | branch p q₁ q₂ ih₁ ih₂ =>
    intro v S
    simp only [liftSL, TM2.stepAux]
    cases p v
    · exact ih₂ _ _
    · exact ih₁ _ _
  | goto f => intro v S; rfl
  | halt => intro v S; rfl

/-- Single-step simulation of `c` inside `skipListTM`; drafted by Neon, checked by Moin. Reuses
`simL` pattern from `VETM.lean` (vETM toolkit). -/
theorem simSL (x : List Bool) (d d' : c.tm.Cfg) (h : c.tm.step d = some d') :
    (skipListTM c).step (liftCfgSL x d) = some (liftCfgSL x d') := by
  obtain ⟨l, v, S⟩ := d
  cases l with
  | none => cases h
  | some l =>
    change some (TM2.stepAux (c.tm.m l) v S) = some d' at h
    cases h
    exact congrArg some (stepAux_liftSL x _ v S)

/-- Phase A of `skipListTM` pours `c`'s output stack onto the aux stack in `xs.length + 1` steps;
drafted by Neon, checked by Moin. Reuses `phaseAL` pattern and `copyAL` from `VETM.lean`
(vETM toolkit). -/
theorem phaseASL (i : c.tm.σ) (S : ∀ k, List (c.tm.Γ k)) (xs : List (c.tm.Γ c.tm.k₁)) :
    ∀ acc : List Bool,
    (flip bind (skipListTM c).step)^[xs.length + 1]
      (some ⟨some (.inr (some false)), (i, none), mkL c (Function.update S c.tm.k₁ xs) acc⟩) =
      some ⟨some (.inr (some true)), (i, none),
        mkL c (Function.update S c.tm.k₁ []) ((xs.map c.outputAlphabet).reverseAux acc)⟩ := by
  induction xs with
  | nil =>
    intro acc
    change some (TM2.stepAux (copyAL c) _ _) = _
    simp [copyAL, TM2.stepAux, mkL, updL1]; rfl
  | cons x xs ih =>
    intro acc
    rw [List.length_cons, Function.iterate_succ_apply]
    have hs : flip bind (skipListTM c).step (some ⟨some (.inr (some false)), (i, none),
        mkL c (Function.update S c.tm.k₁ (x :: xs)) acc⟩) =
        some ⟨some (.inr (some false)), (i, none),
          mkL c (Function.update S c.tm.k₁ xs) (c.outputAlphabet x :: acc)⟩ := by
      change some (TM2.stepAux (copyAL c) _ _) = _
      simp [copyAL, TM2.stepAux, mkL, updL1, updL2]; rfl
    rw [hs, ih]
    rfl

/-- Phase B of `skipListTM` pours the aux stack back onto `c`'s input stack and returns to the
list-tag check in `zs.length + 1` steps; drafted by Neon, checked by Moin. Reuses `phaseBL`
pattern from `VETM.lean` (vETM toolkit). -/
theorem phaseBSL (i : c.tm.σ) (S : ∀ k, List (c.tm.Γ k)) (zs : List Bool) :
    ∀ ys : List (c.tm.Γ c.tm.k₀),
    (flip bind (skipListTM c).step)^[zs.length + 1]
      (some ⟨some (.inr (some true)), (i, none), mkL c (Function.update S c.tm.k₀ ys) zs⟩) =
      some ⟨some (.inr none), (i, none),
        mkL c (Function.update S c.tm.k₀ ((zs.map c.inputAlphabet.symm).reverseAux ys)) []⟩ := by
  induction zs with
  | nil =>
    intro ys
    change some (TM2.stepAux (copyBSL c) _ _) = _
    simp [copyBSL, TM2.stepAux, mkL, updL2]; rfl
  | cons z zs ih =>
    intro ys
    rw [List.length_cons, Function.iterate_succ_apply]
    have hs : flip bind (skipListTM c).step (some ⟨some (.inr (some true)), (i, none),
        mkL c (Function.update S c.tm.k₀ ys) (z :: zs)⟩) =
        some ⟨some (.inr (some true)), (i, none),
          mkL c (Function.update S c.tm.k₀ (c.inputAlphabet.symm z :: ys)) zs⟩ := by
      change some (TM2.stepAux (copyBSL c) _ _) = _
      simp [copyBSL, TM2.stepAux, mkL, updL1, updL2]; rfl
    rw [hs, ih]
    rfl

/-- Unfolding `initList (skipListTM c) L` into `mkL` form; drafted by Neon, checked by Moin.
Reuses `initL` pattern from `VETM.lean` (vETM toolkit). -/
theorem initSL (L : List (c.tm.Γ c.tm.k₀)) :
    initList (skipListTM c) L =
      ⟨some (.inr none), (c.tm.initialState, none),
        mkL c (Function.update (fun _ => []) c.tm.k₀ L) []⟩ := by
  show TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext j
  rcases j with j | j
  · by_cases h : j = c.tm.k₀
    · subst h; simp [mkL, skipListTM]; rfl
    · simp [mkL, skipListTM, h]
  · simp [mkL, skipListTM]

/-- Unfolding `haltList (skipListTM c) L` into `mkL` form; drafted by Neon, checked by Moin.
Reuses `haltL'` pattern from `VETM.lean` (vETM toolkit). -/
theorem haltSL (L : List (c.tm.Γ c.tm.k₀)) :
    haltList (skipListTM c) L =
      ⟨none, (c.tm.initialState, none),
        mkL c (Function.update (fun _ => []) c.tm.k₀ L) []⟩ := by
  show TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext j
  rcases j with j | j
  · by_cases h : j = c.tm.k₀
    · subst h; simp [mkL, skipListTM]; rfl
    · simp [mkL, skipListTM, h]
  · simp [mkL, skipListTM]

/-- Step-count recurrence for `skipListTM` over an encoded list `l` with suffix `rest`. -/
def skipListTime {α : Type} (e : α → List Bool) (T : α × List Bool → ℕ) :
    List α × List Bool → ℕ
  | ([], _) => 1
  | (a :: as, rest) =>
      T (a, encodeList e as ++ rest) + 2 * (encodeList e as ++ rest).length + 3 +
        skipListTime e T (as, rest)

/-- Running `skipListTM c` on `encodeList e l ++ rest` halts with `rest` within
`skipListTime e T (l, rest)` steps; drafted by Neon, checked by Moin. Reuses `iter_sim`,
`iter_trans`, `initList_stk`, `haltList_stk` from `VETM.lean` (vETM toolkit). -/
theorem skipListTM_run {α : Type} (e : α → List Bool) (T : α × List Bool → ℕ)
    (hc : ∀ p : α × List Bool, Nonempty (TM2OutputsInTime c.tm
      ((e p.1 ++ p.2).map c.inputAlphabet.invFun)
      (some (p.2.map c.outputAlphabet.invFun)) (T p)))
    (l : List α) (rest : List Bool) :
    ∃ N, N ≤ skipListTime e T (l, rest) ∧
      (flip bind (skipListTM c).step)^[N]
        (some (initList (skipListTM c) ((encodeList e l ++ rest).map c.inputAlphabet.invFun))) =
      some (haltList (skipListTM c) (rest.map c.inputAlphabet.invFun)) := by
  induction l with
  | nil =>
    refine ⟨1, by simp [skipListTime], ?_⟩
    rw [Function.iterate_one]
    have hI := initSL (c := c) ((encodeList e [] ++ rest).map c.inputAlphabet.invFun)
    have hF := haltSL (c := c) (rest.map c.inputAlphabet.invFun)
    refine (congrArg (fun x => flip bind (skipListTM c).step (some x)) hI).trans ?_
    refine Eq.trans ?_ (congrArg some hF.symm)
    rw [encodeList_nil, List.singleton_append, List.map_cons]
    change some (TM2.stepAux (checkSL c) _ _) = _
    simp only [checkSL, TM2.stepAux, updL1, mkL, Function.update_self, List.head?_cons,
      Option.map_some, Equiv.invFun_as_coe, Equiv.apply_symm_apply, Option.getD_some,
      Bool.cond_false, List.tail_cons, Function.update_idem]
    rfl
  | cons a as ih =>
    set tailBits : List Bool := encodeList e as ++ rest
    have hcode : encodeList e (a :: as) ++ rest = true :: (e a ++ tailBits) := by
      rw [encodeList_cons, List.cons_append, List.append_assoc]
    obtain ⟨⟨⟨n, en⟩, bn⟩⟩ := hc (a, tailBits)
    change n ≤ T (a, tailBits) at bn
    -- 1. pop leading `true` and enter `c.tm.main`
    have s1 : (flip bind (skipListTM c).step)^[1]
        (some (initList (skipListTM c) ((encodeList e (a :: as) ++ rest).map c.inputAlphabet.invFun))) =
        some (liftCfgSL [] (initList c.tm ((e a ++ tailBits).map c.inputAlphabet.invFun))) := by
      rw [Function.iterate_one]
      have hI := initSL (c := c) ((encodeList e (a :: as) ++ rest).map c.inputAlphabet.invFun)
      refine (congrArg (fun x => flip bind (skipListTM c).step (some x)) hI).trans ?_
      rw [hcode, List.map_cons]
      change some (TM2.stepAux (checkSL c) _ _) = _
      simp only [checkSL, TM2.stepAux, updL1, mkL, Function.update_self, List.head?_cons,
        Option.map_some, Equiv.invFun_as_coe, Equiv.apply_symm_apply, Option.getD_some,
        Bool.cond_true, List.tail_cons, Function.update_idem]
      unfold liftCfgSL
      rw [initList_stk]
      rfl
    -- 2. simulate `c` for `n` steps
    have s2 := iter_sim _ _ _ (simSL []) n _ _ en
    have hH : liftCfgSL [] (haltList c.tm (tailBits.map c.outputAlphabet.invFun)) =
        ⟨some (.inr (some false)), (c.tm.initialState, none),
          mkL c (Function.update (fun _ => []) c.tm.k₁ (tailBits.map c.outputAlphabet.invFun)) []⟩ := by
      unfold liftCfgSL; rw [haltList_stk]; rfl
    rw [hH] at s2
    -- 3. pour `c.tm.k₁` onto aux stack
    have s3 := phaseASL c.tm.initialState (fun _ => []) (tailBits.map c.outputAlphabet.invFun) []
    have hB : ((tailBits.map c.outputAlphabet.invFun).map c.outputAlphabet).reverseAux [] =
        tailBits.reverse := by
      simp [List.reverseAux_eq, List.map_map, Function.comp_def, Equiv.invFun_as_coe]
    rw [hB] at s3
    have e1 : Function.update (fun j => ([] : List (c.tm.Γ j))) c.tm.k₁ [] =
        Function.update (fun j => ([] : List (c.tm.Γ j))) c.tm.k₀ [] := by
      funext j; simp
    rw [e1] at s3
    -- 4. pour aux stack back onto `c.tm.k₀` and jump to `checkSL`
    have s4 := phaseBSL c.tm.initialState (fun _ => []) tailBits.reverse []
    have hB2 : (tailBits.reverse.map c.inputAlphabet.symm).reverseAux [] =
        tailBits.map c.inputAlphabet.invFun := by
      simp [List.reverseAux_eq, List.map_reverse, Equiv.invFun_as_coe]
    rw [hB2, ← initSL] at s4
    -- 5. glue with IH on `as`
    obtain ⟨N₂, hN₂, s5⟩ := ih
    refine ⟨_, ?_,
      iter_trans _ (iter_trans _ (iter_trans _ (iter_trans _ s1 s2) s3) s4) s5⟩
    simp only [skipListTime, List.length_reverse, List.length_map, tailBits] at bn ⊢
    omega

end SkipList

/-- Skipping an entire self-delimiting list `encodeList e l` from `encodeList e l ++ rest` is
computed within `skipListTime e T (l, rest)` steps whenever elements of code `e` can be skipped
within `T`; drafted by Neon, checked by Moin. Reuses `loopTM` lifting and `ComputableWithin`
from `VETM.lean` (vETM toolkit). -/
theorem computableWithin_skipList {α : Type} (e : α → List Bool) (T : α × List Bool → ℕ)
    (hskip : ComputableWithin (fun p : α × List Bool => e p.1 ++ p.2) (fun l : List Bool => l)
      Prod.snd T) :
    ComputableWithin (fun p : List α × List Bool => encodeList e p.1 ++ p.2)
      (fun l : List Bool => l) Prod.snd (skipListTime e T) := by
  obtain ⟨c, hc⟩ := hskip
  refine ⟨⟨skipListTM c, c.inputAlphabet, c.inputAlphabet⟩, fun ⟨l, rest⟩ => ?_⟩
  obtain ⟨N, hN, hrun⟩ := skipListTM_run e T hc l rest
  exact ⟨⟨⟨N, hrun⟩, hN⟩⟩

/-- Start setting for skipping a whole `encodeList` given an element skipper running from `σ`. -/
def StartSetting.skipList (σ : StartSetting) : StartSetting :=
  ⟨σ.c + 3, max σ.k 1 + 1⟩

/-- Auxiliary polynomial bound on `skipListTime` when the element skipper runs from start setting
`σ`; drafted by Neon, checked by Moin. Reuses `StartSetting` from `VETM.lean` (vETM toolkit;
start-setting packaging first author StevenHrovat, DMP). -/
theorem skipListTime_le {α : Type} (e : α → List Bool) (σ : StartSetting)
    (l : List α) (rest : List Bool) (M : ℕ) (hM : (encodeList e l ++ rest).length ≤ M) :
    skipListTime e (fun p => σ.bound (e p.1 ++ p.2).length) (l, rest) ≤
      l.length * ((σ.c + 3) * (M + 1) ^ max σ.k 1) + 1 := by
  induction l with
  | nil => simp [skipListTime]
  | cons a as ih =>
    have hlen : (encodeList e (a :: as) ++ rest).length =
        1 + (e a).length + (encodeList e as ++ rest).length := by
      rw [encodeList_cons]
      simp only [List.cons_append, List.length_cons, List.append_assoc, List.length_append]
      omega
    have htail : (encodeList e as ++ rest).length ≤ M := by omega
    have helem : (e a ++ (encodeList e as ++ rest)).length ≤ M := by
      rw [List.length_append]; omega
    have ih' := ih htail
    have hM1 : 1 ≤ M + 1 := Nat.succ_pos M
    have hpow1 : (M + 1) ^ σ.k ≤ (M + 1) ^ max σ.k 1 :=
      Nat.pow_le_pow_right hM1 (le_max_left _ _)
    have hpow2 : M + 1 ≤ (M + 1) ^ max σ.k 1 := by
      calc M + 1 = (M + 1) ^ 1 := (pow_one _).symm
        _ ≤ (M + 1) ^ max σ.k 1 := Nat.pow_le_pow_right hM1 (le_max_right _ _)
    have hstep : σ.bound (e a ++ (encodeList e as ++ rest)).length ≤ σ.c * (M + 1) ^ max σ.k 1 := by
      unfold StartSetting.bound
      calc σ.c * ((e a ++ (encodeList e as ++ rest)).length + 1) ^ σ.k
          ≤ σ.c * (M + 1) ^ σ.k :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        _ ≤ σ.c * (M + 1) ^ max σ.k 1 := Nat.mul_le_mul_left _ hpow1
    have hcopy : 2 * (encodeList e as ++ rest).length + 3 ≤ 3 * (M + 1) ^ max σ.k 1 := by
      nlinarith
    simp only [skipListTime, List.length_cons]
    nlinarith

/-- Skipping an entire self-delimiting list runs from the explicit start setting
`σ.skipList = ⟨σ.c + 3, max σ.k 1 + 1⟩` whenever elements can be skipped from `σ`; drafted by
Neon, checked by Moin. Reuses `RunsFrom` and `computableWithin_mono` from `VETM.lean`
(vETM toolkit; start-setting packaging first author StevenHrovat, DMP). -/
theorem runsFrom_skipList {α : Type} {σ : StartSetting} (e : α → List Bool)
    (hskip : RunsFrom σ (fun p : α × List Bool => e p.1 ++ p.2) (fun l : List Bool => l) Prod.snd) :
    RunsFrom σ.skipList (fun p : List α × List Bool => encodeList e p.1 ++ p.2)
      (fun l : List Bool => l) Prod.snd := by
  refine computableWithin_mono _ _ _ _ _ (fun ⟨l, rest⟩ => ?_) (computableWithin_skipList e _ hskip)
  set M := (encodeList e l ++ rest).length
  have h1 := skipListTime_le e σ l rest M (le_refl M)
  have hlen : l.length + 1 ≤ M := by
    have := encodeList_length_ge e l
    simp only [M, List.length_append]
    omega
  have hpos : 1 ≤ (σ.c + 3) * (M + 1) ^ max σ.k 1 :=
    Nat.mul_pos (by omega) (Nat.pow_pos (Nat.succ_pos M))
  have h2 : l.length * ((σ.c + 3) * (M + 1) ^ max σ.k 1) + 1 ≤
      (l.length + 1) * ((σ.c + 3) * (M + 1) ^ max σ.k 1) := by
    nlinarith
  have h3 : (l.length + 1) * ((σ.c + 3) * (M + 1) ^ max σ.k 1) ≤
      (M + 1) * ((σ.c + 3) * (M + 1) ^ max σ.k 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have h4 : (M + 1) * ((σ.c + 3) * (M + 1) ^ max σ.k 1) = σ.skipList.bound M := by
    simp only [StartSetting.skipList, StartSetting.bound, pow_succ]
    ring
  dsimp only
  omega

/-- Skipping an entire self-delimiting list of natural numbers (`encodeList encodeNat`) runs from
the quadratic start setting `⟨4, 2⟩`; drafted by Neon, checked by Moin. Reuses `runsFrom_skipList`
and `runsFrom_skipNat`. -/
theorem runsFrom_skipNatList :
    RunsFrom ⟨4, 2⟩ (fun p : List ℕ × List Bool => encodeList encodeNat p.1 ++ p.2)
      (fun l : List Bool => l) Prod.snd :=
  runsFrom_skipList encodeNat runsFrom_skipNat

end VETM

#print axioms VETM.computableWithin_pullback
#print axioms VETM.runsFrom_pullback
#print axioms VETM.flatMap_pair_length
#print axioms VETM.encodeNat_length
#print axioms VETM.encodeList_nil
#print axioms VETM.encodeList_cons
#print axioms VETM.encodeList_length_ge
#print axioms VETM.list_map_id
#print axioms VETM.unit_update_eq
#print axioms VETM.computableWithin_tail
#print axioms VETM.runsFrom_tail
#print axioms VETM.computableWithin_cons
#print axioms VETM.runsFrom_cons
#print axioms VETM.stepAux_popStmt
#print axioms VETM.computableWithin_drop
#print axioms VETM.runsFrom_drop
#print axioms VETM.skipNatTM_run
#print axioms VETM.computableWithin_skipNat
#print axioms VETM.computableWithin_skipNat_len
#print axioms VETM.runsFrom_skipNat
#print axioms VETM.computableWithin_skipTagged
#print axioms VETM.runsFrom_skipTagged
#print axioms VETM.computableWithin_skipInt
#print axioms VETM.runsFrom_skipInt
#print axioms VETM.computableWithin_skipListElem
#print axioms VETM.computableWithin_skipListCons
#print axioms VETM.runsFrom_skipListCons
#print axioms VETM.stepAux_liftSL
#print axioms VETM.simSL
#print axioms VETM.phaseASL
#print axioms VETM.phaseBSL
#print axioms VETM.initSL
#print axioms VETM.haltSL
#print axioms VETM.skipListTM_run
#print axioms VETM.computableWithin_skipList
#print axioms VETM.skipListTime_le
#print axioms VETM.runsFrom_skipList
#print axioms VETM.runsFrom_skipNatList
