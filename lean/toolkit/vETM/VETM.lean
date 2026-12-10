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

end VETM

#print axioms VETM.computableWithin_comp
#print axioms VETM.decidableWithin_comp
#print axioms VETM.computableWithin_mono
#print axioms VETM.decidableWithin_mono
#print axioms VETM.computableWithin_congr
#print axioms VETM.computableWithin_id
