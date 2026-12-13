import Mathlib

/-!
# VETM.CompAlpha: poly-time machines compose over ANY finite alphabets (outer and hand-over)

Built in council session hunt/2026-12-13-0708 (run-0710, Entropy executor, no worker ask).
Created with AI assistance.

Need (Steven 22:46: "deliver the tools that are needed not just those thought are needed"):
gap Q-vetm-006 (docs/HOWTO-VETM.md item 6). The pnp/2026-12-13-0543 finding names "a general
lemma that changes the OUTER alphabet (e.g. `Bool` to the `Bool ⊕ Bool` of `encodePair`) does not
exist, each such machine (TruncPair, BlocksTM) carries its own"; the hunt/2026-12-13-0606 entry
(ParseNatKeep.lean) says "a next stage still has to be composed by hand", because
`computableInPolyTime_comp` in vETM/VETM.lean is stated for `List Bool` codes only (its section
docstring: "`NP`'s verifier uses the `Bool ⊕ Bool` alphabet of `encodePair` and is not covered").

English first: if one poly-time machine turns codes over an alphabet `Γa` into codes over `Γm`,
and a second turns codes over `Γm` into codes over `Γc`, then one poly-time machine turns the
first code straight into the last (`computableInPolyTime_comp_alpha`); `Γa`, `Γc` are any types,
`Γm` finite and inhabited (`Bool`, `Bool ⊕ Bool`, ...). The machine is the council's `compTM` of
vETM/VETM.lean (run `c₁`, pour its output through an aux stack over `Γm`, run `c₂`), copied and
re-typed: the proofs never used that the alphabets were `Bool`, only the hand-over's default
letter, now `default : Γm`. Second brick: an outer alphabet may be renamed along any equivalence
(`computableInPolyTime_map_input`, `computableInPolyTime_map_output`). Worked chain:
`parseNatKeep_then_truncPair` composes the two existing bricks (Bool → Bool ⊕ Bool → Bool ⊕ Bool)
with no hand-built machine.

What this does and does not close: composition across alphabets and renaming by an equivalence.
It does NOT cover a letter map that is not a bijection (e.g. `Sum.inl : Bool → Bool ⊕ Bool` on one
side); such a change still needs a machine (as ParseNatKeep/TruncPair do). It is NOT the
sub-machine-on-the-head-of-a-stack combinator of O-ETM-4. Break attempt: `rename_needs_injective`
(a non-injective re-lettering merges the codes of `true` and `false`); the middle code must be the
same function `eb` on both sides (the statement's shape).

`ComputableInPolyTime` is the hub's definition (PEqualNP.Library, body byte for byte as in
vETM/VETM.lean, pnp closure 6b010a357760), in a local namespace so the file compiles against
Mathlib alone; `encodePair`/`encodeNat` as in vETM/ParseNatKeep.lean. The `WithinA` helper is
the council's, not a hub definition. DMP gloss [S]: O-ETM-1, time-bounded machines that chain with
step counts adding.
-/

namespace VETM.Alpha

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

section Comp

variable {Γa Γm Γc : Type} [Fintype Γm] [Inhabited Γm]
variable (c₁ : TM2ComputableAux Γa Γm) (c₂ : TM2ComputableAux Γm Γc)

abbrev CK := c₁.tm.K ⊕ (c₂.tm.K ⊕ Unit)

@[reducible] def CΓ : CK c₁ c₂ → Type
  | .inl k => c₁.tm.Γ k
  | .inr (.inl k) => c₂.tm.Γ k
  | .inr (.inr _) => Γm

abbrev CΛ := c₁.tm.Λ ⊕ (c₂.tm.Λ ⊕ Bool)
abbrev Cσ := c₁.tm.σ × c₂.tm.σ × Option Γm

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

/-- phase A: pour `c₁`'s output stack onto the aux stack (reversing, decoding to `Γm`). -/
def copyA : TM2.Stmt (CΓ c₁ c₂) (CΛ c₁ c₂) (Cσ c₁ c₂) :=
  .pop (.inl c₁.tm.k₁) (fun s o => (s.1, s.2.1, o.map c₁.outputAlphabet))
    (.branch (fun s => s.2.2.isSome)
      (.push (.inr (.inr ())) (fun s => s.2.2.getD default)
        (.load (fun s => (s.1, s.2.1, none)) (.goto fun _ => .inr (.inr false))))
      (.goto fun _ => .inr (.inr true)))

/-- phase B: pour the aux stack onto `c₂`'s input stack (reversing again, encoding), then start `c₂`. -/
def copyB : TM2.Stmt (CΓ c₁ c₂) (CΛ c₁ c₂) (Cσ c₁ c₂) :=
  .pop (.inr (.inr ())) (fun s o => (s.1, s.2.1, o))
    (.branch (fun s => s.2.2.isSome)
      (.push (.inr (.inl c₂.tm.k₀)) (fun s => c₂.inputAlphabet.symm (s.2.2.getD default))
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

def mkStk (S₁ : ∀ k, List (c₁.tm.Γ k)) (S₂ : ∀ k, List (c₂.tm.Γ k)) (x : List Γm) :
    ∀ k : CK c₁ c₂, List (CΓ c₁ c₂ k)
  | .inl k => S₁ k
  | .inr (.inl k) => S₂ k
  | .inr (.inr _) => x

variable {c₁ c₂}

theorem upd1 [DecidableEq (CK c₁ c₂)] (S₁ : ∀ k, List (c₁.tm.Γ k)) (S₂ : ∀ k, List (c₂.tm.Γ k))
    (x : List Γm) (k : c₁.tm.K) (v : List (c₁.tm.Γ k)) :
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
    (x : List Γm) (k : c₂.tm.K) (v : List (c₂.tm.Γ k)) :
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
    (x : List Γm) (u : Unit) (v : List Γm) :
    Function.update (mkStk c₁ c₂ S₁ S₂ x) (.inr (.inr u)) v = mkStk c₁ c₂ S₁ S₂ v := by
  funext j
  rcases j with j | j | j
  · exact Function.update_of_ne Sum.inl_ne_inr _ _
  · exact Function.update_of_ne (fun e => Sum.inl_ne_inr (Sum.inr_injective e)) _ _
  · cases j; cases u; exact Function.update_self _ _ _

/-! #### simulation of `c₁` -/

def liftCfg₁ (r : c₂.tm.σ × Option Γm) (S₂ : ∀ k, List (c₂.tm.Γ k)) (x : List Γm)
    (c : c₁.tm.Cfg) : (compTM c₁ c₂).Cfg :=
  ⟨match c.l with
    | some l => some (.inl l)
    | none => some (.inr (.inr false)), (c.var, r), mkStk c₁ c₂ c.stk S₂ x⟩

theorem stepAux_lift₁ (r : c₂.tm.σ × Option Γm) (S₂ : ∀ k, List (c₂.tm.Γ k)) (x : List Γm)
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

theorem sim₁ (r : c₂.tm.σ × Option Γm) (S₂ : ∀ k, List (c₂.tm.Γ k)) (x : List Γm)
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

def liftCfg₂ (v₁ : c₁.tm.σ) (o : Option Γm) (S₁ : ∀ k, List (c₁.tm.Γ k)) (x : List Γm)
    (c : c₂.tm.Cfg) : (compTM c₁ c₂).Cfg :=
  ⟨c.l.map (fun l => .inr (.inl l)), (v₁, c.var, o), mkStk c₁ c₂ S₁ c.stk x⟩

theorem stepAux_lift₂ (v₁ : c₁.tm.σ) (o : Option Γm) (S₁ : ∀ k, List (c₁.tm.Γ k)) (x : List Γm)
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

theorem sim₂ (v₁ : c₁.tm.σ) (o : Option Γm) (S₁ : ∀ k, List (c₁.tm.Γ k)) (x : List Γm)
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
    (S₂ : ∀ k, List (c₂.tm.Γ k)) (xs : List (c₁.tm.Γ c₁.tm.k₁)) : ∀ acc : List Γm,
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
    (S₂ : ∀ k, List (c₂.tm.Γ k)) (zs : List Γm) : ∀ ys : List (c₂.tm.Γ c₂.tm.k₀),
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

theorem comp_run (L0 : List (c₁.tm.Γ c₁.tm.k₀)) (B : List Γm) (Lo : List (c₂.tm.Γ c₂.tm.k₁))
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

/-- **Composition across alphabets, budget form.** The step counts add, plus the hand-over. -/
theorem withinA_comp {α β γ αΓ βΓ γΓ : Type} [Fintype βΓ] [Inhabited βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) (ec : γ → List γΓ) (g : α → β) (h : β → γ)
    (T₁ : α → ℕ) (T₂ : β → ℕ) (h₁ : WithinA ea eb g T₁) (h₂ : WithinA eb ec h T₂) :
    ∃ K : ℕ, WithinA ea ec (h ∘ g) (fun a => K * (T₁ a + T₂ (g a) + (ea a).length + 1)) := by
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

/-- **Poly-time machines compose across alphabets.** A poly-time machine from `Γa`-codes to
`Γm`-codes followed by one from `Γm`-codes to `Γc`-codes is a poly-time machine for `h ∘ g`
(hub `ComputableInPolyTime` on both sides; `Γm` finite and inhabited). -/
theorem computableInPolyTime_comp_alpha {α β γ αΓ βΓ γΓ : Type} [Fintype βΓ] [Inhabited βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) (ec : γ → List γΓ) (g : α → β) (h : β → γ)
    (h₁ : ComputableInPolyTime ea eb g) (h₂ : ComputableInPolyTime eb ec h) :
    ComputableInPolyTime ea ec (h ∘ g) := by
  obtain ⟨C, K', hC⟩ := computableInPolyTime_out_len_alpha ea eb g h₁
  obtain ⟨p₁, hp₁⟩ := (computableInPolyTime_iff_alpha ea eb g).1 h₁
  obtain ⟨p₂, hp₂⟩ := (computableInPolyTime_iff_alpha eb ec h).1 h₂
  obtain ⟨c₂, k₂, hc₂⟩ := poly_eval_le p₂
  obtain ⟨K, hK⟩ := withinA_comp ea eb ec g h _ _ hp₁ hp₂
  refine (computableInPolyTime_iff_alpha ea ec (h ∘ g)).2
    ⟨Polynomial.C K * (p₁ + Polynomial.C c₂ *
        (Polynomial.C (C + 1) * (Polynomial.X + 1) ^ K') ^ k₂ + Polynomial.X + 1),
      withinA_mono ea ec (h ∘ g) _ _ (fun a => ?_) hK⟩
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

/-- The `Bool` case is vETM/VETM.lean's `computableInPolyTime_comp` (same statement). -/
theorem computableInPolyTime_comp_bool {α β γ : Type} (ea : α → List Bool) (eb : β → List Bool)
    (ec : γ → List Bool) (g : α → β) (h : β → γ) (h₁ : ComputableInPolyTime ea eb g)
    (h₂ : ComputableInPolyTime eb ec h) : ComputableInPolyTime ea ec (h ∘ g) :=
  computableInPolyTime_comp_alpha ea eb ec g h h₁ h₂

/-! ### Renaming an outer alphabet along an equivalence -/

/-- **Output renaming.** Re-letter the output code along an equivalence `e : βΓ ≃ βΓ'`. -/
theorem computableInPolyTime_map_output {α β αΓ βΓ βΓ' : Type} (ea : α → List αΓ)
    (eb : β → List βΓ) (g : α → β) (e : βΓ ≃ βΓ') (h : ComputableInPolyTime ea eb g) :
    ComputableInPolyTime ea (fun b => (eb b).map e) g := by
  obtain ⟨c⟩ := h
  refine ⟨{ tm := c.tm, inputAlphabet := c.inputAlphabet,
            outputAlphabet := c.outputAlphabet.trans e, time := c.time,
            outputsFun := fun a => ?_ }⟩
  have hm : ((eb (g a)).map e).map (c.outputAlphabet.trans e).invFun =
      (eb (g a)).map c.outputAlphabet.invFun := by
    rw [List.map_map]; congr 1; funext x; simp [Equiv.trans]
  rw [hm]
  exact c.outputsFun a

/-- **Input renaming.** Re-letter the input code along an equivalence `e : αΓ ≃ αΓ'`; the input
length is unchanged, so the same polynomial works. -/
theorem computableInPolyTime_map_input {α β αΓ αΓ' βΓ : Type} (ea : α → List αΓ)
    (eb : β → List βΓ) (g : α → β) (e : αΓ ≃ αΓ') (h : ComputableInPolyTime ea eb g) :
    ComputableInPolyTime (fun a => (ea a).map e) eb g := by
  obtain ⟨c⟩ := h
  refine ⟨{ tm := c.tm, inputAlphabet := c.inputAlphabet.trans e,
            outputAlphabet := c.outputAlphabet, time := c.time,
            outputsFun := fun a => ?_ }⟩
  have hm : ((ea a).map e).map (c.inputAlphabet.trans e).invFun =
      (ea a).map c.inputAlphabet.invFun := by
    rw [List.map_map]; congr 1; funext x; simp [Equiv.trans]
  rw [hm, List.length_map]
  exact c.outputsFun a

/-- Break attempt: re-lettering along a map that is NOT injective is not a code change at all:
`true` and `false` get the same code, so no equivalence-free version of the renaming bricks can
keep the value. -/
theorem rename_needs_injective :
    (Computability.encodeBool true).map (fun _ => ()) =
      (Computability.encodeBool false).map (fun _ => ()) := by decide

/-! ### Worked chain: ParseNatKeep then TruncPair, composed with no hand-built machine

The two hypotheses are, word for word, the statements proved [Lean]+PASS in
vETM/ParseNatKeep.lean (`computableInPolyTime_parseNatKeep`, `Bool` in, `Bool ⊕ Bool` out) and
vETM/TruncPair.lean (`computableInPolyTime_truncPair`, `Bool ⊕ Bool` both sides); the toolkit files
compile against Mathlib alone and do not import each other, so they enter as hypotheses here. -/

def encodePair (p : List Bool × List Bool) : List (Bool ⊕ Bool) :=
  p.1.map Sum.inl ++ p.2.map Sum.inr

def encodeNat (m : ℕ) : List Bool :=
  (Nat.bits m).flatMap (fun b => [true, b]) ++ [false]

theorem parseNatKeep_then_truncPair
    (hKeep : ComputableInPolyTime (fun p : ℕ × List Bool => encodeNat p.1 ++ p.2) encodePair
      (fun p => (Nat.bits p.1, p.2)))
    (hTrunc : ComputableInPolyTime encodePair encodePair
      (fun p : List Bool × List Bool => (p.1, p.2.take p.1.length))) :
    ComputableInPolyTime (fun p : ℕ × List Bool => encodeNat p.1 ++ p.2) encodePair
      (fun p => (Nat.bits p.1, p.2.take (Nat.bits p.1).length)) :=
  computableInPolyTime_comp_alpha _ encodePair encodePair _ _ hKeep hTrunc

end VETM.Alpha

#print axioms VETM.Alpha.computableInPolyTime_comp_alpha
#print axioms VETM.Alpha.computableInPolyTime_map_output
#print axioms VETM.Alpha.computableInPolyTime_map_input
#print axioms VETM.Alpha.parseNatKeep_then_truncPair
