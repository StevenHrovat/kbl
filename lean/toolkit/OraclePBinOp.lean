import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Computability.Language

/-! Local verbatim copy of `PEqualNP.Library` oracle definitions from `PEqualNP/Defs/Oracle.lean`
so this standalone KBL brick compiles against pinned Mathlib alone via `leancheck`. -/
namespace PEqualNP.Library

structure OracleTM2 where
  tm : Turing.FinTM2
  kq : tm.K
  queryBit : tm.Γ kq → Bool
  ask : tm.Λ
  yes : tm.Λ
  no : tm.Λ

open Classical in
noncomputable def OracleTM2.step (M : OracleTM2) (A : Language Bool)
    (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ) : Option (Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ) :=
  if c.l = some M.ask then
    some
      { l := some (if (c.stk M.kq).reverse.map M.queryBit ∈ A then M.yes else M.no)
        var := c.var
        stk := Function.update c.stk M.kq [] }
  else Turing.TM2.step M.tm.m c

def OracleDecidableInTime {α αΓ : Type} (A : Language Bool) (ea : α → List αΓ) (S : Set α)
    (t : ℕ → ℕ) : Prop :=
  ∃ (f : α → Bool) (M : OracleTM2) (ein : M.tm.Γ M.tm.k₀ ≃ αΓ) (eout : M.tm.Γ M.tm.k₁ ≃ Bool),
    (∀ a, a ∈ S ↔ f a = true) ∧
      ∀ a, Nonempty (StateTransition.EvalsToInTime (M.step A) (Turing.initList M.tm ((ea a).map ein.symm))
        (some (Turing.haltList M.tm ((Computability.encodeBool (f a)).map eout.symm))) (t (ea a).length))

def OracleDecidableInPolyTime {α αΓ : Type} (A : Language Bool) (ea : α → List αΓ)
    (S : Set α) : Prop :=
  ∃ p : Polynomial ℕ, OracleDecidableInTime A ea S (fun n : ℕ => p.eval n)

def OracleP (A : Language Bool) : Set (Language Bool) :=
  {L | OracleDecidableInPolyTime A (fun x : List Bool => x) L}

end PEqualNP.Library
/-!
# OraclePBinOp — General binary Boolean closure of `OracleP A` via sequential `OracleTM2` composition

Row: 2e6a202469ff (L2 t0 r1 30p, owner lead-not-equal, feeds a7f3a6d600e5).
Brick: `OraclePBinOp` (sequential `OracleTM2` combinator with unified `Bool` query stack and query bridge).
Quoted source: hub task 2e6a202469ff statement (`OracleP A` closed under difference `L₁ ⊓ L₂ᶜ`).

## DMP / PDL IM Frame
- COUNT: 1 oracle `A : Language Bool`, 2 languages `L₁ L₂ ∈ OracleP A` witnessed by `OracleTM2` machines
  `M₁, M₂` with polynomial bounds `p₁, p₂`, 1 binary Boolean combinator `op : Bool → Bool → Bool`
  (instantiated to `fun b₁ b₂ => b₁ && !b₂` for `L₁ ⊓ L₂ᶜ`).
- WHY-LINKS:
  1. Combine stacks `CombK K₁ K₂` = `inp | out | buf | q | s1 k | s2 k`, labels `CombΛ Λ₁ Λ₂`, and
     state `Combσ σ₁ σ₂` = `(s1, s2, b1, fromSecond, tmp)`.
  2. Copy `inp = x` into `buf = x.reverse`, then simultaneously into `s1 M₁.tm.k₀` (via `ein₁.symm`)
     and `s2 M₂.tm.k₀` (via `ein₂.symm`) in `2 * |x| + 2` steps.
  3. Simulate `M₁` step-by-step: non-`ask` steps lift 1-for-1 via `liftStmt₁` (replacing `halt` with
     `goto .after1`); an `ask` step reverses `s1 M₁.kq` through `buf` into the unified `Bool` query
     stack `q` (preserving `(stk q).reverse.map id = (stk M₁.kq).reverse.map M₁.queryBit`), invokes
     `M.ask`, and dispatches `yes`/`no` back to `M₁.yes`/`M₁.no` using `fromSecond = false`.
  4. Since each step of `Mᵢ` pushes at most `maxPush Mᵢ.tm` symbols (and `ask` empties `kq`), every
     query stack has length `≤ |x| + nᵢ * maxPush Mᵢ.tm`, so each query bridge takes at most
     `2 * (|x| + nᵢ * maxPush Mᵢ.tm) + 5` steps — giving an explicit polynomial total step bound.
  5. After `M₁` halts, pop its output bit `b₁` into `var.b1`, simulate `M₂` identically, pop `b₂`,
     push `op b₁ b₂` onto `out`, reset `var := initialState`, and halt in exact `Turing.haltList`.
- TICKS: `copyToBuf` + `copyToBoth` + `sim1_run` + `after1` + `sim2_run` + `after2` + `oracleP_binop`.
- BREAK: Without preserving stack bottom-to-top order on `q` (double reversal via `buf`), oracle
  queries would be sent reversed to `A`; without resetting `var := initialState` at `after2`,
  `Turing.haltList` would fail to match.
- GG: SAY (`OracleP A` is closed under every binary Boolean connective), COUNT (1 combined `OracleTM2`,
  explicit polynomial bound), ANSWER (proved for all `A, L₁, L₂`).
-/

namespace OraclePBinOp

open Turing PEqualNP.Library

attribute [local instance] FinTM2.kDecidableEq FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-! ### Helper lemmas for `flip bind f` iteration -/

theorem iter_none {α : Type} (f : α → Option α) (n : ℕ) : (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

theorem iter_trans {α : Type} (f : α → Option α) {n m : ℕ} {a b c : Option α}
    (h₁ : (flip bind f)^[n] a = b) (h₂ : (flip bind f)^[m] b = c) :
    (flip bind f)^[m + n] a = c := by
  rw [Function.iterate_add_apply, h₁, h₂]

theorem iter_one {α : Type} (f : α → Option α) (a : α) :
    (flip bind f)^[1] (some a) = f a := rfl

/-! ### Stack-size accounting for `OracleTM2` -/

def pushes {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushes q + 1
  | .peek _ _ q => pushes q
  | .pop _ _ q => pushes q
  | .load _ q => pushes q
  | .branch _ q₁ q₂ => pushes q₁ + pushes q₂
  | .goto _ => 0
  | .halt => 0

def total {K : Type} [Fintype K] {Γ : K → Type} (S : ∀ k, List (Γ k)) : ℕ :=
  ∑ k, (S k).length

theorem length_le_total {K : Type} [Fintype K] {Γ : K → Type}
    (S : ∀ k, List (Γ k)) (k : K) : (S k).length ≤ total S :=
  Finset.single_le_sum (f := fun j => (S j).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)

theorem total_update {K : Type} [Fintype K] [DecidableEq K] {Γ : K → Type}
    (S : ∀ k, List (Γ k)) (k : K) (v : List (Γ k)) :
    total (Function.update S k v) + (S k).length = total S + v.length := by
  unfold total
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have h : ∑ j ∈ Finset.univ.erase k, (Function.update S k v j).length =
      ∑ j ∈ Finset.univ.erase k, (S j).length :=
    Finset.sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [h, Function.update_self]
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

theorem pushes_le_maxPush (M : FinTM2) (l : M.Λ) : pushes (M.m l) ≤ maxPush M :=
  Finset.single_le_sum (f := fun j => pushes (M.m j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)

theorem total_oracle_step (M : OracleTM2) (A : Language Bool)
    {c c' : M.tm.Cfg} (h : M.step A c = some c') :
    total c'.stk ≤ total c.stk + maxPush M.tm := by
  unfold OracleTM2.step at h
  by_cases hask : c.l = some M.ask
  · rw [if_pos hask] at h
    injection h with hc
    rw [← hc]
    dsimp only
    have h2 := total_update c.stk M.kq []
    simp only [List.length_nil, add_zero] at h2
    omega
  · rw [if_neg hask] at h
    cases c with | mk l v stk =>
    cases l with
    | none => simp [Turing.TM2.step] at h
    | some l =>
      simp only [Turing.TM2.step] at h
      injection h with hc
      rw [← hc]
      dsimp only
      have h1 := total_stepAux (M.tm.m l) v stk
      have h2 := pushes_le_maxPush M.tm l
      omega

theorem total_initList (tm : FinTM2) (s : List (tm.Γ tm.k₀)) :
    total (Turing.initList tm s).stk = s.length := by
  unfold total Turing.initList
  dsimp only
  rw [Finset.sum_eq_single tm.k₀]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Combined machine types -/

inductive CombK (K₁ K₂ : Type) where
  | inp | out | buf | q
  | s1 (k : K₁)
  | s2 (k : K₂)
  deriving DecidableEq

def combKEquiv (K₁ K₂ : Type) : CombK K₁ K₂ ≃ Fin 4 ⊕ K₁ ⊕ K₂ where
  toFun
    | .inp => .inl 0
    | .out => .inl 1
    | .buf => .inl 2
    | .q => .inl 3
    | .s1 k => .inr (.inl k)
    | .s2 k => .inr (.inr k)
  invFun
    | .inl ⟨0, _⟩ => .inp
    | .inl ⟨1, _⟩ => .out
    | .inl ⟨2, _⟩ => .buf
    | .inl ⟨3, _⟩ => .q
    | .inr (.inl k) => .s1 k
    | .inr (.inr k) => .s2 k
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨n, hn⟩ | k | k
    · match n, hn with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl
    · rfl
    · rfl

instance (K₁ K₂ : Type) [Fintype K₁] [Fintype K₂] : Fintype (CombK K₁ K₂) :=
  Fintype.ofEquiv _ (combKEquiv K₁ K₂).symm

inductive CombΛ (Λ₁ Λ₂ : Type) where
  | copyToBuf | copyToBoth
  | run1 (l : Λ₁) | after1
  | run2 (l : Λ₂) | after2
  | q1ToBuf | q1ToQ
  | q2ToBuf | q2ToQ
  | ask | yes | no
  deriving DecidableEq

def combΛEquiv (Λ₁ Λ₂ : Type) : CombΛ Λ₁ Λ₂ ≃ Fin 11 ⊕ Λ₁ ⊕ Λ₂ where
  toFun
    | .copyToBuf => .inl 0
    | .copyToBoth => .inl 1
    | .after1 => .inl 2
    | .after2 => .inl 3
    | .q1ToBuf => .inl 4
    | .q1ToQ => .inl 5
    | .q2ToBuf => .inl 6
    | .q2ToQ => .inl 7
    | .ask => .inl 8
    | .yes => .inl 9
    | .no => .inl 10
    | .run1 l => .inr (.inl l)
    | .run2 l => .inr (.inr l)
  invFun
    | .inl ⟨0, _⟩ => .copyToBuf
    | .inl ⟨1, _⟩ => .copyToBoth
    | .inl ⟨2, _⟩ => .after1
    | .inl ⟨3, _⟩ => .after2
    | .inl ⟨4, _⟩ => .q1ToBuf
    | .inl ⟨5, _⟩ => .q1ToQ
    | .inl ⟨6, _⟩ => .q2ToBuf
    | .inl ⟨7, _⟩ => .q2ToQ
    | .inl ⟨8, _⟩ => .ask
    | .inl ⟨9, _⟩ => .yes
    | .inl ⟨10, _⟩ => .no
    | .inr (.inl l) => .run1 l
    | .inr (.inr l) => .run2 l
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨n, hn⟩ | l | l
    · match n, hn with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl
      | 4, _ => rfl
      | 5, _ => rfl
      | 6, _ => rfl
      | 7, _ => rfl
      | 8, _ => rfl
      | 9, _ => rfl
      | 10, _ => rfl
    · rfl
    · rfl

instance (Λ₁ Λ₂ : Type) [Fintype Λ₁] [Fintype Λ₂] : Fintype (CombΛ Λ₁ Λ₂) :=
  Fintype.ofEquiv _ (combΛEquiv Λ₁ Λ₂).symm

structure Combσ (σ₁ σ₂ : Type) where
  s1 : σ₁
  s2 : σ₂
  b1 : Bool
  fromSecond : Bool
  tmp : Option Bool

def combσEquiv (σ₁ σ₂ : Type) :
    Combσ σ₁ σ₂ ≃ σ₁ × σ₂ × Bool × Bool × Option Bool where
  toFun v := (v.s1, v.s2, v.b1, v.fromSecond, v.tmp)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (σ₁ σ₂ : Type) [Fintype σ₁] [Fintype σ₂] : Fintype (Combσ σ₁ σ₂) :=
  Fintype.ofEquiv _ (combσEquiv σ₁ σ₂).symm

def CombΓ {K₁ K₂ : Type} (Γ₁ : K₁ → Type) (Γ₂ : K₂ → Type) : CombK K₁ K₂ → Type
  | .inp => Bool
  | .out => Bool
  | .buf => Bool
  | .q => Bool
  | .s1 k => Γ₁ k
  | .s2 k => Γ₂ k

def combineStk {K₁ K₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (inp out buf q : List Bool)
    (s1 : ∀ k, List (Γ₁ k)) (s2 : ∀ k, List (Γ₂ k)) :
    ∀ k : CombK K₁ K₂, List (CombΓ Γ₁ Γ₂ k)
  | .inp => inp
  | .out => out
  | .buf => buf
  | .q => q
  | .s1 k => s1 k
  | .s2 k => s2 k

section CombineStkUpdates
variable {K₁ K₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}

@[simp] theorem update_combineStk_inp {inst : DecidableEq (CombK K₁ K₂)}
    (inp out buf q l : List Bool) (s1 : ∀ k, List (Γ₁ k)) (s2 : ∀ k, List (Γ₂ k)) :
    @Function.update _ _ inst (combineStk inp out buf q s1 s2) .inp l =
      combineStk l out buf q s1 s2 := by
  funext k; cases k <;> simp only [Function.update, combineStk] <;>
    first | exact dif_pos rfl | exact dif_neg (by simp)

@[simp] theorem update_combineStk_out {inst : DecidableEq (CombK K₁ K₂)}
    (inp out buf q l : List Bool) (s1 : ∀ k, List (Γ₁ k)) (s2 : ∀ k, List (Γ₂ k)) :
    @Function.update _ _ inst (combineStk inp out buf q s1 s2) .out l =
      combineStk inp l buf q s1 s2 := by
  funext k; cases k <;> simp only [Function.update, combineStk] <;>
    first | exact dif_pos rfl | exact dif_neg (by simp)

@[simp] theorem update_combineStk_buf {inst : DecidableEq (CombK K₁ K₂)}
    (inp out buf q l : List Bool) (s1 : ∀ k, List (Γ₁ k)) (s2 : ∀ k, List (Γ₂ k)) :
    @Function.update _ _ inst (combineStk inp out buf q s1 s2) .buf l =
      combineStk inp out l q s1 s2 := by
  funext k; cases k <;> simp only [Function.update, combineStk] <;>
    first | exact dif_pos rfl | exact dif_neg (by simp)

@[simp] theorem update_combineStk_q {inst : DecidableEq (CombK K₁ K₂)}
    (inp out buf q l : List Bool) (s1 : ∀ k, List (Γ₁ k)) (s2 : ∀ k, List (Γ₂ k)) :
    @Function.update _ _ inst (combineStk inp out buf q s1 s2) .q l =
      combineStk inp out buf l s1 s2 := by
  funext k; cases k <;> simp only [Function.update, combineStk] <;>
    first | exact dif_pos rfl | exact dif_neg (by simp)

@[simp] theorem update_combineStk_s1 {inst : DecidableEq (CombK K₁ K₂)} [DecidableEq K₁]
    (inp out buf q : List Bool)
    (s1 : ∀ k, List (Γ₁ k)) (s2 : ∀ k, List (Γ₂ k)) (k₀ : K₁) (l : List (Γ₁ k₀)) :
    @Function.update _ _ inst (combineStk inp out buf q s1 s2) (.s1 k₀) l =
      combineStk inp out buf q (Function.update s1 k₀ l) s2 := by
  funext k
  cases k with
  | s1 k =>
    by_cases h : k = k₀
    · subst h; simp only [Function.update, combineStk]
      exact (dif_pos rfl).trans (eq_of_heq (by rfl))
    · simp only [Function.update, combineStk, dif_neg h]
      exact dif_neg (by intro heq; cases heq; exact h rfl)
  | _ => simp only [Function.update, combineStk]; exact dif_neg (by simp)

@[simp] theorem update_combineStk_s2 {inst : DecidableEq (CombK K₁ K₂)} [DecidableEq K₂]
    (inp out buf q : List Bool)
    (s1 : ∀ k, List (Γ₁ k)) (s2 : ∀ k, List (Γ₂ k)) (k₀ : K₂) (l : List (Γ₂ k₀)) :
    @Function.update _ _ inst (combineStk inp out buf q s1 s2) (.s2 k₀) l =
      combineStk inp out buf q s1 (Function.update s2 k₀ l) := by
  funext k
  cases k with
  | s2 k =>
    by_cases h : k = k₀
    · subst h; simp only [Function.update, combineStk]
      exact (dif_pos rfl).trans (eq_of_heq (by rfl))
    · simp only [Function.update, combineStk, dif_neg h]
      exact dif_neg (by intro heq; cases heq; exact h rfl)
  | _ => simp only [Function.update, combineStk]; exact dif_neg (by simp)

end CombineStkUpdates

/-! ### Lifting statements -/

def liftStmt₁ {K₁ K₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type} {Λ₁ Λ₂ σ₁ σ₂ : Type} :
    TM2.Stmt Γ₁ Λ₁ σ₁ → TM2.Stmt (CombΓ Γ₁ Γ₂) (CombΛ Λ₁ Λ₂) (Combσ σ₁ σ₂)
  | .push k f q => .push (.s1 k) (fun v => f v.s1) (liftStmt₁ q)
  | .peek k f q => .peek (.s1 k) (fun v o => { v with s1 := f v.s1 o }) (liftStmt₁ q)
  | .pop k f q => .pop (.s1 k) (fun v o => { v with s1 := f v.s1 o }) (liftStmt₁ q)
  | .load f q => .load (fun v => { v with s1 := f v.s1 }) (liftStmt₁ q)
  | .branch p q₁ q₂ => .branch (fun v => p v.s1) (liftStmt₁ q₁) (liftStmt₁ q₂)
  | .goto f => .goto (fun v => .run1 (f v.s1))
  | .halt => .goto (fun _ => .after1)

def liftStmt₂ {K₁ K₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type} {Λ₁ Λ₂ σ₁ σ₂ : Type} :
    TM2.Stmt Γ₂ Λ₂ σ₂ → TM2.Stmt (CombΓ Γ₁ Γ₂) (CombΛ Λ₁ Λ₂) (Combσ σ₁ σ₂)
  | .push k f q => .push (.s2 k) (fun v => f v.s2) (liftStmt₂ q)
  | .peek k f q => .peek (.s2 k) (fun v o => { v with s2 := f v.s2 o }) (liftStmt₂ q)
  | .pop k f q => .pop (.s2 k) (fun v o => { v with s2 := f v.s2 o }) (liftStmt₂ q)
  | .load f q => .load (fun v => { v with s2 := f v.s2 }) (liftStmt₂ q)
  | .branch p q₁ q₂ => .branch (fun v => p v.s2) (liftStmt₂ q₁) (liftStmt₂ q₂)
  | .goto f => .goto (fun v => .run2 (f v.s2))
  | .halt => .goto (fun _ => .after2)

def embL₁ {Λ₁ Λ₂ : Type} : Option Λ₁ → Option (CombΛ Λ₁ Λ₂)
  | some l => some (.run1 l)
  | none => some .after1

def embL₂ {Λ₁ Λ₂ : Type} : Option Λ₂ → Option (CombΛ Λ₁ Λ₂)
  | some l => some (.run2 l)
  | none => some .after2

theorem stepAux_liftStmt₁ {K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
    {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type} {Λ₁ Λ₂ σ₁ σ₂ : Type}
    (q : TM2.Stmt Γ₁ Λ₁ σ₁) :
    ∀ (v₁ : σ₁) (v₂ : σ₂) (b1 fs : Bool) (tmp : Option Bool)
      (inp out buf qstk : List Bool) (s1 : ∀ k, List (Γ₁ k)) (s2 : ∀ k, List (Γ₂ k)),
      TM2.stepAux (liftStmt₁ q) ⟨v₁, v₂, b1, fs, tmp⟩ (combineStk inp out buf qstk s1 s2) =
        let r := TM2.stepAux q v₁ s1
        ({ l := embL₁ r.l
           var := ⟨r.var, v₂, b1, fs, tmp⟩
           stk := combineStk inp out buf qstk r.stk s2 } :
          TM2.Cfg (CombΓ Γ₁ Γ₂) (CombΛ Λ₁ Λ₂) (Combσ σ₁ σ₂)) := by
  induction q with
  | push k f q ih =>
    intro v₁ v₂ b1 fs tmp inp out buf qstk s1 s2
    simp only [liftStmt₁, TM2.stepAux, combineStk, update_combineStk_s1]
    erw [update_combineStk_s1]
    exact ih v₁ v₂ b1 fs tmp inp out buf qstk (Function.update s1 k (f v₁ :: s1 k)) s2
  | peek k f q ih =>
    intro v₁ v₂ b1 fs tmp inp out buf qstk s1 s2
    simp only [liftStmt₁, TM2.stepAux, combineStk]
    exact ih (f v₁ (s1 k).head?) v₂ b1 fs tmp inp out buf qstk s1 s2
  | pop k f q ih =>
    intro v₁ v₂ b1 fs tmp inp out buf qstk s1 s2
    simp only [liftStmt₁, TM2.stepAux, combineStk, update_combineStk_s1]
    erw [update_combineStk_s1]
    exact ih (f v₁ (s1 k).head?) v₂ b1 fs tmp inp out buf qstk (Function.update s1 k (s1 k).tail) s2
  | load f q ih =>
    intro v₁ v₂ b1 fs tmp inp out buf qstk s1 s2
    simp only [liftStmt₁, TM2.stepAux]
    exact ih (f v₁) v₂ b1 fs tmp inp out buf qstk s1 s2
  | branch p q₁ q₂ ih₁ ih₂ =>
    intro v₁ v₂ b1 fs tmp inp out buf qstk s1 s2
    simp only [liftStmt₁, TM2.stepAux]
    cases p v₁
    · exact ih₂ v₁ v₂ b1 fs tmp inp out buf qstk s1 s2
    · exact ih₁ v₁ v₂ b1 fs tmp inp out buf qstk s1 s2
  | goto f =>
    intro v₁ v₂ b1 fs tmp inp out buf qstk s1 s2
    rfl
  | halt =>
    intro v₁ v₂ b1 fs tmp inp out buf qstk s1 s2
    rfl

theorem stepAux_liftStmt₂ {K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
    {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type} {Λ₁ Λ₂ σ₁ σ₂ : Type}
    (q : TM2.Stmt Γ₂ Λ₂ σ₂) :
    ∀ (v₁ : σ₁) (v₂ : σ₂) (b1 fs : Bool) (tmp : Option Bool)
      (inp out buf qstk : List Bool) (s1 : ∀ k, List (Γ₁ k)) (s2 : ∀ k, List (Γ₂ k)),
      TM2.stepAux (liftStmt₂ q) ⟨v₁, v₂, b1, fs, tmp⟩ (combineStk inp out buf qstk s1 s2) =
        let r := TM2.stepAux q v₂ s2
        ({ l := embL₂ r.l
           var := ⟨v₁, r.var, b1, fs, tmp⟩
           stk := combineStk inp out buf qstk s1 r.stk } :
          TM2.Cfg (CombΓ Γ₁ Γ₂) (CombΛ Λ₁ Λ₂) (Combσ σ₁ σ₂)) := by
  induction q with
  | push k f q ih =>
    intro v₁ v₂ b1 fs tmp inp out buf qstk s1 s2
    simp only [liftStmt₂, TM2.stepAux, combineStk, update_combineStk_s2]
    erw [update_combineStk_s2]
    exact ih v₁ v₂ b1 fs tmp inp out buf qstk s1 (Function.update s2 k (f v₂ :: s2 k))
  | peek k f q ih =>
    intro v₁ v₂ b1 fs tmp inp out buf qstk s1 s2
    simp only [liftStmt₂, TM2.stepAux, combineStk]
    exact ih v₁ (f v₂ (s2 k).head?) b1 fs tmp inp out buf qstk s1 s2
  | pop k f q ih =>
    intro v₁ v₂ b1 fs tmp inp out buf qstk s1 s2
    simp only [liftStmt₂, TM2.stepAux, combineStk, update_combineStk_s2]
    erw [update_combineStk_s2]
    exact ih v₁ (f v₂ (s2 k).head?) b1 fs tmp inp out buf qstk s1 (Function.update s2 k (s2 k).tail)
  | load f q ih =>
    intro v₁ v₂ b1 fs tmp inp out buf qstk s1 s2
    simp only [liftStmt₂, TM2.stepAux]
    exact ih v₁ (f v₂) b1 fs tmp inp out buf qstk s1 s2
  | branch p q₁ q₂ ih₁ ih₂ =>
    intro v₁ v₂ b1 fs tmp inp out buf qstk s1 s2
    simp only [liftStmt₂, TM2.stepAux]
    cases p v₂
    · exact ih₂ v₁ v₂ b1 fs tmp inp out buf qstk s1 s2
    · exact ih₁ v₁ v₂ b1 fs tmp inp out buf qstk s1 s2
  | goto f =>
    intro v₁ v₂ b1 fs tmp inp out buf qstk s1 s2
    rfl
  | halt =>
    intro v₁ v₂ b1 fs tmp inp out buf qstk s1 s2
    rfl

/-! ### The combined `OracleTM2` machine -/

section CombinedMachine

variable (M₁ M₂ : OracleTM2)
  (ein₁ : M₁.tm.Γ M₁.tm.k₀ ≃ Bool) (eout₁ : M₁.tm.Γ M₁.tm.k₁ ≃ Bool)
  (ein₂ : M₂.tm.Γ M₂.tm.k₀ ≃ Bool) (eout₂ : M₂.tm.Γ M₂.tm.k₁ ≃ Bool)
  (op : Bool → Bool → Bool)

open Classical in
noncomputable def combStmt :
    CombΛ M₁.tm.Λ M₂.tm.Λ →
      TM2.Stmt (CombΓ M₁.tm.Γ M₂.tm.Γ) (CombΛ M₁.tm.Λ M₂.tm.Λ) (Combσ M₁.tm.σ M₂.tm.σ)
  | .copyToBuf =>
      .pop .inp (fun v o => { v with tmp := o })
        (.branch (fun v => v.tmp.isSome)
          (.push .buf (fun v => v.tmp.getD false) (.goto (fun _ => .copyToBuf)))
          (.goto (fun _ => .copyToBoth)))
  | .copyToBoth =>
      .pop .buf (fun v o => { v with tmp := o })
        (.branch (fun v => v.tmp.isSome)
          (.push (.s1 M₁.tm.k₀) (fun v => ein₁.symm (v.tmp.getD false))
            (.push (.s2 M₂.tm.k₀) (fun v => ein₂.symm (v.tmp.getD false))
              (.goto (fun _ => .copyToBoth))))
          (.goto (fun _ => .run1 M₁.tm.main)))
  | .run1 l =>
      if l = M₁.ask then
        .load (fun v => { v with fromSecond := false }) (.goto (fun _ => .q1ToBuf))
      else
        liftStmt₁ (M₁.tm.m l)
  | .after1 =>
      .pop (.s1 M₁.tm.k₁) (fun v o => { v with b1 := (o.map eout₁).getD false })
        (.goto (fun _ => .run2 M₂.tm.main))
  | .run2 l =>
      if l = M₂.ask then
        .load (fun v => { v with fromSecond := true }) (.goto (fun _ => .q2ToBuf))
      else
        liftStmt₂ (M₂.tm.m l)
  | .after2 =>
      .pop (.s2 M₂.tm.k₁) (fun v o => { v with tmp := o.map eout₂ })
        (.push .out (fun v => op v.b1 (v.tmp.getD false))
          (.load (fun _ => ⟨M₁.tm.initialState, M₂.tm.initialState, false, false, none⟩)
            .halt))
  | .q1ToBuf =>
      .pop (.s1 M₁.kq) (fun v o => { v with tmp := o.map M₁.queryBit })
        (.branch (fun v => v.tmp.isSome)
          (.push .buf (fun v => v.tmp.getD false) (.goto (fun _ => .q1ToBuf)))
          (.goto (fun _ => .q1ToQ)))
  | .q1ToQ =>
      .pop .buf (fun v o => { v with tmp := o })
        (.branch (fun v => v.tmp.isSome)
          (.push .q (fun v => v.tmp.getD false) (.goto (fun _ => .q1ToQ)))
          (.goto (fun _ => .ask)))
  | .q2ToBuf =>
      .pop (.s2 M₂.kq) (fun v o => { v with tmp := o.map M₂.queryBit })
        (.branch (fun v => v.tmp.isSome)
          (.push .buf (fun v => v.tmp.getD false) (.goto (fun _ => .q2ToBuf)))
          (.goto (fun _ => .q2ToQ)))
  | .q2ToQ =>
      .pop .buf (fun v o => { v with tmp := o })
        (.branch (fun v => v.tmp.isSome)
          (.push .q (fun v => v.tmp.getD false) (.goto (fun _ => .q2ToQ)))
          (.goto (fun _ => .ask)))
  | .ask => .halt
  | .yes =>
      .branch (fun v => v.fromSecond)
        (.goto (fun _ => .run2 M₂.yes))
        (.goto (fun _ => .run1 M₁.yes))
  | .no =>
      .branch (fun v => v.fromSecond)
        (.goto (fun _ => .run2 M₂.no))
        (.goto (fun _ => .run1 M₁.no))

noncomputable def combFinTM2 : FinTM2 where
  K := CombK M₁.tm.K M₂.tm.K
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := .inp
  k₁ := .out
  Γ := CombΓ M₁.tm.Γ M₂.tm.Γ
  Λ := CombΛ M₁.tm.Λ M₂.tm.Λ
  main := .copyToBuf
  ΛFin := inferInstance
  σ := Combσ M₁.tm.σ M₂.tm.σ
  initialState := ⟨M₁.tm.initialState, M₂.tm.initialState, false, false, none⟩
  σFin := inferInstance
  Γk₀Fin := show Fintype Bool from inferInstance
  m := combStmt M₁ M₂ ein₁ eout₁ ein₂ eout₂ op

noncomputable def combOracleTM2 : OracleTM2 where
  tm := combFinTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op
  kq := .q
  queryBit := id
  ask := .ask
  yes := .yes
  no := .no

abbrev CfgC := (combFinTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).Cfg

theorem comb_step_of_ne (A : Language Bool) {l : CombΛ M₁.tm.Λ M₂.tm.Λ} (hl : l ≠ .ask)
    (v : Combσ M₁.tm.σ M₂.tm.σ)
    (stk : ∀ k, List (CombΓ M₁.tm.Γ M₂.tm.Γ k)) :
    (combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A { l := some l, var := v, stk := stk } =
      some (TM2.stepAux (combStmt M₁ M₂ ein₁ eout₁ ein₂ eout₂ op l) v stk) := by
  unfold OracleTM2.step
  rw [if_neg (by intro h; injection h with h'; exact hl h')]
  rfl

/-! ### Phase 1: Copying input into both machines -/

theorem copyToBuf_run (A : Language Bool)
    (v₁ : M₁.tm.σ) (v₂ : M₂.tm.σ) (b1 fs : Bool)
    (s1 : ∀ k, List (M₁.tm.Γ k)) (s2 : ∀ k, List (M₂.tm.Γ k)) :
    ∀ (xs acc : List Bool) (tmp : Option Bool),
      (flip bind ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A))^[xs.length + 1]
        (some { l := some .copyToBuf, var := ⟨v₁, v₂, b1, fs, tmp⟩,
                stk := combineStk xs [] acc [] s1 s2 }) =
        some { l := some .copyToBoth, var := ⟨v₁, v₂, b1, fs, none⟩,
               stk := combineStk [] [] (xs.reverse ++ acc) [] s1 s2 } := by
  intro xs
  induction xs with
  | nil =>
    intro acc tmp
    change ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A) _ = _
    rw [comb_step_of_ne _ _ _ _ _ _ _ A (by simp)]; simp [combStmt, Turing.TM2.stepAux, combineStk, List.head?, List.tail, Option.isSome, Option.getD, Option.map]; try (dsimp only [combOracleTM2, combFinTM2]; repeat (first | erw [update_combineStk_s1] | erw [update_combineStk_s2] | erw [update_combineStk_inp] | erw [update_combineStk_out] | erw [update_combineStk_buf] | erw [update_combineStk_q]); try (repeat erw [Function.update_idem]); rfl)
  | cons x xs ih =>
    intro acc tmp
    have hstep :
        ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A)
          { l := some .copyToBuf, var := ⟨v₁, v₂, b1, fs, tmp⟩,
            stk := combineStk (x :: xs) [] acc [] s1 s2 } =
          some { l := some .copyToBuf, var := ⟨v₁, v₂, b1, fs, some x⟩,
                 stk := combineStk xs [] (x :: acc) [] s1 s2 } := by
      rw [comb_step_of_ne _ _ _ _ _ _ _ A (by simp)]; simp [combStmt, Turing.TM2.stepAux, combineStk, List.head?, List.tail, Option.isSome, Option.getD, Option.map]; try (dsimp only [combOracleTM2, combFinTM2]; repeat (first | erw [update_combineStk_s1] | erw [update_combineStk_s2] | erw [update_combineStk_inp] | erw [update_combineStk_out] | erw [update_combineStk_buf] | erw [update_combineStk_q]); try (repeat erw [Function.update_idem]); rfl)
    have hlen : (x :: xs).length + 1 = (xs.length + 1) + 1 := by simp [Nat.add_assoc]
    rw [hlen, Function.iterate_add_apply, iter_one, hstep]
    simpa [List.reverse_cons, List.append_assoc] using ih (x :: acc) (some x)

theorem copyToBoth_run (A : Language Bool)
    (v₁ : M₁.tm.σ) (v₂ : M₂.tm.σ) (b1 fs : Bool) :
    ∀ (xs : List Bool) (acc1 : List (M₁.tm.Γ M₁.tm.k₀)) (acc2 : List (M₂.tm.Γ M₂.tm.k₀))
      (s1 : ∀ k, List (M₁.tm.Γ k)) (s2 : ∀ k, List (M₂.tm.Γ k)) (tmp : Option Bool),
      (flip bind ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A))^[xs.length + 1]
        (some { l := some .copyToBoth, var := ⟨v₁, v₂, b1, fs, tmp⟩,
                stk := combineStk [] [] xs []
                  (Function.update s1 M₁.tm.k₀ acc1)
                  (Function.update s2 M₂.tm.k₀ acc2) }) =
        some { l := some (.run1 M₁.tm.main), var := ⟨v₁, v₂, b1, fs, none⟩,
               stk := combineStk [] [] [] []
                 (Function.update s1 M₁.tm.k₀ (xs.reverse.map ein₁.symm ++ acc1))
                 (Function.update s2 M₂.tm.k₀ (xs.reverse.map ein₂.symm ++ acc2)) } := by
  intro xs
  induction xs with
  | nil =>
    intro acc1 acc2 s1 s2 tmp
    change ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A) _ = _
    rw [comb_step_of_ne _ _ _ _ _ _ _ A (by simp)]; simp [combStmt, Turing.TM2.stepAux, combineStk, List.head?, List.tail, Option.isSome, Option.getD, Option.map]; try (dsimp only [combOracleTM2, combFinTM2]; repeat (first | erw [update_combineStk_s1] | erw [update_combineStk_s2] | erw [update_combineStk_inp] | erw [update_combineStk_out] | erw [update_combineStk_buf] | erw [update_combineStk_q]); try (repeat erw [Function.update_idem]); rfl)
  | cons x xs ih =>
    intro acc1 acc2 s1 s2 tmp
    have hstep :
        ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A)
          { l := some .copyToBoth, var := ⟨v₁, v₂, b1, fs, tmp⟩,
            stk := combineStk [] [] (x :: xs) []
              (Function.update s1 M₁.tm.k₀ acc1)
              (Function.update s2 M₂.tm.k₀ acc2) } =
          some { l := some .copyToBoth, var := ⟨v₁, v₂, b1, fs, some x⟩,
                 stk := combineStk [] [] xs []
                   (Function.update s1 M₁.tm.k₀ (ein₁.symm x :: acc1))
                   (Function.update s2 M₂.tm.k₀ (ein₂.symm x :: acc2)) } := by
      rw [comb_step_of_ne _ _ _ _ _ _ _ A (by simp)]; simp [combStmt, Turing.TM2.stepAux, combineStk, Function.update_idem, List.head?, List.tail, Option.isSome, Option.getD, Option.map]; try (dsimp only [combOracleTM2, combFinTM2]; repeat (first | erw [update_combineStk_s1] | erw [update_combineStk_s2] | erw [update_combineStk_inp] | erw [update_combineStk_out] | erw [update_combineStk_buf] | erw [update_combineStk_q]); try (repeat erw [Function.update_idem]); rfl)
    have hlen : (x :: xs).length + 1 = (xs.length + 1) + 1 := by simp [Nat.add_assoc]
    rw [hlen, Function.iterate_add_apply, iter_one, hstep]
    simpa [List.reverse_cons, List.map_append, List.append_assoc] using
      ih (ein₁.symm x :: acc1) (ein₂.symm x :: acc2) s1 s2 (some x)

/-! ### Query bridge loops for M₁ and M₂ -/

theorem q1ToBuf_run (A : Language Bool)
    (v₁ : M₁.tm.σ) (v₂ : M₂.tm.σ) (b1 fs : Bool)
    (s1 : ∀ k, List (M₁.tm.Γ k)) (s2 : ∀ k, List (M₂.tm.Γ k)) :
    ∀ (qs : List (M₁.tm.Γ M₁.kq)) (acc : List Bool) (tmp : Option Bool),
      (flip bind ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A))^[qs.length + 1]
        (some { l := some .q1ToBuf, var := ⟨v₁, v₂, b1, fs, tmp⟩,
                stk := combineStk [] [] acc [] (Function.update s1 M₁.kq qs) s2 }) =
        some { l := some .q1ToQ, var := ⟨v₁, v₂, b1, fs, none⟩,
               stk := combineStk [] [] (qs.reverse.map M₁.queryBit ++ acc) []
                 (Function.update s1 M₁.kq []) s2 } := by
  intro qs
  induction qs with
  | nil =>
    intro acc tmp
    change ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A) _ = _
    rw [comb_step_of_ne _ _ _ _ _ _ _ A (by simp)]; simp [combStmt, Turing.TM2.stepAux, combineStk, Function.update_idem, List.head?, List.tail, Option.isSome, Option.getD, Option.map]; dsimp only [combOracleTM2, combFinTM2]; erw [update_combineStk_s1]; erw [Function.update_idem]; rfl
  | cons x qs ih =>
    intro acc tmp
    have hstep :
        ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A)
          { l := some .q1ToBuf, var := ⟨v₁, v₂, b1, fs, tmp⟩,
            stk := combineStk [] [] acc [] (Function.update s1 M₁.kq (x :: qs)) s2 } =
          some { l := some .q1ToBuf, var := ⟨v₁, v₂, b1, fs, some (M₁.queryBit x)⟩,
                 stk := combineStk [] [] (M₁.queryBit x :: acc) []
                   (Function.update s1 M₁.kq qs) s2 } := by
      rw [comb_step_of_ne _ _ _ _ _ _ _ A (by simp)]; simp [combStmt, Turing.TM2.stepAux, combineStk, Function.update_idem, List.head?, List.tail, Option.isSome, Option.getD, Option.map]; try (dsimp only [combOracleTM2, combFinTM2]; repeat (first | erw [update_combineStk_s1] | erw [update_combineStk_s2] | erw [update_combineStk_inp] | erw [update_combineStk_out] | erw [update_combineStk_buf] | erw [update_combineStk_q]); try (repeat erw [Function.update_idem]); rfl)
    have hlen : (x :: qs).length + 1 = (qs.length + 1) + 1 := by simp [Nat.add_assoc]
    rw [hlen, Function.iterate_add_apply, iter_one, hstep]
    simpa [List.reverse_cons, List.map_append, List.append_assoc] using
      ih (M₁.queryBit x :: acc) (some (M₁.queryBit x))

theorem q1ToQ_run (A : Language Bool)
    (v₁ : M₁.tm.σ) (v₂ : M₂.tm.σ) (b1 fs : Bool)
    (s1 : ∀ k, List (M₁.tm.Γ k)) (s2 : ∀ k, List (M₂.tm.Γ k)) :
    ∀ (bs acc : List Bool) (tmp : Option Bool),
      (flip bind ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A))^[bs.length + 1]
        (some { l := some .q1ToQ, var := ⟨v₁, v₂, b1, fs, tmp⟩,
                stk := combineStk [] [] bs acc s1 s2 }) =
        some { l := some .ask, var := ⟨v₁, v₂, b1, fs, none⟩,
               stk := combineStk [] [] [] (bs.reverse ++ acc) s1 s2 } := by
  intro bs
  induction bs with
  | nil =>
    intro acc tmp
    change ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A) _ = _
    rw [comb_step_of_ne _ _ _ _ _ _ _ A (by simp)]; simp [combStmt, Turing.TM2.stepAux, combineStk, List.head?, List.tail, Option.isSome, Option.getD, Option.map]; try (dsimp only [combOracleTM2, combFinTM2]; repeat (first | erw [update_combineStk_s1] | erw [update_combineStk_s2] | erw [update_combineStk_inp] | erw [update_combineStk_out] | erw [update_combineStk_buf] | erw [update_combineStk_q]); try (repeat erw [Function.update_idem]); rfl)
  | cons x bs ih =>
    intro acc tmp
    have hstep :
        ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A)
          { l := some .q1ToQ, var := ⟨v₁, v₂, b1, fs, tmp⟩,
            stk := combineStk [] [] (x :: bs) acc s1 s2 } =
          some { l := some .q1ToQ, var := ⟨v₁, v₂, b1, fs, some x⟩,
                 stk := combineStk [] [] bs (x :: acc) s1 s2 } := by
      rw [comb_step_of_ne _ _ _ _ _ _ _ A (by simp)]; simp [combStmt, Turing.TM2.stepAux, combineStk, List.head?, List.tail, Option.isSome, Option.getD, Option.map]; try (dsimp only [combOracleTM2, combFinTM2]; repeat (first | erw [update_combineStk_s1] | erw [update_combineStk_s2] | erw [update_combineStk_inp] | erw [update_combineStk_out] | erw [update_combineStk_buf] | erw [update_combineStk_q]); try (repeat erw [Function.update_idem]); rfl)
    have hlen : (x :: bs).length + 1 = (bs.length + 1) + 1 := by simp [Nat.add_assoc]
    rw [hlen, Function.iterate_add_apply, iter_one, hstep]
    simpa [List.reverse_cons, List.append_assoc] using ih (x :: acc) (some x)

theorem q2ToBuf_run (A : Language Bool)
    (v₁ : M₁.tm.σ) (v₂ : M₂.tm.σ) (b1 fs : Bool)
    (s1 : ∀ k, List (M₁.tm.Γ k)) (s2 : ∀ k, List (M₂.tm.Γ k)) :
    ∀ (qs : List (M₂.tm.Γ M₂.kq)) (acc : List Bool) (tmp : Option Bool),
      (flip bind ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A))^[qs.length + 1]
        (some { l := some .q2ToBuf, var := ⟨v₁, v₂, b1, fs, tmp⟩,
                stk := combineStk [] [] acc [] s1 (Function.update s2 M₂.kq qs) }) =
        some { l := some .q2ToQ, var := ⟨v₁, v₂, b1, fs, none⟩,
               stk := combineStk [] [] (qs.reverse.map M₂.queryBit ++ acc) []
                 s1 (Function.update s2 M₂.kq []) } := by
  intro qs
  induction qs with
  | nil =>
    intro acc tmp
    change ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A) _ = _
    rw [comb_step_of_ne _ _ _ _ _ _ _ A (by simp)]; simp [combStmt, Turing.TM2.stepAux, combineStk, Function.update_idem, List.head?, List.tail, Option.isSome, Option.getD, Option.map]; try (dsimp only [combOracleTM2, combFinTM2]; repeat (first | erw [update_combineStk_s1] | erw [update_combineStk_s2] | erw [update_combineStk_inp] | erw [update_combineStk_out] | erw [update_combineStk_buf] | erw [update_combineStk_q]); try (repeat erw [Function.update_idem]); rfl)
  | cons x qs ih =>
    intro acc tmp
    have hstep :
        ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A)
          { l := some .q2ToBuf, var := ⟨v₁, v₂, b1, fs, tmp⟩,
            stk := combineStk [] [] acc [] s1 (Function.update s2 M₂.kq (x :: qs)) } =
          some { l := some .q2ToBuf, var := ⟨v₁, v₂, b1, fs, some (M₂.queryBit x)⟩,
                 stk := combineStk [] [] (M₂.queryBit x :: acc) []
                   s1 (Function.update s2 M₂.kq qs) } := by
      rw [comb_step_of_ne _ _ _ _ _ _ _ A (by simp)]; simp [combStmt, Turing.TM2.stepAux, combineStk, Function.update_idem, List.head?, List.tail, Option.isSome, Option.getD, Option.map]; try (dsimp only [combOracleTM2, combFinTM2]; repeat (first | erw [update_combineStk_s1] | erw [update_combineStk_s2] | erw [update_combineStk_inp] | erw [update_combineStk_out] | erw [update_combineStk_buf] | erw [update_combineStk_q]); try (repeat erw [Function.update_idem]); rfl)
    have hlen : (x :: qs).length + 1 = (qs.length + 1) + 1 := by simp [Nat.add_assoc]
    rw [hlen, Function.iterate_add_apply, iter_one, hstep]
    simpa [List.reverse_cons, List.map_append, List.append_assoc] using
      ih (M₂.queryBit x :: acc) (some (M₂.queryBit x))

theorem q2ToQ_run (A : Language Bool)
    (v₁ : M₁.tm.σ) (v₂ : M₂.tm.σ) (b1 fs : Bool)
    (s1 : ∀ k, List (M₁.tm.Γ k)) (s2 : ∀ k, List (M₂.tm.Γ k)) :
    ∀ (bs acc : List Bool) (tmp : Option Bool),
      (flip bind ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A))^[bs.length + 1]
        (some { l := some .q2ToQ, var := ⟨v₁, v₂, b1, fs, tmp⟩,
                stk := combineStk [] [] bs acc s1 s2 }) =
        some { l := some .ask, var := ⟨v₁, v₂, b1, fs, none⟩,
               stk := combineStk [] [] [] (bs.reverse ++ acc) s1 s2 } := by
  intro bs
  induction bs with
  | nil =>
    intro acc tmp
    change ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A) _ = _
    rw [comb_step_of_ne _ _ _ _ _ _ _ A (by simp)]; simp [combStmt, Turing.TM2.stepAux, combineStk, List.head?, List.tail, Option.isSome, Option.getD, Option.map]; try (dsimp only [combOracleTM2, combFinTM2]; repeat (first | erw [update_combineStk_s1] | erw [update_combineStk_s2] | erw [update_combineStk_inp] | erw [update_combineStk_out] | erw [update_combineStk_buf] | erw [update_combineStk_q]); try (repeat erw [Function.update_idem]); rfl)
  | cons x bs ih =>
    intro acc tmp
    have hstep :
        ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A)
          { l := some .q2ToQ, var := ⟨v₁, v₂, b1, fs, tmp⟩,
            stk := combineStk [] [] (x :: bs) acc s1 s2 } =
          some { l := some .q2ToQ, var := ⟨v₁, v₂, b1, fs, some x⟩,
                 stk := combineStk [] [] bs (x :: acc) s1 s2 } := by
      rw [comb_step_of_ne _ _ _ _ _ _ _ A (by simp)]; simp [combStmt, Turing.TM2.stepAux, combineStk, List.head?, List.tail, Option.isSome, Option.getD, Option.map]; try (dsimp only [combOracleTM2, combFinTM2]; repeat (first | erw [update_combineStk_s1] | erw [update_combineStk_s2] | erw [update_combineStk_inp] | erw [update_combineStk_out] | erw [update_combineStk_buf] | erw [update_combineStk_q]); try (repeat erw [Function.update_idem]); rfl)
    have hlen : (x :: bs).length + 1 = (bs.length + 1) + 1 := by simp [Nat.add_assoc]
    rw [hlen, Function.iterate_add_apply, iter_one, hstep]
    simpa [List.reverse_cons, List.append_assoc] using ih (x :: acc) (some x)

/-! ### Step and multi-step simulation of M₁ and M₂ -/

def emb₁ (c : M₁.tm.Cfg) (v₂ : M₂.tm.σ) (s2 : ∀ k, List (M₂.tm.Γ k))
    (b1 fs : Bool) (tmp : Option Bool) :
    CfgC M₁ M₂ ein₁ eout₁ ein₂ eout₂ op where
  l := embL₁ c.l
  var := ⟨c.var, v₂, b1, fs, tmp⟩
  stk := combineStk [] [] [] [] c.stk s2

def emb₂ (c : M₂.tm.Cfg) (v₁ : M₁.tm.σ) (s1 : ∀ k, List (M₁.tm.Γ k))
    (b1 fs : Bool) (tmp : Option Bool) :
    CfgC M₁ M₂ ein₁ eout₁ ein₂ eout₂ op where
  l := embL₂ c.l
  var := ⟨v₁, c.var, b1, fs, tmp⟩
  stk := combineStk [] [] [] [] s1 c.stk

open Classical in
theorem sim1_step (A : Language Bool)
    (v₂ : M₂.tm.σ) (s2 : ∀ k, List (M₂.tm.Γ k)) (b1 fs : Bool) (tmp : Option Bool)
    {c c' : M₁.tm.Cfg} (h : M₁.step A c = some c') :
    ∃ (d : ℕ) (fs' : Bool) (tmp' : Option Bool),
      d ≤ 2 * (c.stk M₁.kq).length + 5 ∧
      (flip bind ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A))^[d]
        (some (emb₁ M₁ M₂ ein₁ eout₁ ein₂ eout₂ op c v₂ s2 b1 fs tmp)) =
        some (emb₁ M₁ M₂ ein₁ eout₁ ein₂ eout₂ op c' v₂ s2 b1 fs' tmp') := by
  unfold OracleTM2.step at h
  by_cases hask : c.l = some M₁.ask
  · rw [if_pos hask] at h
    injection h with hc
    rw [← hc]
    have h0 :
        ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A)
          (emb₁ M₁ M₂ ein₁ eout₁ ein₂ eout₂ op c v₂ s2 b1 fs tmp) =
          some { l := some .q1ToBuf, var := ⟨c.var, v₂, b1, false, tmp⟩,
                 stk := combineStk [] [] [] [] (Function.update c.stk M₁.kq (c.stk M₁.kq)) s2 } := by
      simp only [emb₁, embL₁, hask, OracleTM2.step, combOracleTM2, combFinTM2]
      rw [if_neg (by simp)]
      simp [Turing.TM2.step, combStmt, Turing.TM2.stepAux, Function.update_eq_self]
    have h1 := q1ToBuf_run M₁ M₂ ein₁ eout₁ ein₂ eout₂ op A c.var v₂ b1 false c.stk s2
      (c.stk M₁.kq) [] tmp
    have h2 := q1ToQ_run M₁ M₂ ein₁ eout₁ ein₂ eout₂ op A c.var v₂ b1 false
      (Function.update c.stk M₁.kq []) s2 ((c.stk M₁.kq).reverse.map M₁.queryBit) [] none
    simp only [List.append_nil] at h1 h2
    have h3 :
        ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A)
          { l := some .ask, var := ⟨c.var, v₂, b1, false, none⟩,
            stk := combineStk [] [] [] (((c.stk M₁.kq).reverse.map M₁.queryBit).reverse)
              (Function.update c.stk M₁.kq []) s2 } =
          some { l := some (if (c.stk M₁.kq).reverse.map M₁.queryBit ∈ A then .yes else .no),
                 var := ⟨c.var, v₂, b1, false, none⟩,
                 stk := combineStk [] [] [] [] (Function.update c.stk M₁.kq []) s2 } := by
      dsimp only [OracleTM2.step, combOracleTM2, combFinTM2]
      rw [if_pos rfl]
      dsimp only [combineStk]
      erw [List.reverse_reverse, List.map_id, update_combineStk_q]
      rfl
    have h4 :
        ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A)
          { l := some (if (c.stk M₁.kq).reverse.map M₁.queryBit ∈ A then .yes else .no),
            var := ⟨c.var, v₂, b1, false, none⟩,
            stk := combineStk [] [] [] [] (Function.update c.stk M₁.kq []) s2 } =
          some (emb₁ M₁ M₂ ein₁ eout₁ ein₂ eout₂ op
            { l := some (if (c.stk M₁.kq).reverse.map M₁.queryBit ∈ A then M₁.yes else M₁.no)
              var := c.var
              stk := Function.update c.stk M₁.kq [] } v₂ s2 b1 false none) := by
      by_cases hA : (c.stk M₁.kq).reverse.map M₁.queryBit ∈ A
      · simp only [hA, ↓reduceIte, emb₁, embL₁]
        rw [comb_step_of_ne _ _ _ _ _ _ _ A (by simp)]
        simp [combStmt, Turing.TM2.stepAux]
        rfl
      · simp only [hA, ↓reduceIte, emb₁, embL₁]
        rw [comb_step_of_ne _ _ _ _ _ _ _ A (by simp)]
        simp [combStmt, Turing.TM2.stepAux]
        rfl
    have h01 := iter_trans ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A)
      ((iter_one _ _).trans h0) h1
    have h012 := iter_trans ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A) h01 h2
    have h0123 := iter_trans ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A) h012
      ((iter_one _ _).trans h3)
    have h01234 := iter_trans ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A) h0123
      ((iter_one _ _).trans h4)
    refine ⟨_, false, none, ?_, h01234⟩
    simp only [List.length_map, List.length_reverse]
    omega
  · rw [if_neg hask] at h
    cases c with | mk l v stk =>
    cases l with
    | none => simp [Turing.TM2.step] at h
    | some l =>
      have hne : l ≠ M₁.ask := by intro heq; apply hask; simp [heq]
      simp only [Turing.TM2.step] at h
      injection h with hc
      refine ⟨1, fs, tmp, by omega, ?_⟩
      rw [← hc]
      change ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A)
        { l := some (CombΛ.run1 l), var := ⟨v, v₂, b1, fs, tmp⟩, stk := combineStk [] [] [] [] stk s2 } = _
      rw [comb_step_of_ne _ _ _ _ _ _ _ A (by simp)]
      simp only [combStmt, if_neg hne, emb₁, embL₁]
      rw [stepAux_liftStmt₁]
      rfl

open Classical in
theorem sim2_step (A : Language Bool)
    (v₁ : M₁.tm.σ) (s1 : ∀ k, List (M₁.tm.Γ k)) (b1 fs : Bool) (tmp : Option Bool)
    {c c' : M₂.tm.Cfg} (h : M₂.step A c = some c') :
    ∃ (d : ℕ) (fs' : Bool) (tmp' : Option Bool),
      d ≤ 2 * (c.stk M₂.kq).length + 5 ∧
      (flip bind ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A))^[d]
        (some (emb₂ M₁ M₂ ein₁ eout₁ ein₂ eout₂ op c v₁ s1 b1 fs tmp)) =
        some (emb₂ M₁ M₂ ein₁ eout₁ ein₂ eout₂ op c' v₁ s1 b1 fs' tmp') := by
  unfold OracleTM2.step at h
  by_cases hask : c.l = some M₂.ask
  · rw [if_pos hask] at h
    injection h with hc
    rw [← hc]
    have h0 :
        ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A)
          (emb₂ M₁ M₂ ein₁ eout₁ ein₂ eout₂ op c v₁ s1 b1 fs tmp) =
          some { l := some .q2ToBuf, var := ⟨v₁, c.var, b1, true, tmp⟩,
                 stk := combineStk [] [] [] [] s1 (Function.update c.stk M₂.kq (c.stk M₂.kq)) } := by
      simp only [emb₂, embL₂, hask, OracleTM2.step, combOracleTM2, combFinTM2]
      rw [if_neg (by simp)]
      simp [Turing.TM2.step, combStmt, Turing.TM2.stepAux, Function.update_eq_self]
    have h1 := q2ToBuf_run M₁ M₂ ein₁ eout₁ ein₂ eout₂ op A v₁ c.var b1 true s1 c.stk
      (c.stk M₂.kq) [] tmp
    have h2 := q2ToQ_run M₁ M₂ ein₁ eout₁ ein₂ eout₂ op A v₁ c.var b1 true
      s1 (Function.update c.stk M₂.kq []) ((c.stk M₂.kq).reverse.map M₂.queryBit) [] none
    simp only [List.append_nil] at h1 h2
    have h3 :
        ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A)
          { l := some .ask, var := ⟨v₁, c.var, b1, true, none⟩,
            stk := combineStk [] [] [] (((c.stk M₂.kq).reverse.map M₂.queryBit).reverse)
              s1 (Function.update c.stk M₂.kq []) } =
          some { l := some (if (c.stk M₂.kq).reverse.map M₂.queryBit ∈ A then .yes else .no),
                 var := ⟨v₁, c.var, b1, true, none⟩,
                 stk := combineStk [] [] [] [] s1 (Function.update c.stk M₂.kq []) } := by
      dsimp only [OracleTM2.step, combOracleTM2, combFinTM2]
      rw [if_pos rfl]
      dsimp only [combineStk]
      erw [List.reverse_reverse, List.map_id, update_combineStk_q]
      rfl
    have h4 :
        ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A)
          { l := some (if (c.stk M₂.kq).reverse.map M₂.queryBit ∈ A then .yes else .no),
            var := ⟨v₁, c.var, b1, true, none⟩,
            stk := combineStk [] [] [] [] s1 (Function.update c.stk M₂.kq []) } =
          some (emb₂ M₁ M₂ ein₁ eout₁ ein₂ eout₂ op
            { l := some (if (c.stk M₂.kq).reverse.map M₂.queryBit ∈ A then M₂.yes else M₂.no)
              var := c.var
              stk := Function.update c.stk M₂.kq [] } v₁ s1 b1 true none) := by
      by_cases hA : (c.stk M₂.kq).reverse.map M₂.queryBit ∈ A
      · simp only [hA, ↓reduceIte, emb₂, embL₂]
        rw [comb_step_of_ne _ _ _ _ _ _ _ A (by simp)]
        simp [combStmt, Turing.TM2.stepAux]
        rfl
      · simp only [hA, ↓reduceIte, emb₂, embL₂]
        rw [comb_step_of_ne _ _ _ _ _ _ _ A (by simp)]
        simp [combStmt, Turing.TM2.stepAux]
        rfl
    have h01 := iter_trans ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A)
      ((iter_one _ _).trans h0) h1
    have h012 := iter_trans ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A) h01 h2
    have h0123 := iter_trans ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A) h012
      ((iter_one _ _).trans h3)
    have h01234 := iter_trans ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A) h0123
      ((iter_one _ _).trans h4)
    refine ⟨_, true, none, ?_, h01234⟩
    simp only [List.length_map, List.length_reverse]
    omega
  · rw [if_neg hask] at h
    cases c with | mk l v stk =>
    cases l with
    | none => simp [Turing.TM2.step] at h
    | some l =>
      have hne : l ≠ M₂.ask := by intro heq; apply hask; simp [heq]
      simp only [Turing.TM2.step] at h
      injection h with hc
      refine ⟨1, fs, tmp, by omega, ?_⟩
      rw [← hc]
      change ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A)
        { l := some (CombΛ.run2 l), var := ⟨v₁, v, b1, fs, tmp⟩, stk := combineStk [] [] [] [] s1 stk } = _
      rw [comb_step_of_ne _ _ _ _ _ _ _ A (by simp)]
      simp only [combStmt, if_neg hne, emb₂, embL₂]
      rw [stepAux_liftStmt₂]
      rfl

theorem sim1_run (A : Language Bool)
    (v₂ : M₂.tm.σ) (s2 : ∀ k, List (M₂.tm.Γ k)) (b1 : Bool) :
    ∀ (n : ℕ) (c c' : M₁.tm.Cfg) (fs : Bool) (tmp : Option Bool),
      (flip bind (M₁.step A))^[n] (some c) = some c' →
      ∃ (D : ℕ) (fs' : Bool) (tmp' : Option Bool),
        D ≤ n * (2 * (total c.stk + n * maxPush M₁.tm) + 5) ∧
        (flip bind ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A))^[D]
          (some (emb₁ M₁ M₂ ein₁ eout₁ ein₂ eout₂ op c v₂ s2 b1 fs tmp)) =
          some (emb₁ M₁ M₂ ein₁ eout₁ ein₂ eout₂ op c' v₂ s2 b1 fs' tmp') := by
  intro n
  induction n with
  | zero =>
    intro c c' fs tmp h
    cases h
    exact ⟨0, fs, tmp, Nat.zero_le _, rfl⟩
  | succ n ih =>
    intro c c' fs tmp h
    rw [Function.iterate_succ_apply] at h
    change (flip bind (M₁.step A))^[n] (M₁.step A c) = some c' at h
    cases hc : M₁.step A c with
    | none => rw [hc, iter_none] at h; cases h
    | some c₁ =>
      rw [hc] at h
      obtain ⟨d, fs₁, tmp₁, hd, hstep⟩ := sim1_step M₁ M₂ ein₁ eout₁ ein₂ eout₂ op A v₂ s2 b1 fs tmp hc
      obtain ⟨D, fs₂, tmp₂, hD, hrest⟩ := ih c₁ c' fs₁ tmp₁ h
      have htot := total_oracle_step M₁ A hc
      have hkq := length_le_total c.stk M₁.kq
      refine ⟨D + d, fs₂, tmp₂, ?_, iter_trans ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A) hstep hrest⟩
      have hbound : total c₁.stk + n * maxPush M₁.tm ≤ total c.stk + (n + 1) * maxPush M₁.tm := by
        have : (n + 1) * maxPush M₁.tm = n * maxPush M₁.tm + maxPush M₁.tm := by ring
        omega
      have hD' : D ≤ n * (2 * (total c.stk + (n + 1) * maxPush M₁.tm) + 5) :=
        le_trans hD (Nat.mul_le_mul_left n (by omega))
      have hd' : d ≤ 2 * (total c.stk + (n + 1) * maxPush M₁.tm) + 5 := by omega
      have hmul : (n + 1) * (2 * (total c.stk + (n + 1) * maxPush M₁.tm) + 5) =
          n * (2 * (total c.stk + (n + 1) * maxPush M₁.tm) + 5) +
            (2 * (total c.stk + (n + 1) * maxPush M₁.tm) + 5) := by ring
      omega

theorem sim2_run (A : Language Bool)
    (v₁ : M₁.tm.σ) (s1 : ∀ k, List (M₁.tm.Γ k)) (b1 : Bool) :
    ∀ (n : ℕ) (c c' : M₂.tm.Cfg) (fs : Bool) (tmp : Option Bool),
      (flip bind (M₂.step A))^[n] (some c) = some c' →
      ∃ (D : ℕ) (fs' : Bool) (tmp' : Option Bool),
        D ≤ n * (2 * (total c.stk + n * maxPush M₂.tm) + 5) ∧
        (flip bind ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A))^[D]
          (some (emb₂ M₁ M₂ ein₁ eout₁ ein₂ eout₂ op c v₁ s1 b1 fs tmp)) =
          some (emb₂ M₁ M₂ ein₁ eout₁ ein₂ eout₂ op c' v₁ s1 b1 fs' tmp') := by
  intro n
  induction n with
  | zero =>
    intro c c' fs tmp h
    cases h
    exact ⟨0, fs, tmp, Nat.zero_le _, rfl⟩
  | succ n ih =>
    intro c c' fs tmp h
    rw [Function.iterate_succ_apply] at h
    change (flip bind (M₂.step A))^[n] (M₂.step A c) = some c' at h
    cases hc : M₂.step A c with
    | none => rw [hc, iter_none] at h; cases h
    | some c₁ =>
      rw [hc] at h
      obtain ⟨d, fs₁, tmp₁, hd, hstep⟩ := sim2_step M₁ M₂ ein₁ eout₁ ein₂ eout₂ op A v₁ s1 b1 fs tmp hc
      obtain ⟨D, fs₂, tmp₂, hD, hrest⟩ := ih c₁ c' fs₁ tmp₁ h
      have htot := total_oracle_step M₂ A hc
      have hkq := length_le_total c.stk M₂.kq
      refine ⟨D + d, fs₂, tmp₂, ?_, iter_trans ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A) hstep hrest⟩
      have hbound : total c₁.stk + n * maxPush M₂.tm ≤ total c.stk + (n + 1) * maxPush M₂.tm := by
        have : (n + 1) * maxPush M₂.tm = n * maxPush M₂.tm + maxPush M₂.tm := by ring
        omega
      have hD' : D ≤ n * (2 * (total c.stk + (n + 1) * maxPush M₂.tm) + 5) :=
        le_trans hD (Nat.mul_le_mul_left n (by omega))
      have hd' : d ≤ 2 * (total c.stk + (n + 1) * maxPush M₂.tm) + 5 := by omega
      have hmul : (n + 1) * (2 * (total c.stk + (n + 1) * maxPush M₂.tm) + 5) =
          n * (2 * (total c.stk + (n + 1) * maxPush M₂.tm) + 5) +
            (2 * (total c.stk + (n + 1) * maxPush M₂.tm) + 5) := by ring
      omega

/-! ### Full end-to-end run of `combOracleTM2` -/

theorem initList_comb (x : List Bool) :
    Turing.initList (combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).tm x =
      { l := some .copyToBuf
        var := ⟨M₁.tm.initialState, M₂.tm.initialState, false, false, none⟩
        stk := combineStk x [] [] [] (fun _ => []) (fun _ => []) } := by
  dsimp only [Turing.initList, combOracleTM2, combFinTM2]
  congr 1
  funext k
  cases k <;> rfl

theorem haltList_comb (b : Bool) :
    Turing.haltList (combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).tm [b] =
      { l := none
        var := ⟨M₁.tm.initialState, M₂.tm.initialState, false, false, none⟩
        stk := combineStk [] [b] [] [] (fun _ => []) (fun _ => []) } := by
  dsimp only [Turing.haltList, combOracleTM2, combFinTM2]
  congr 1
  funext k
  cases k <;> rfl

theorem initList_stk_eq (tm : FinTM2) (s : List (tm.Γ tm.k₀)) :
    (Turing.initList tm s).stk = Function.update (fun _ => []) tm.k₀ s := by
  funext k
  unfold Turing.initList
  dsimp only
  by_cases h : k = tm.k₀
  · subst h; simp
  · simp [h]

theorem haltList_stk_eq (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    (Turing.haltList tm s).stk = Function.update (fun _ => []) tm.k₁ s := by
  funext k
  unfold Turing.haltList
  dsimp only
  by_cases h : k = tm.k₁
  · subst h; simp
  · simp [h]

theorem comb_evals (A : Language Bool) (x : List Bool) (b₁ b₂ : Bool)
    (t₁ t₂ : ℕ)
    (he₁ : StateTransition.EvalsToInTime (M₁.step A)
      (Turing.initList M₁.tm (x.map ein₁.symm))
      (some (Turing.haltList M₁.tm ((Computability.encodeBool b₁).map eout₁.symm))) t₁)
    (he₂ : StateTransition.EvalsToInTime (M₂.step A)
      (Turing.initList M₂.tm (x.map ein₂.symm))
      (some (Turing.haltList M₂.tm ((Computability.encodeBool b₂).map eout₂.symm))) t₂) :
    Nonempty (StateTransition.EvalsToInTime ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A)
      (Turing.initList (combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).tm x)
      (some (Turing.haltList (combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).tm (Computability.encodeBool (op b₁ b₂))))
      (2 * x.length + 4 +
        t₁ * (2 * (x.length + t₁ * maxPush M₁.tm) + 5) +
        t₂ * (2 * (x.length + t₂ * maxPush M₂.tm) + 5))) := by
  -- Phase 1a: copyToBuf
  have h1a := copyToBuf_run M₁ M₂ ein₁ eout₁ ein₂ eout₂ op A
    M₁.tm.initialState M₂.tm.initialState false false (fun _ => []) (fun _ => []) x [] none
  simp only [List.append_nil] at h1a
  -- Phase 1b: copyToBoth
  have h1b := copyToBoth_run M₁ M₂ ein₁ eout₁ ein₂ eout₂ op A
    M₁.tm.initialState M₂.tm.initialState false false x.reverse [] []
    (fun _ => []) (fun _ => []) none
  simp only [List.reverse_reverse, List.append_nil, Function.update_eq_self] at h1b
  have h1 := iter_trans ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A) h1a h1b
  -- Match start of M₁
  have hstart1 :
      ({ l := some (.run1 M₁.tm.main)
         var := ⟨M₁.tm.initialState, M₂.tm.initialState, false, false, none⟩
         stk := combineStk [] [] [] []
           (Function.update (fun _ => []) M₁.tm.k₀ (x.map ein₁.symm))
           (Function.update (fun _ => []) M₂.tm.k₀ (x.map ein₂.symm)) } :
        CfgC M₁ M₂ ein₁ eout₁ ein₂ eout₂ op) =
      emb₁ M₁ M₂ ein₁ eout₁ ein₂ eout₂ op
        (Turing.initList M₁.tm (x.map ein₁.symm))
        M₂.tm.initialState
        (Turing.initList M₂.tm (x.map ein₂.symm)).stk
        false false none := by
    dsimp only [emb₁, embL₁]
    rw [initList_stk_eq, initList_stk_eq]
    rfl
  have h1' :
      (flip bind ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A))^[x.reverse.length + 1 + (x.length + 1)]
        (some { l := some .copyToBuf,
                var := ⟨M₁.tm.initialState, M₂.tm.initialState, false, false, none⟩,
                stk := combineStk x [] [] [] (fun _ => []) (fun _ => []) }) =
        some (emb₁ M₁ M₂ ein₁ eout₁ ein₂ eout₂ op
          (Turing.initList M₁.tm (x.map ein₁.symm))
          M₂.tm.initialState
          (Turing.initList M₂.tm (x.map ein₂.symm)).stk
          false false none) := by
    exact h1.trans (congrArg some hstart1)
  -- Phase 2: simulate M₁
  obtain ⟨D₁, fs₁, tmp₁, hD₁, hrun1⟩ := sim1_run M₁ M₂ ein₁ eout₁ ein₂ eout₂ op A
    M₂.tm.initialState (Turing.initList M₂.tm (x.map ein₂.symm)).stk false
    he₁.steps _ _ false none he₁.evals_in_steps
  have h12 := iter_trans ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A) h1' hrun1
  -- Phase 3: after1 (1 step)
  have hafter1 :
      ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A)
        (emb₁ M₁ M₂ ein₁ eout₁ ein₂ eout₂ op
          (Turing.haltList M₁.tm ((Computability.encodeBool b₁).map eout₁.symm))
          M₂.tm.initialState
          (Turing.initList M₂.tm (x.map ein₂.symm)).stk
          false fs₁ tmp₁) =
        some (emb₂ M₁ M₂ ein₁ eout₁ ein₂ eout₂ op
          (Turing.initList M₂.tm (x.map ein₂.symm))
          M₁.tm.initialState (fun _ => []) b₁ fs₁ tmp₁) := by
    change ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A)
      { l := some CombΛ.after1,
        var := ⟨M₁.tm.initialState, M₂.tm.initialState, false, fs₁, tmp₁⟩,
        stk := combineStk [] [] [] []
          (Turing.haltList M₁.tm ((Computability.encodeBool b₁).map eout₁.symm)).stk
          (Turing.initList M₂.tm (x.map ein₂.symm)).stk } = _
    rw [comb_step_of_ne _ _ _ _ _ _ _ A (by simp)]
    dsimp only [emb₂, embL₂, combStmt, Turing.TM2.stepAux, combineStk]
    rw [haltList_stk_eq, show Computability.encodeBool b₁ = [b₁] from rfl]
    simp only [List.map_cons, List.map_nil, Function.update_self, Equiv.apply_symm_apply,
      List.head?, List.tail, Option.map, Option.getD]
    congr 1
    dsimp only [Turing.initList]
    congr 1
    funext k
    cases k with
    | inp => simp [combineStk, Function.update]; rfl
    | out => simp [combineStk, Function.update]; rfl
    | buf => simp [combineStk, Function.update]; rfl
    | q => simp [combineStk, Function.update]; rfl
    | s1 k1 =>
      by_cases hk : k1 = M₁.tm.k₁
      · subst hk; simp [combineStk, Function.update]; rfl
      · simp [combineStk, Function.update, hk]; rfl
    | s2 k2 =>
      by_cases hk : k2 = M₂.tm.k₁
      · subst hk; simp [combineStk, Function.update]; rfl
      · simp [combineStk, Function.update, hk]; rfl
  have h123 := iter_trans ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A) h12
    ((iter_one _ _).trans hafter1)
  -- Phase 4: simulate M₂
  obtain ⟨D₂, fs₂, tmp₂, hD₂, hrun2⟩ := sim2_run M₁ M₂ ein₁ eout₁ ein₂ eout₂ op A
    M₁.tm.initialState (fun _ => []) b₁
    he₂.steps _ _ fs₁ tmp₁ he₂.evals_in_steps
  have h1234 := iter_trans ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A) h123 hrun2
  -- Phase 5: after2 (1 step)
  have hafter2 :
      ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A)
        (emb₂ M₁ M₂ ein₁ eout₁ ein₂ eout₂ op
          (Turing.haltList M₂.tm ((Computability.encodeBool b₂).map eout₂.symm))
          M₁.tm.initialState (fun _ => []) b₁ fs₂ tmp₂) =
        some (Turing.haltList (combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).tm
          (Computability.encodeBool (op b₁ b₂))) := by
    rw [show Computability.encodeBool (op b₁ b₂) = [op b₁ b₂] from rfl]
    erw [haltList_comb]
    change ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A)
      { l := some CombΛ.after2,
        var := ⟨M₁.tm.initialState, M₂.tm.initialState, b₁, fs₂, tmp₂⟩,
        stk := combineStk [] [] [] [] (fun _ => [])
          (Turing.haltList M₂.tm ((Computability.encodeBool b₂).map eout₂.symm)).stk } = _
    rw [comb_step_of_ne _ _ _ _ _ _ _ A (by simp)]
    dsimp only [combStmt, Turing.TM2.stepAux, combineStk]
    rw [haltList_stk_eq, show Computability.encodeBool b₂ = [b₂] from rfl]
    simp only [List.map_cons, List.map_nil, Function.update_self, Equiv.apply_symm_apply,
      List.head?, List.tail, Option.map, Option.getD]
    congr 1
    congr 1
    funext k
    cases k with
    | inp => simp [combineStk, Function.update]; rfl
    | out => simp [combineStk, Function.update]; rfl
    | buf => simp [combineStk, Function.update]; rfl
    | q => simp [combineStk, Function.update]; rfl
    | s1 k1 =>
      by_cases hk : k1 = M₁.tm.k₁
      · subst hk; simp [combineStk, Function.update]; rfl
      · simp [combineStk, Function.update, hk]; rfl
    | s2 k2 =>
      by_cases hk : k2 = M₂.tm.k₁
      · subst hk; simp [combineStk, Function.update]; rfl
      · simp [combineStk, Function.update, hk]; rfl
  have hfinal := iter_trans ((combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op).step A) h1234
    ((iter_one _ _).trans hafter2)
  rw [← initList_comb M₁ M₂ ein₁ eout₁ ein₂ eout₂ op x] at hfinal
  refine ⟨⟨⟨_, hfinal⟩, ?_⟩⟩
  have htot1 : total (Turing.initList M₁.tm (x.map ein₁.symm)).stk = x.length := by
    rw [total_initList, List.length_map]
  have htot2 : total (Turing.initList M₂.tm (x.map ein₂.symm)).stk = x.length := by
    rw [total_initList, List.length_map]
  rw [htot1] at hD₁
  rw [htot2] at hD₂
  have hs1 : he₁.steps ≤ t₁ := he₁.steps_le_m
  have hs2 : he₂.steps ≤ t₂ := he₂.steps_le_m
  have hb1 : D₁ ≤ t₁ * (2 * (x.length + t₁ * maxPush M₁.tm) + 5) :=
    le_trans hD₁ (Nat.mul_le_mul hs1 (by
      have := Nat.mul_le_mul_right (maxPush M₁.tm) hs1
      omega))
  have hb2 : D₂ ≤ t₂ * (2 * (x.length + t₂ * maxPush M₂.tm) + 5) :=
    le_trans hD₂ (Nat.mul_le_mul hs2 (by
      have := Nat.mul_le_mul_right (maxPush M₂.tm) hs2
      omega))
  simp only [List.length_reverse]
  omega

end CombinedMachine

/-! ### Polynomial closure theorem for any binary Boolean operation -/

open Classical in
theorem oracleP_binop (op : Bool → Bool → Bool) (A L₁ L₂ : Language Bool)
    (h₁ : L₁ ∈ PEqualNP.Library.OracleP A) (h₂ : L₂ ∈ PEqualNP.Library.OracleP A) :
    ∃ (f : List Bool → Bool) (M : OracleTM2) (ein : M.tm.Γ M.tm.k₀ ≃ Bool)
      (eout : M.tm.Γ M.tm.k₁ ≃ Bool) (p : Polynomial ℕ),
      (∀ x, op (decide (x ∈ L₁)) (decide (x ∈ L₂)) = f x) ∧
      ∀ x, Nonempty (StateTransition.EvalsToInTime (M.step A)
        (Turing.initList M.tm (x.map ein.symm))
        (some (Turing.haltList M.tm ((Computability.encodeBool (f x)).map eout.symm)))
        (p.eval x.length)) := by
  rcases h₁ with ⟨p₁, f₁, M₁, ein₁, eout₁, hf₁, he₁⟩
  rcases h₂ with ⟨p₂, f₂, M₂, ein₂, eout₂, hf₂, he₂⟩
  let M := combOracleTM2 M₁ M₂ ein₁ eout₁ ein₂ eout₂ op
  let P : Polynomial ℕ :=
    2 * Polynomial.X + Polynomial.C 4 +
      p₁ * (2 * (Polynomial.X + p₁ * Polynomial.C (maxPush M₁.tm)) + Polynomial.C 5) +
      p₂ * (2 * (Polynomial.X + p₂ * Polynomial.C (maxPush M₂.tm)) + Polynomial.C 5)
  refine ⟨fun x => op (f₁ x) (f₂ x), M, Equiv.refl Bool, Equiv.refl Bool, P, ?_, ?_⟩
  · intro x
    have h1x : decide (x ∈ L₁) = f₁ x := by
      cases hf : f₁ x
      · have hnot : x ∉ L₁ := by intro hm; have := (hf₁ x).mp hm; simp [hf] at this
        simp [hnot]
      · have hmem : x ∈ L₁ := (hf₁ x).mpr hf
        simp [hmem]
    have h2x : decide (x ∈ L₂) = f₂ x := by
      cases hf : f₂ x
      · have hnot : x ∉ L₂ := by intro hm; have := (hf₂ x).mp hm; simp [hf] at this
        simp [hnot]
      · have hmem : x ∈ L₂ := (hf₂ x).mpr hf
        simp [hmem]
    rw [h1x, h2x]
  · intro x
    obtain ⟨r₁⟩ := he₁ x
    obtain ⟨r₂⟩ := he₂ x
    have hcomb := comb_evals M₁ M₂ ein₁ eout₁ ein₂ eout₂ op A x (f₁ x) (f₂ x)
      (p₁.eval x.length) (p₂.eval x.length) r₁ r₂
    have hPeval : P.eval x.length =
        2 * x.length + 4 +
          p₁.eval x.length * (2 * (x.length + p₁.eval x.length * maxPush M₁.tm) + 5) +
          p₂.eval x.length * (2 * (x.length + p₂.eval x.length * maxPush M₂.tm) + 5) := by
      simp [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    rw [hPeval]
    dsimp only [M]
    have hmap : ∀ l : List Bool, List.map (⇑(Equiv.refl Bool).symm) l = l := fun l => by
      simp [Equiv.refl_symm]
    erw [hmap x, hmap (Computability.encodeBool (op (f₁ x) (f₂ x)))]
    exact hcomb

end OraclePBinOp

theorem t_2e6a202469ff :
    ∀ (A L₁ L₂ : Language Bool),
      L₁ ∈ PEqualNP.Library.OracleP A →
      L₂ ∈ PEqualNP.Library.OracleP A →
      L₁ ⊓ L₂ᶜ ∈ PEqualNP.Library.OracleP A := by
  intro A L₁ L₂ h₁ h₂
  obtain ⟨f, M, ein, eout, p, hf, he⟩ :=
    OraclePBinOp.oracleP_binop (fun b₁ b₂ => b₁ && !b₂) A L₁ L₂ h₁ h₂
  refine ⟨p, f, M, ein, eout, ?_, he⟩
  intro x
  have hx := hf x
  classical
  change (x ∈ L₁ ∧ x ∉ L₂) ↔ f x = true
  by_cases h1 : x ∈ L₁ <;> by_cases h2 : x ∈ L₂
  · simp [h1, h2] at hx ⊢; exact hx
  · simp [h1, h2] at hx ⊢; exact hx
  · simp [h1, h2] at hx ⊢; exact hx
  · simp [h1, h2] at hx ⊢; exact hx

#print axioms t_2e6a202469ff
