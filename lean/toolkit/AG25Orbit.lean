import Mathlib

/-!
# AG25Orbit: every 6 by 9 all-zero rectangle of the AG25 table is a symmetric image of `A` (KBL toolkit)

Created with AI assistance. Council hunt/2026-12-14-1148 (run-1146-1214), Celestia, built directly, no worker ask.

Need [P] (kbl layers/hunt/DESK.md open step Q-deskhunt-012, after hunt/2026-12-14-1052, README 2ce):
"still open: that the 1000 full 6 by 9 rectangles form one orbit is a script fact [P], not Lean, so the WLOG
`u = A` for f2a8e60e1c10 is script plus 2bo transport". This file closes that step in Lean.

English: take any six rows `S` of the pieces' table that have nine columns all zero on every row of `S`. Then
some symmetry of the table (a pair of injective maps on rows and columns keeping `z` cell for cell, 2bs's `Sym`)
sends the rows of the fixed rectangle `A = {0,1,5,6,13,23}` onto `S`, and its columns onto the nine columns of `S`.
So every such rectangle is `A` moved by a symmetry: one orbit, no script fact left.

DMP frame. COUNT: 10 six-sets contain the frame points 0, 1, 5 and have nine zero columns (decided over all
15625 triples `a, b, c`), each with a witness frame (found by orbit.py, hunt/2026-12-14-1148, checked here).
WHY-LINKS: six points are never on one line (a line has 5 points, decided), so `S` holds a non-collinear triple
`(p, q, r)`; 2ce's `frameOf_bijective` gives a symmetry sending `0, 1, 5` to `p, q, r`; pulling `S` back gives a
six-set through `0, 1, 5` with nine zero columns, which the table matches to a witness; 2bs's `determined` makes the
witness's forced extension a symmetry; composing the two finishes. TICKS: four new `decide +kernel` tables.
BREAK first: the pull-back must keep "nine zero columns", which needs the column map to be onto (`cols_image`);
and the witness map must be a symmetry, not only a map that hits the right set (`ext_sym`). The 2ce body is copied
byte for byte under a new namespace, since toolkit files compile standalone.
Break attempt on the use [R]: this gives the WLOG `u = A` for the AG25 pieces whose statements are invariant
under the symmetry; it closes no AG25 piece by itself (pieces that pin the anchors get no reduction, 2bs).
DMP reading [I]: none needed.
-/

namespace KBL.AG25O

/-- The rows' table, byte for byte as in the AG25 pieces. -/
def M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]

/-- The rows' all-zero predicate: `z i j` iff bit `j` of row `i` is `0`. -/
def z (i : Fin 25) (j : Fin 30) : Prop := (M.getD i.val 0).testBit j.val = false

instance (i : Fin 25) (j : Fin 30) : Decidable (z i j) := by unfold z; infer_instance

/-- Incidence as a Bool: point `i` is on line `j` (bit `j` of row `i` is `1`). -/
def on (i : Fin 25) (j : Fin 30) : Bool := (M.getD i.val 0).testBit j.val

theorem z_iff (i : Fin 25) (j : Fin 30) : z i j ↔ on i j = false := Iff.rfl

/-- Join table: the line through two points (`0` on the diagonal). -/
def LTt : List (List ℕ) := [[0,25,25,25,25,0,5,10,15,20,0,15,5,20,10,0,10,20,5,15,0,20,15,10,5],[25,0,25,25,25,21,1,6,11,16,11,1,16,6,21,16,1,11,21,6,6,1,21,16,11],[25,25,0,25,25,17,22,2,7,12,22,12,2,17,7,7,17,2,12,22,12,7,2,22,17],[25,25,25,0,25,13,18,23,3,8,8,23,13,3,18,23,8,18,3,13,18,13,8,3,23],[25,25,25,25,0,9,14,19,24,4,19,9,24,14,4,14,24,9,19,4,24,19,14,9,4],[0,21,17,13,9,0,26,26,26,26,0,9,13,17,21,0,17,9,21,13,0,13,21,9,17],[5,1,22,18,14,26,0,26,26,26,22,1,5,14,18,14,1,18,5,22,18,1,14,22,5],[10,6,2,23,19,26,26,0,26,26,19,23,2,6,10,23,10,2,19,6,6,19,2,10,23],[15,11,7,3,24,26,26,26,0,26,11,15,24,3,7,7,24,11,3,15,24,7,15,3,11],[20,16,12,8,4,26,26,26,26,0,8,12,16,20,4,16,8,20,12,4,12,20,8,16,4],[0,11,22,8,19,0,22,19,11,8,0,27,27,27,27,0,8,11,19,22,0,19,8,22,11],[15,1,12,23,9,9,1,23,15,12,27,0,27,27,27,23,1,9,12,15,12,1,15,9,23],[5,16,2,13,24,13,5,2,24,16,27,27,0,27,27,16,24,2,5,13,24,13,2,16,5],[20,6,17,3,14,17,14,6,3,20,27,27,27,0,27,14,17,20,3,6,6,20,14,3,17],[10,21,7,18,4,21,18,10,7,4,27,27,27,27,0,7,10,18,21,4,18,7,21,10,4],[0,16,7,23,14,0,14,23,7,16,0,23,16,14,7,0,28,28,28,28,0,7,14,16,23],[10,1,17,8,24,17,1,10,24,8,8,1,24,17,10,28,0,28,28,28,24,1,8,10,17],[20,11,2,18,9,9,18,2,11,20,11,9,2,20,18,28,28,0,28,28,18,20,2,9,11],[5,21,12,3,19,21,5,19,3,12,19,12,5,3,21,28,28,28,0,28,12,19,21,3,5],[15,6,22,13,4,13,22,6,15,4,22,15,13,6,4,28,28,28,28,0,6,13,15,22,4],[0,6,12,18,24,0,18,6,24,12,0,12,24,6,18,0,24,18,12,6,0,29,29,29,29],[20,1,7,13,19,13,1,19,7,20,19,1,13,20,7,7,1,20,19,13,29,0,29,29,29],[15,21,2,8,14,21,14,2,15,8,8,15,2,14,21,14,8,2,21,15,29,29,0,29,29],[10,16,22,3,9,9,22,10,3,16,22,9,16,3,10,16,10,9,3,22,29,29,29,0,29],[5,11,17,23,4,17,5,23,11,4,11,23,5,17,4,23,17,11,5,4,29,29,29,29,0]]
/-- Meet table: the common point of two lines (`0` if none). -/
def MTt : List (List ℕ) := [[0,0,0,0,0,0,20,15,10,5,0,10,20,5,15,0,15,5,20,10,0,5,10,15,20,0,5,10,15,20],[0,0,0,0,0,6,1,21,16,11,16,1,11,21,6,11,1,16,6,21,21,1,6,11,16,1,6,11,16,21],[0,0,0,0,0,12,7,2,22,17,7,17,2,12,22,22,12,2,17,7,17,22,2,7,12,2,7,12,17,22],[0,0,0,0,0,18,13,8,3,23,23,8,18,3,13,8,23,13,3,18,13,18,23,3,8,3,8,13,18,23],[0,0,0,0,0,24,19,14,9,4,14,24,9,19,4,19,9,24,14,4,9,14,19,24,4,4,9,14,19,24],[0,6,12,18,24,0,0,0,0,0,0,24,18,12,6,0,12,24,6,18,0,18,6,24,12,0,6,12,18,24],[20,1,7,13,19,0,0,0,0,0,7,1,20,19,13,19,1,13,20,7,13,1,19,7,20,1,7,13,19,20],[15,21,2,8,14,0,0,0,0,0,14,8,2,21,15,8,15,2,14,21,21,14,2,15,8,2,8,14,15,21],[10,16,22,3,9,0,0,0,0,0,16,10,9,3,22,22,9,16,3,10,9,22,10,3,16,3,9,10,16,22],[5,11,17,23,4,0,0,0,0,0,23,17,11,5,4,11,23,5,17,4,17,5,23,11,4,4,5,11,17,23],[0,16,7,23,14,0,7,14,16,23,0,0,0,0,0,0,23,16,14,7,0,14,23,7,16,0,7,14,16,23],[10,1,17,8,24,24,1,8,10,17,0,0,0,0,0,8,1,24,17,10,17,1,10,24,8,1,8,10,17,24],[20,11,2,18,9,18,20,2,9,11,0,0,0,0,0,11,9,2,20,18,9,18,2,11,20,2,9,11,18,20],[5,21,12,3,19,12,19,21,3,5,0,0,0,0,0,19,12,5,3,21,21,5,19,3,12,3,5,12,19,21],[15,6,22,13,4,6,13,15,22,4,0,0,0,0,0,22,15,13,6,4,13,22,6,15,4,4,6,13,15,22],[0,11,22,8,19,0,19,8,22,11,0,8,11,19,22,0,0,0,0,0,0,22,19,11,8,0,8,11,19,22],[15,1,12,23,9,12,1,15,9,23,23,1,9,12,15,0,0,0,0,0,9,1,23,15,12,1,9,12,15,23],[5,16,2,13,24,24,13,2,16,5,16,24,2,5,13,0,0,0,0,0,13,5,2,24,16,2,5,13,16,24],[20,6,17,3,14,6,20,14,3,17,14,17,20,3,6,0,0,0,0,0,17,14,6,3,20,3,6,14,17,20],[10,21,7,18,4,18,7,21,10,4,7,10,18,21,4,0,0,0,0,0,21,18,10,7,4,4,7,10,18,21],[0,21,17,13,9,0,13,21,9,17,0,17,9,21,13,0,9,13,17,21,0,0,0,0,0,0,9,13,17,21],[5,1,22,18,14,18,1,14,22,5,14,1,18,5,22,22,1,5,14,18,0,0,0,0,0,1,5,14,18,22],[10,6,2,23,19,6,19,2,10,23,23,10,2,19,6,19,23,2,6,10,0,0,0,0,0,2,6,10,19,23],[15,11,7,3,24,24,7,15,3,11,7,24,11,3,15,11,15,24,3,7,0,0,0,0,0,3,7,11,15,24],[20,16,12,8,4,12,20,8,16,4,16,8,20,12,4,8,12,16,20,4,0,0,0,0,0,4,8,12,16,20],[0,1,2,3,4,0,1,2,3,4,0,1,2,3,4,0,1,2,3,4,0,1,2,3,4,0,0,0,0,0],[5,6,7,8,9,6,7,8,9,5,7,8,9,5,6,8,9,5,6,7,9,5,6,7,8,0,0,0,0,0],[10,11,12,13,14,12,13,14,10,11,14,10,11,12,13,11,12,13,14,10,13,14,10,11,12,0,0,0,0,0],[15,16,17,18,19,18,19,15,16,17,16,17,18,19,15,19,15,16,17,18,17,18,19,15,16,0,0,0,0,0],[20,21,22,23,24,24,20,21,22,23,23,24,20,21,22,22,23,24,20,21,21,22,23,24,20,0,0,0,0,0]]
/-- Parallel table: the line through point `p` missing line `l` (or `l` itself if `p` is on it). -/
def PTt : List (List ℕ) := [[0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,15,15,20,20,20,20,20,25,25,25,25,25],[1,1,1,1,1,6,6,6,6,6,11,11,11,11,11,16,16,16,16,16,21,21,21,21,21,25,25,25,25,25],[2,2,2,2,2,7,7,7,7,7,12,12,12,12,12,17,17,17,17,17,22,22,22,22,22,25,25,25,25,25],[3,3,3,3,3,8,8,8,8,8,13,13,13,13,13,18,18,18,18,18,23,23,23,23,23,25,25,25,25,25],[4,4,4,4,4,9,9,9,9,9,14,14,14,14,14,19,19,19,19,19,24,24,24,24,24,25,25,25,25,25],[0,0,0,0,0,9,9,9,9,9,13,13,13,13,13,17,17,17,17,17,21,21,21,21,21,26,26,26,26,26],[1,1,1,1,1,5,5,5,5,5,14,14,14,14,14,18,18,18,18,18,22,22,22,22,22,26,26,26,26,26],[2,2,2,2,2,6,6,6,6,6,10,10,10,10,10,19,19,19,19,19,23,23,23,23,23,26,26,26,26,26],[3,3,3,3,3,7,7,7,7,7,11,11,11,11,11,15,15,15,15,15,24,24,24,24,24,26,26,26,26,26],[4,4,4,4,4,8,8,8,8,8,12,12,12,12,12,16,16,16,16,16,20,20,20,20,20,26,26,26,26,26],[0,0,0,0,0,8,8,8,8,8,11,11,11,11,11,19,19,19,19,19,22,22,22,22,22,27,27,27,27,27],[1,1,1,1,1,9,9,9,9,9,12,12,12,12,12,15,15,15,15,15,23,23,23,23,23,27,27,27,27,27],[2,2,2,2,2,5,5,5,5,5,13,13,13,13,13,16,16,16,16,16,24,24,24,24,24,27,27,27,27,27],[3,3,3,3,3,6,6,6,6,6,14,14,14,14,14,17,17,17,17,17,20,20,20,20,20,27,27,27,27,27],[4,4,4,4,4,7,7,7,7,7,10,10,10,10,10,18,18,18,18,18,21,21,21,21,21,27,27,27,27,27],[0,0,0,0,0,7,7,7,7,7,14,14,14,14,14,16,16,16,16,16,23,23,23,23,23,28,28,28,28,28],[1,1,1,1,1,8,8,8,8,8,10,10,10,10,10,17,17,17,17,17,24,24,24,24,24,28,28,28,28,28],[2,2,2,2,2,9,9,9,9,9,11,11,11,11,11,18,18,18,18,18,20,20,20,20,20,28,28,28,28,28],[3,3,3,3,3,5,5,5,5,5,12,12,12,12,12,19,19,19,19,19,21,21,21,21,21,28,28,28,28,28],[4,4,4,4,4,6,6,6,6,6,13,13,13,13,13,15,15,15,15,15,22,22,22,22,22,28,28,28,28,28],[0,0,0,0,0,6,6,6,6,6,12,12,12,12,12,18,18,18,18,18,24,24,24,24,24,29,29,29,29,29],[1,1,1,1,1,7,7,7,7,7,13,13,13,13,13,19,19,19,19,19,20,20,20,20,20,29,29,29,29,29],[2,2,2,2,2,8,8,8,8,8,14,14,14,14,14,15,15,15,15,15,21,21,21,21,21,29,29,29,29,29],[3,3,3,3,3,9,9,9,9,9,10,10,10,10,10,16,16,16,16,16,22,22,22,22,22,29,29,29,29,29],[4,4,4,4,4,5,5,5,5,5,11,11,11,11,11,17,17,17,17,17,23,23,23,23,23,29,29,29,29,29]]

def lt (p q : Fin 25) : Fin 30 := ⟨((LTt.getD p.val []).getD q.val 0) % 30, Nat.mod_lt _ (by norm_num)⟩
def mt (l m : Fin 30) : Fin 25 := ⟨((MTt.getD l.val []).getD m.val 0) % 25, Nat.mod_lt _ (by norm_num)⟩
def pt (p : Fin 25) (l : Fin 30) : Fin 30 := ⟨((PTt.getD p.val []).getD l.val 0) % 30, Nat.mod_lt _ (by norm_num)⟩

/-- Two distinct points lie on exactly the line `lt p q` together. -/
theorem join_unique : ∀ p q : Fin 25, p ≠ q → ∀ l : Fin 30, on p l = true → on q l = true → l = lt p q := by
  decide +kernel

/-- Two distinct lines share at most the point `mt l m`. -/
theorem meet_unique : ∀ l m : Fin 30, l ≠ m → ∀ i : Fin 25, on i l = true → on i m = true → i = mt l m := by
  decide +kernel

/-- Through a point off a line, `pt p l` is the only line missing it (tested at `mt l m`, enough by
`meet_unique`). -/
theorem par_unique : ∀ (p : Fin 25) (l m : Fin 30), on p l = false → on p m = true →
    (on (mt l m) l = false ∨ on (mt l m) m = false) → m = pt p l := by
  decide +kernel

/-- One derivation step: a line through two known points, a point on two known lines, or the line through a
known point missing a known line. -/
inductive Step where
  | join (p q : Fin 25) (l : Fin 30)
  | meet (l m : Fin 30) (p : Fin 25)
  | par (p : Fin 25) (l m : Fin 30)

/-- Which points and lines are known. -/
abbrev K := (Fin 25 → Bool) × (Fin 30 → Bool)
/-- The forced images so far. -/
abbrev V := (Fin 25 → Fin 25) × (Fin 30 → Fin 30)

def stepK (k : K) : Step → K
  | .join _ _ l => (k.1, Function.update k.2 l true)
  | .meet _ _ p => (Function.update k.1 p true, k.2)
  | .par _ _ m => (k.1, Function.update k.2 m true)

def stepV (v : V) : Step → V
  | .join p q l => (v.1, Function.update v.2 l (lt (v.1 p) (v.1 q)))
  | .meet l m p => (Function.update v.1 p (mt (v.2 l) (v.2 m)), v.2)
  | .par p l m => (v.1, Function.update v.2 m (pt (v.1 p) (v.2 l)))

/-- A step is valid on the source side: its inputs are known and its incidences hold in the table. -/
def validK (k : K) : Step → Bool
  | .join p q l => k.1 p && k.1 q && decide (p ≠ q) && on p l && on q l
  | .meet l m p => k.2 l && k.2 m && decide (l ≠ m) && on p l && on p m
  | .par p l m => k.1 p && k.2 l && !on p l && on p m &&
      (List.finRange 25).all (fun i => !(on i m && on i l))

def validAll : K → List Step → Bool
  | _, [] => true
  | k, x :: xs => validK k x && validAll (stepK k x) xs

def foldK (k : K) (xs : List Step) : K := xs.foldl stepK k
def foldV (v : V) (xs : List Step) : V := xs.foldl stepV v

/-- A symmetry: injective on rows and columns, keeping `z` cell for cell. -/
def Sym (σ : Fin 25 → Fin 25) (τ : Fin 30 → Fin 30) : Prop :=
  Function.Injective σ ∧ Function.Injective τ ∧ ∀ i j, z (σ i) (τ j) ↔ z i j

theorem on_iff {σ : Fin 25 → Fin 25} {τ : Fin 30 → Fin 30} (h : Sym σ τ) (i : Fin 25) (j : Fin 30) :
    on (σ i) (τ j) = on i j := by
  have h' : on (σ i) (τ j) = false ↔ on i j = false := h.2.2 i j
  cases h1 : on (σ i) (τ j) <;> cases h2 : on i j <;> simp_all

/-- The known images agree with the symmetry. -/
def Sound (σ : Fin 25 → Fin 25) (τ : Fin 30 → Fin 30) (k : K) (v : V) : Prop :=
  (∀ p, k.1 p = true → σ p = v.1 p) ∧ (∀ l, k.2 l = true → τ l = v.2 l)

theorem step_sound {σ : Fin 25 → Fin 25} {τ : Fin 30 → Fin 30} (h : Sym σ τ) (k : K) (v : V) (x : Step)
    (hs : Sound σ τ k v) (hv : validK k x = true) : Sound σ τ (stepK k x) (stepV v x) := by
  obtain ⟨hP, hL⟩ := hs
  cases x with
  | join p q l =>
    simp only [validK, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨⟨⟨hp, hq⟩, hpq⟩, hpl⟩, hql⟩ := hv
    refine ⟨hP, ?_⟩
    intro l' hl'
    simp only [stepK, stepV] at hl' ⊢
    by_cases e : l' = l
    · rw [e, Function.update_self, ← hP p hp, ← hP q hq]
      exact join_unique (σ p) (σ q) (fun e' => hpq (h.1 e')) (τ l)
        (by rw [on_iff h]; exact hpl) (by rw [on_iff h]; exact hql)
    · rw [Function.update_of_ne e] at hl' ⊢
      exact hL l' hl'
  | meet l m p =>
    simp only [validK, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨⟨⟨hl, hm⟩, hlm⟩, hpl⟩, hpm⟩ := hv
    refine ⟨?_, hL⟩
    intro p' hp'
    simp only [stepK, stepV] at hp' ⊢
    by_cases e : p' = p
    · rw [e, Function.update_self, ← hL l hl, ← hL m hm]
      exact meet_unique (τ l) (τ m) (fun e' => hlm (h.2.1 e')) (σ p)
        (by rw [on_iff h]; exact hpl) (by rw [on_iff h]; exact hpm)
    · rw [Function.update_of_ne e] at hp' ⊢
      exact hP p' hp'
  | par p l m =>
    simp only [validK, Bool.and_eq_true] at hv
    obtain ⟨⟨⟨⟨hp, hl⟩, hpl⟩, hpm⟩, hall⟩ := hv
    have hpl' : on p l = false := by simpa using hpl
    rw [List.all_eq_true] at hall
    refine ⟨hP, ?_⟩
    intro m' hm'
    simp only [stepK, stepV] at hm' ⊢
    by_cases e : m' = m
    · rw [e, Function.update_self, ← hP p hp, ← hL l hl]
      obtain ⟨i', hi'⟩ := (Finite.injective_iff_surjective.1 h.1) (mt (τ l) (τ m))
      refine par_unique (σ p) (τ l) (τ m) (by rw [on_iff h]; exact hpl') (by rw [on_iff h]; exact hpm) ?_
      rw [← hi', on_iff h, on_iff h]
      have hx := hall i' (List.mem_finRange i')
      cases h1 : on i' l <;> cases h2 : on i' m <;> simp [h1, h2] at hx ⊢
    · rw [Function.update_of_ne e] at hm' ⊢
      exact hL m' hm'

theorem fold_sound {σ : Fin 25 → Fin 25} {τ : Fin 30 → Fin 30} (h : Sym σ τ) :
    ∀ (xs : List Step) (k : K) (v : V), Sound σ τ k v → validAll k xs = true →
      Sound σ τ (foldK k xs) (foldV v xs)
  | [], _, _, hs, _ => hs
  | x :: xs, k, v, hs, hv => by
    simp only [validAll, Bool.and_eq_true] at hv
    exact fold_sound h xs (stepK k x) (stepV v x) (step_sound h k v x hs hv.1) hv.2

/-- Known at the start: the points `0`, `1`, `5` (`(0,0)`, `(0,1)`, `(1,0)` in the labels `5 x + y`). -/
def initK : K := (fun i => decide (i = 0) || decide (i = 1) || decide (i = 5), fun _ => false)
def initV (f0 f1 f5 : Fin 25) : V := (fun i => if i = 0 then f0 else if i = 1 then f1 else f5, fun _ => 0)

theorem init_sound (σ : Fin 25 → Fin 25) (τ : Fin 30 → Fin 30) :
    Sound σ τ initK (initV (σ 0) (σ 1) (σ 5)) := by
  refine ⟨?_, fun l hl => by simp [initK] at hl⟩
  intro p hp
  simp only [initK, Bool.or_eq_true, decide_eq_true_eq] at hp
  rcases hp with (rfl | rfl) | rfl <;> simp [initV]

/-- The derivation, found by a script (`cert.py`, hunt/2026-12-14-0402) and checked below. -/
def cert : List Step := [.join 0 1 25, .join 0 5 0, .join 1 5 21, .par 0 21 20, .par 1 0 1, .meet 1 20 21, .join 5 21 13, .meet 13 25 3, .par 0 13 10, .meet 1 10 16, .meet 10 21 14, .join 3 14 18, .join 3 16 8, .join 5 16 17, .join 14 21 7, .meet 0 7 15, .meet 0 8 10, .meet 0 18 20, .meet 1 18 6, .meet 7 17 2, .meet 8 20 9, .meet 8 21 22, .meet 17 20 13, .meet 18 20 17, .join 0 6 5, .join 0 22 15, .join 1 9 16, .join 1 10 11, .join 1 13 6, .join 2 6 22, .join 2 9 12, .join 2 17 2, .join 3 13 3, .join 3 15 23, .join 5 6 26, .join 5 17 9, .join 6 13 14, .join 9 14 4, .join 10 13 27, .join 10 21 19, .join 15 16 28, .join 16 20 24, .join 20 21 29, .meet 1 9 11, .meet 2 5 12, .meet 2 6 7, .meet 3 5 18, .meet 3 7 8, .meet 3 9 23, .meet 4 5 24, .meet 4 6 19, .meet 4 9 4]

theorem cert_valid : validAll initK cert = true := by decide +kernel
theorem cert_total : ∀ p : Fin 25, (foldK initK cert).1 p = true := by decide +kernel
theorem cert_total_L : ∀ l : Fin 30, (foldK initK cert).2 l = true := by decide +kernel

/-- The forced extension of the images of `0`, `1`, `5`. -/
def ext (f0 f1 f5 : Fin 25) : Fin 25 → Fin 25 := (foldV (initV f0 f1 f5) cert).1
def extL (f0 f1 f5 : Fin 25) : Fin 30 → Fin 30 := (foldV (initV f0 f1 f5) cert).2

/-- Every symmetry is the forced extension of where it sends `0`, `1`, `5` (rows and columns). -/
theorem determined {σ : Fin 25 → Fin 25} {τ : Fin 30 → Fin 30} (h : Sym σ τ) :
    (∀ i, σ i = ext (σ 0) (σ 1) (σ 5) i) ∧ ∀ j, τ j = extL (σ 0) (σ 1) (σ 5) j :=
  let hs := fold_sound h cert initK _ (init_sound σ τ) cert_valid
  ⟨fun i => hs.1 i (cert_total i), fun j => hs.2 j (cert_total_L j)⟩

/-- Two symmetries that agree on `0`, `1`, `5` are equal. -/
theorem sym_determined {σ σ' : Fin 25 → Fin 25} {τ τ' : Fin 30 → Fin 30} (h : Sym σ τ) (h' : Sym σ' τ')
    (e0 : σ 0 = σ' 0) (e1 : σ 1 = σ' 1) (e5 : σ 5 = σ' 5) : σ = σ' ∧ τ = τ' := by
  refine ⟨funext fun i => ?_, funext fun j => ?_⟩
  · rw [(determined h).1 i, (determined h').1 i, e0, e1, e5]
  · rw [(determined h).2 j, (determined h').2 j, e0, e1, e5]

/-- Point set of the pieces' fixed rectangle `A` (as in 2bq). -/
def A1 : List ℕ := [0,1,5,6,13,23]
/-- Points of the six anchors `(2,18),(11,7),(12,12),(14,24),(17,27),(20,9)` (as in 2bq). -/
def anchorPts : List ℕ := [2,11,12,14,17,20]

theorem ext_frame_id : (∀ i : Fin 25, ext 0 1 5 i = i) ∧ ∀ j : Fin 30, extL 0 1 5 j = j := by
  decide +kernel

/-- Bool form of "keeps `A`'s points and the anchor points": each point of the list goes into the list. -/
def keepsB (f0 f1 f5 : Fin 25) : Bool :=
  (List.finRange 25).all (fun i => !(A1.contains i.val) || A1.contains (ext f0 f1 f5 i).val) &&
  (List.finRange 25).all (fun i => !(anchorPts.contains i.val) || anchorPts.contains (ext f0 f1 f5 i).val)

/-- Among frame images inside `A`, only the identity frame extends to a map keeping `A` and the anchors. -/
theorem ext_keeps_only_id : ∀ f0 f1 f5 : Fin 25, A1.contains f0.val = true → A1.contains f1.val = true →
    A1.contains f5.val = true → keepsB f0 f1 f5 = true → f0 = 0 ∧ f1 = 1 ∧ f5 = 5 := by
  decide +kernel

theorem all_imp (P Q : Fin 25 → Bool) (h : ∀ i, P i = true → Q i = true) :
    (List.finRange 25).all (fun i => !(P i) || Q i) = true := by
  rw [List.all_eq_true]
  intro i _
  cases hp : P i
  · rfl
  · simp [h i hp]

theorem contains_of_mem {l : List ℕ} {a : ℕ} (h : a ∈ l) : l.contains a = true := by
  exact List.contains_iff_mem.2 h

theorem mem_of_contains {l : List ℕ} {a : ℕ} (h : l.contains a = true) : a ∈ l := by
  exact List.contains_iff_mem.1 h

/-- 2bq's trivial stabilizer for EVERY symmetry: keeping `A`'s points and the anchor points (as sets) forces
the identity on rows and columns. -/
theorem sym_keeps_A_anchor_trivial {σ : Fin 25 → Fin 25} {τ : Fin 30 → Fin 30} (h : Sym σ τ)
    (hA : ∀ i : Fin 25, i.val ∈ A1 → (σ i).val ∈ A1)
    (hN : ∀ i : Fin 25, i.val ∈ anchorPts → (σ i).val ∈ anchorPts) :
    (∀ i, σ i = i) ∧ ∀ j, τ j = j := by
  obtain ⟨eP, eL⟩ := determined h
  have k1 : (List.finRange 25).all
      (fun i => !(A1.contains i.val) || A1.contains (ext (σ 0) (σ 1) (σ 5) i).val) = true :=
    all_imp (fun i => A1.contains i.val) (fun i => A1.contains (ext (σ 0) (σ 1) (σ 5) i).val)
      (fun i hi => by rw [← eP i]; exact contains_of_mem (hA i (mem_of_contains hi)))
  have k2 : (List.finRange 25).all
      (fun i => !(anchorPts.contains i.val) || anchorPts.contains (ext (σ 0) (σ 1) (σ 5) i).val) = true :=
    all_imp (fun i => anchorPts.contains i.val) (fun i => anchorPts.contains (ext (σ 0) (σ 1) (σ 5) i).val)
      (fun i hi => by rw [← eP i]; exact contains_of_mem (hN i (mem_of_contains hi)))
  have hk : keepsB (σ 0) (σ 1) (σ 5) = true := by
    simp only [keepsB, k1, k2, Bool.and_self]
  obtain ⟨e0, e1, e5⟩ := ext_keeps_only_id (σ 0) (σ 1) (σ 5)
    (contains_of_mem (hA 0 (by decide))) (contains_of_mem (hA 1 (by decide)))
    (contains_of_mem (hA 5 (by decide))) hk
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rw [eP i, e0, e1, e5]; exact ext_frame_id.1 i
  · rw [eL j, e0, e1, e5]; exact ext_frame_id.2 j


/-! ## The count (new in this file) -/

/-- Point tables of the five generators, byte for byte from 2bo (`AG25Collineation.lean`). -/

def gPt : List (List ℕ) :=
  [[5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,0,1,2,3,4],
    [1,2,3,4,0,6,7,8,9,5,11,12,13,14,10,16,17,18,19,15,21,22,23,24,20],
    [0,1,2,3,4,10,11,12,13,14,20,21,22,23,24,5,6,7,8,9,15,16,17,18,19],
    [0,5,10,15,20,1,6,11,16,21,2,7,12,17,22,3,8,13,18,23,4,9,14,19,24],
    [0,6,12,18,24,5,11,17,23,4,10,16,22,3,9,15,21,2,8,14,20,1,7,13,19]]

/-- Line tables of the five generators (line `j` = column `j`). -/
def gLt : List (List ℕ) :=
  [[0,1,2,3,4,9,5,6,7,8,13,14,10,11,12,17,18,19,15,16,21,22,23,24,20,26,27,28,29,25],
    [1,2,3,4,0,6,7,8,9,5,11,12,13,14,10,16,17,18,19,15,21,22,23,24,20,25,26,27,28,29],
    [0,1,2,3,4,15,16,17,18,19,5,6,7,8,9,20,21,22,23,24,10,11,12,13,14,25,27,29,26,28],
    [25,26,27,28,29,5,9,8,7,6,15,17,19,16,18,10,13,11,14,12,20,21,22,23,24,0,1,2,3,4],
    [0,1,2,3,4,15,18,16,19,17,20,22,24,21,23,10,14,13,12,11,25,26,27,28,29,5,9,8,7,6]]

def gP (g : Fin 5) (i : Fin 25) : Fin 25 :=
  ⟨((gPt.getD g.val []).getD i.val 0) % 25, Nat.mod_lt _ (by norm_num)⟩

def gL (g : Fin 5) (j : Fin 30) : Fin 30 :=
  ⟨((gLt.getD g.val []).getD j.val 0) % 30, Nat.mod_lt _ (by norm_num)⟩


theorem gen_preserves : ∀ (g : Fin 5) (i : Fin 25) (j : Fin 30), z (gP g i) (gL g j) ↔ z i j := by
  decide +kernel

theorem gen_injective : ∀ g : Fin 5, Function.Injective (gP g) ∧ Function.Injective (gL g) := by
  intro g
  refine ⟨?_, ?_⟩
  · revert g; decide +kernel
  · revert g; decide +kernel

def wordP (w : List (Fin 5)) (i : Fin 25) : Fin 25 := w.foldr gP i
def wordL (w : List (Fin 5)) (j : Fin 30) : Fin 30 := w.foldr gL j

theorem word_preserves (w : List (Fin 5)) (i : Fin 25) (j : Fin 30) :
    z (wordP w i) (wordL w j) ↔ z i j := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    show z (gP g (wordP w i)) (gL g (wordL w j)) ↔ z i j
    rw [gen_preserves]; exact ih

theorem wordP_injective (w : List (Fin 5)) : Function.Injective (wordP w) := by
  induction w with
  | nil => exact fun _ _ h => h
  | cons g w ih => exact fun a b h => ih ((gen_injective g).1 h)

theorem wordL_injective (w : List (Fin 5)) : Function.Injective (wordL w) := by
  induction w with
  | nil => exact fun _ _ h => h
  | cons g w ih => exact fun a b h => ih ((gen_injective g).2 h)

theorem wordP_append (u v : List (Fin 5)) (i : Fin 25) : wordP (u ++ v) i = wordP u (wordP v i) := by
  simp [wordP, List.foldr_append]

theorem word_sym (w : List (Fin 5)) : Sym (wordP w) (wordL w) :=
  ⟨wordP_injective w, wordL_injective w, word_preserves w⟩

/-- Three points on one line. -/
def col (p q r : Fin 25) : Bool := (List.finRange 30).any (fun l => on p l && on q l && on r l)

theorem col_iff (p q r : Fin 25) : col p q r = true ↔ ∃ l, on p l = true ∧ on q l = true ∧ on r l = true := by
  simp [col, List.any_eq_true, Bool.and_eq_true, and_assoc]

/-- Symmetries carry collinearity both ways. -/
theorem col_sym {σ : Fin 25 → Fin 25} {τ : Fin 30 → Fin 30} (h : Sym σ τ) (p q r : Fin 25) :
    col (σ p) (σ q) (σ r) = col p q r := by
  have hτ : Function.Surjective τ := Finite.injective_iff_surjective.1 h.2.1
  apply Bool.eq_iff_iff.2
  rw [col_iff, col_iff]
  constructor
  · rintro ⟨l', h1, h2, h3⟩
    obtain ⟨l, rfl⟩ := hτ l'
    exact ⟨l, by rwa [on_iff h] at h1, by rwa [on_iff h] at h2, by rwa [on_iff h] at h3⟩
  · rintro ⟨l, h1, h2, h3⟩
    exact ⟨τ l, by rw [on_iff h]; exact h1, by rw [on_iff h]; exact h2, by rw [on_iff h]; exact h3⟩

theorem frame_noncol : col 0 1 5 = false := by decide +kernel

/-- Pair words, indexed `25 * p + q` (script BFS, checked below). -/
def pairTab : List (List (Fin 5)) := [[],[],[3,2,3],[3,2,2,2,3],[3,2,2,3],[3],[4],[3,2,4],[3,4,2,4],[3,2,2,4],[2,3],[2,4],[4,3,2,3],[3,4,3,2,4],[2,3,2,2,4],[2,2,2,3],[4,2,4],[4,3,2,4],[4,3,2,2,2,3],[2,4,3,2,2,3],[2,2,3],[2,2,4],[2,4,3,2,3],[4,3,4,2,4],[4,3,2,2,3],[3,0,2,2,3],[],[1],[3,0,2,3],[3,0,2,2,2,3],[3,0,2,2,4],[3,0],[1,4],[3,4,4,0],[3,4,4,4,0],[2,3,0,2,2,4],[2,3,0],[2,1,4],[2,3,4,4,0],[2,3,4,4,4,0],[2,1,4,3,2,2,3],[2,2,2,3,0],[1,4,2,4],[1,4,3,2,4],[1,4,3,2,2,2,3],[1,4,3,2,2,3],[2,2,3,0],[2,2,1,4],[2,2,3,4,4,0],[1,4,3,4,2,4],[3,2,0,2,2,3],[3,2,0,2,3],[],[1,1],[3,2,3,1],[3,4,2,4,0],[3,2,4,4,0],[3,0,0],[1,1,4],[3,2,4,0],[2,3,4,2,4,0],[2,3,2,4,4,0],[2,3,0,0],[2,1,1,4],[2,3,2,4,0],[2,2,2,3,4,2,4,0],[4,4,3,2,0,2,3,0],[2,2,2,3,0,0],[4,4,1,4,1],[1,1,4,3,2,4],[2,2,3,4,2,4,0],[2,2,3,2,4,4,0],[2,2,3,0,0],[2,2,1,1,4],[2,2,3,2,4,0],[3,0,2,3,1],[3,2,2,2,3,1],[3,2,2,3,1,1],[],[1,1,1],[3,0,2,4,0],[3,4,0,2,4,0],[3,2,2,4,0,0],[3,0,0,0],[1,1,1,4],[2,3,0,2,4,0],[2,3,4,0,2,4,0],[2,3,2,2,4,0,0],[2,3,0,0,0],[4,1,4,1,1],[4,3,4,1,4,1],[2,4,3,1,4,2,4,1],[4,1,4,3,2,0,2,3],[2,2,2,3,0,0,0],[4,2,1,1,4,1],[4,2,3,4,4,1,0],[4,3,1,4,2,4,1],[4,3,2,2,4,3,0,0],[2,2,3,0,0,0],[2,4,1,4,1,1],[1,1,1,1],[3,2,3,1,1],[3,2,2,0,2,3],[3,2,2,3,1],[],[3,4,2,0,0],[3,2,4,0,0],[3,4,2,4,0,0],[3,2,2,4,0],[3,2,0,0],[2,3,4,2,0,0],[2,3,2,4,0,0],[2,3,4,2,4,0,0],[2,3,2,2,4,0],[2,3,2,0,0],[4,2,1,4,1,1,1],[4,3,2,4,1,0],[2,4,3,4,4,4,1,0],[2,4,3,2,2,3,1,0],[2,2,2,3,2,0,0],[2,2,3,4,2,0,0],[2,2,3,2,4,0,0],[4,3,4,4,4,1,0],[4,3,2,2,3,1,0],[2,2,3,2,0,0],[0,2,2,3],[0,2,2,4],[4,4,3,2,3,0],[4,3,1,4,2,4],[4,3,2,2,3,0],[],[0],[3,2,3,0],[3,2,2,2,3,0],[3,2,2,3,0],[3,1],[4,0],[3,2,1,4],[3,1,4,2,4],[3,2,2,1,4],[0,2,3],[4,4,0],[4,3,2,3,0],[3,1,4,3,2,4],[0,2,3,2,2,4],[0,2,2,2,3],[4,4,4,0],[4,3,2,1,4],[4,3,2,2,2,3,0],[4,4,3,2,2,3,0],[4,3,0,2,2,3],[0,2,2,3,0],[2,4,4,1,0],[4,2,3,4,4,0],[4,3,4,4,4,0],[3,0,2,2,3,0],[],[1,0],[3,0,2,3,0],[3,0,2,2,2,3,0],[3,2,4,4,1,0],[3,1,0],[4,1],[3,4,1,4],[3,4,2,1,4],[3,4,2,3,4,4,0],[0,2,3,0],[4,1,4],[4,3,0,2,3],[3,4,3,4,4,0],[3,4,3,4,4,4,0],[0,2,2,2,3,0],[4,2,1,4],[4,3,4,4,0],[4,3,0,2,2,2,3],[1,4,3,4,4,4,0],[1,4,3,0,2,2,3],[0,2,2,3,0,0],[2,4,1,4,1],[2,4,3,2,3,1,0],[3,2,0,2,2,3,0],[3,2,0,2,3,0],[],[1,1,0],[3,2,3,1,0],[3,4,4,1,4],[3,2,4,1,4],[3,1,0,0],[1,4,1],[3,2,4,1],[3,4,3,4,1,4],[0,2,3,2,4,4,0],[0,2,3,0,0],[1,4,1,4],[0,2,3,2,4,0],[2,4,3,4,4,1,4],[3,4,3,4,2,1,4],[0,2,2,2,3,0,0],[4,2,4,1,1],[1,4,3,4,4,0],[2,4,3,0,2,3,1],[2,3,4,3,0,2,4,0],[4,4,3,2,2,4,0,0],[0,2,2,3,0,0,0],[2,1,4,1,4,1],[3,0,2,3,1,0],[3,2,2,2,3,1,0],[3,2,2,3,1,1,0],[],[1,1,1,0],[3,4,4,1,0],[3,4,2,4,1],[3,2,2,4,1,0],[3,1,0,0,0],[1,1,4,1],[0,2,3,0,2,4,0],[3,4,3,1,4,1,4],[3,4,2,3,4,1,4],[0,2,3,0,0,0],[2,4,1,1,1],[1,1,4,3,4,4,0],[2,4,3,4,0,2,4,0],[2,4,3,2,2,3,1,1],[0,2,2,2,3,0,0,0],[1,4,2,4,1,1],[2,2,4,1,1,1,1],[4,2,3,2,4,1,0],[4,3,4,2,1,4,1],[4,3,2,2,3,1,0,0],[0,2,2,3,2,0,0],[1,1,1,1,0],[3,2,3,1,1,0],[3,2,2,0,2,3,0],[3,2,2,3,1,0],[],[1,1,1,4,1],[3,2,4,1,0],[3,4,4,4,1,0],[3,2,2,4,1],[3,2,1,0,0],[2,1,4,1,1,1],[4,3,2,4,3,0,0],[0,2,3,4,2,4,0,0],[0,2,3,2,2,4,0],[0,2,3,2,0,0],[4,4,1,4,1,1,1],[4,3,2,4,1,1],[3,2,4,3,4,2,1,4],[2,4,4,3,2,2,4,0],[0,2,2,2,3,2,0,0],[2,0,2,2,3],[4,2,4,0],[4,3,2,1,1,4],[2,4,3,1,4,2,4],[2,4,3,2,2,3,0],[2,0,2,3],[2,4,4,0],[2,4,3,2,3,0],[4,3,4,4,1,4,1],[4,3,2,2,3,0,0],[],[0,0],[3,2,3,0,0],[3,2,2,2,3,0,0],[3,2,2,3,0,0],[3,1,1],[4,0,0],[3,2,1,1,4],[3,4,4,1,4,1],[3,2,2,1,1,4],[2,3,1],[2,4,0],[2,3,2,1,4],[2,3,1,4,2,4],[2,3,2,2,1,4],[2,4,3,0,2,2,3],[2,0,2,2,3,0],[4,4,1,4],[4,3,4,1,4],[2,4,3,4,4,4,0],[4,3,0,2,2,3,0],[2,0,2,3,0],[2,4,1,4],[2,4,3,0,2,3],[4,3,4,2,1,4],[3,0,2,2,3,0,0],[],[1,0,0],[3,0,2,3,0,0],[4,3,4,3,4,4,0],[3,2,4,1,4,1],[3,1,1,0],[4,1,0],[3,1,4,1,4],[3,4,2,4,1,1],[2,3,2,4,4,1,0],[2,3,1,0],[2,4,1],[2,3,4,1,4],[2,3,4,2,1,4],[4,3,2,0,2,2,3],[3,4,3,4,2,4,0],[2,0,2,2,3,0,0],[4,2,1,1,4],[4,3,2,4,0],[4,3,4,2,4,0],[4,3,2,0,2,3],[2,0,2,3,0,0],[2,1,4,1,4],[4,2,3,2,4,0],[4,2,3,4,2,4,0],[4,3,2,4,4,0],[],[1,1,0,0],[3,2,3,1,0,0],[3,4,2,1,1,4],[3,2,1,4,1,4],[4,3,0,0],[4,1,1],[3,2,1,4,1],[3,4,3,2,4,0],[2,3,2,4,1,4],[2,3,1,0,0],[2,1,4,1],[4,3,2,3,1],[1,4,3,2,4,0],[1,4,3,2,0,2,2,3],[3,4,3,4,4,1,4],[2,0,2,2,3,0,0,0],[4,2,1,4,1,1],[1,4,2,3,2,4,0],[1,4,3,4,2,4,0],[1,4,3,2,0,2,3],[2,0,2,3,0,0,0],[2,2,4,1,1,1],[3,0,2,3,1,0,0],[3,2,2,2,3,1,0,0],[3,2,2,4,3,0,0],[],[1,1,1,0,0],[3,4,1,4,1],[3,1,4,2,4,1],[3,2,2,4,1,1],[1,4,3,0,0],[1,4,1,1],[2,3,4,4,1,0],[3,4,3,2,4,1],[2,3,2,2,4,1,0],[2,3,1,0,0,0],[2,1,1,4,1],[4,2,4,1,1,1,1],[1,1,4,3,2,4,0],[3,2,4,3,4,2,4,0],[4,4,4,3,2,2,4,0],[2,0,2,2,3,2,0,0],[2,2,1,4,1,1,1],[2,4,3,2,4,3,0,0],[1,1,4,3,4,2,4,0],[2,0,2,3,2,2,4,0],[2,0,2,3,2,0,0],[1,1,1,1,0,0],[3,2,4,3,0,0],[3,2,2,0,2,3,0,0],[3,2,2,3,1,0,0],[],[1,1,4,1,1],[3,2,4,1,1],[3,4,2,1,4,1],[3,2,2,1,4,1],[3,2,1,1,0,0],[4,1,4,1,1,1],[2,3,2,4,1,0],[2,3,4,4,4,1,0],[2,3,2,2,4,1],[2,3,2,1,0,0],[0,2,3,1],[0,2,4,0],[0,2,3,2,1,4],[3,4,3,4,1,4,1],[0,2,3,2,2,1,4],[2,2,2,3,1],[4,0,2,4,0],[4,3,4,1,4,1,1],[2,2,2,3,1,4,2,4],[0,2,4,3,2,2,3,0],[2,2,3,1,1],[2,2,4,0,0],[0,2,4,3,2,3,0],[2,3,4,3,2,4,1,0],[4,3,2,2,3,0,0,0],[],[0,0,0],[3,2,3,0,0,0],[3,2,2,2,3,0,0,0],[3,2,2,3,0,0,0],[3,1,1,1],[4,0,0,0],[3,4,1,4,1,1],[3,4,2,1,1,4,1],[3,2,4,1,4,1,1],[0,2,3,2,4,4,1,0],[0,2,3,1,0],[4,4,1,0],[0,2,3,4,1,4],[0,2,3,4,2,1,4],[4,4,3,0,2,2,3,0],[2,2,2,3,1,0],[4,2,4,1],[4,3,1,4,1,4],[4,4,3,4,3,4,4,0],[4,3,0,2,2,3,0,0],[2,2,3,1,1,0],[2,2,4,1,0],[4,2,3,4,1,4],[4,3,4,2,4,1,1],[4,3,2,4,1,4,1],[],[1,0,0,0],[4,4,3,4,1,4],[4,2,3,4,2,1,4],[3,2,1,4,1,4,1],[3,1,1,1,0],[4,1,0,0],[3,2,4,1,1,1],[3,1,4,2,4,1,1],[3,1,4,3,2,4,0],[0,2,3,2,4,1,4],[0,2,3,1,0,0],[4,1,4,1],[4,3,2,3,1,0],[4,3,2,0,2,2,3,0],[3,1,4,3,4,2,4,0],[2,2,2,3,1,0,0],[1,4,2,4,1],[4,3,2,4,1],[4,3,4,4,1,4],[4,3,2,0,2,3,0],[2,2,4,3,0,0],[2,2,4,1,1],[4,0,2,3,2,4,0],[4,3,4,3,4,1,4],[4,3,2,4,1,4],[],[1,1,0,0,0],[3,2,3,1,0,0,0],[3,4,2,1,4,1,1],[3,2,2,4,1,1,1],[4,3,1,0,0],[4,1,1,0],[3,2,1,1,4,1],[4,3,0,2,3,1],[3,4,3,0,2,4,0],[0,2,3,2,2,4,1,0],[4,2,3,0,0,0],[1,4,1,4,1],[4,3,0,2,4,0],[4,3,2,2,2,3,1],[3,4,3,4,0,2,4,0],[2,2,2,3,1,0,0,0],[4,4,1,4,1,1],[4,2,3,0,2,4,0],[4,3,4,0,2,4,0],[4,3,2,2,3,1,1],[4,2,2,3,0,0,0],[2,2,1,4,1,1],[3,4,2,3,0,0,0],[4,2,3,4,0,2,4,0],[4,3,2,2,4,0,0],[],[1,1,1,0,0,0],[3,1,4,1,4,1],[3,4,4,1,4,1,1],[3,2,2,1,4,1,1],[4,3,0,0,0],[4,1,1,1],[2,4,1,1,1,1],[0,2,3,2,4,1,0],[3,4,3,4,4,1,0],[0,2,3,2,2,4,1],[2,4,3,2,0,0],[4,4,3,4,2,0,0],[1,4,3,0,2,4,0],[2,4,3,4,2,4,0,0],[2,4,3,2,2,3,1],[2,2,2,3,2,1,0,0],[2,4,3,4,2,0,0],[2,4,3,2,3,1,1],[2,3,4,3,2,4,0,0],[4,4,3,2,2,4,0],[2,4,2,3,2,0,0],[1,1,1,1,0,0,0],[3,2,1,4,3,0,0],[4,3,4,3,2,4,0,0],[2,4,3,2,2,4,0],[],[1,4,1,1,1],[3,2,1,4,1,1],[3,4,2,4,1,1,1],[3,2,2,1,1,4,1],[1,4,3,0,0,0],[3,1,1,1,1],[4,2,0,0],[3,2,3,4,2,0,0],[3,4,2,1,4,1,1,1],[3,2,2,3,4,2,0,0],[2,3,1,1],[2,4,0,0],[2,3,2,1,1,4],[3,4,3,2,4,1,0],[2,3,2,2,1,1,4],[2,2,0,2,3],[4,2,4,0,0],[1,4,3,2,4,0,0],[2,4,3,4,4,1,4,1],[2,4,3,2,2,3,0,0],[2,2,3,1],[2,2,4,0],[2,2,3,2,1,4],[2,2,3,1,4,2,4],[1,4,3,2,2,3,1],[],[2,0,0],[3,2,3,2,0,0],[3,2,2,2,3,2,0,0],[3,2,2,3,2,0,0],[3,2,2,4,1,1,1,1],[3,1,1,1,1,0],[4,1,0,0,0],[2,4,3,4,1,4],[2,2,4,3,4,4,4,0],[2,3,2,4,1,4,1],[2,3,1,1,0],[2,4,1,0],[2,3,1,4,1,4],[3,4,3,2,4,1,1],[2,4,3,0,2,2,3,0],[2,2,0,2,3,0],[4,4,4,1,0],[4,3,2,4,1,1,1],[2,4,3,4,2,1,4],[2,2,3,2,4,4,1,0],[2,2,3,1,0],[2,2,4,1],[2,2,3,4,1,4],[2,2,3,4,2,1,4],[3,0,2,2,3,2,0,0],[],[2,1,0,0],[3,0,2,3,2,0,0],[2,4,3,4,3,4,4,0],[3,4,2,4,1,1,1,1],[4,2,3,2,4,1,4],[4,4,3,0,0],[4,1,1,0,0],[2,4,3,2,4,0],[4,4,3,4,2,4,0],[2,3,2,1,4,1,4],[2,4,3,0,0],[2,4,1,1],[2,3,2,1,4,1],[2,4,3,4,2,4,0],[2,4,3,2,0,2,3],[2,2,0,2,3,0,0],[4,2,1,4,1],[4,3,2,1,4,1],[2,3,4,3,2,4,0],[4,4,3,2,4,4,0],[2,2,3,1,0,0],[2,2,1,4,1],[2,4,3,2,3,1],[4,3,4,3,2,4,0],[2,4,3,2,4,4,0],[],[2,1,1,0,0],[4,4,3,2,4,0],[2,1,4,3,2,4,0],[3,4,4,3,4,2,0,0],[3,2,4,3,4,2,0,0],[4,3,1,0,0,0],[4,1,1,1,0],[2,3,4,1,4,1],[2,3,1,4,2,4,1],[2,3,2,2,4,1,1],[2,1,4,3,0,0],[2,1,4,1,1],[4,3,4,4,1,0],[4,3,2,2,2,3,1,0],[2,1,4,3,2,0,2,3],[2,2,0,2,3,0,0,0],[4,2,4,1,1,1],[2,2,3,4,4,1,0],[4,3,4,2,4,1],[4,3,2,2,3,1,1,0],[2,2,3,1,0,0,0],[2,2,1,1,4,1],[3,2,4,3,2,0,0],[1,4,3,4,3,2,4,0],[4,3,2,2,4,1,0],[],[2,1,1,1,0,0],[4,1,1,1,1],[3,4,3,4,2,0,0],[3,4,2,3,4,2,0,0],[4,2,3,2,2,4,0],[4,3,2,0,0],[4,3,4,2,0,0],[4,3,2,3,1,1],[3,4,3,2,4,0,0],[2,3,2,2,1,4,1],[4,2,3,2,0,0],[4,2,3,4,2,0,0],[4,3,2,4,0,0],[4,3,2,2,0,2,3],[3,4,3,4,2,4,0,0],[2,2,0,2,3,2,0,0],[2,4,1,4,1,1,1],[4,2,3,2,4,0,0],[4,3,4,2,4,0,0],[4,3,2,2,3,1],[2,2,3,2,1,0,0],[3,4,3,2,0,0],[3,4,2,3,2,0,0],[4,2,3,4,2,4,0,0],[4,3,2,2,4,0],[]]

/-- Stabiliser words of the points 0 and 1, indexed by the image of 5 (script BFS, checked below). -/
def stabTab : List (List (Fin 5)) := [[],[],[],[],[],[],[3,4,3],[3,4,4,3],[3,4,4,4,3],[3,4,4,4,4,3],[2],[2,3,4,3],[3,4,3,2],[2,3,4,4,4,3],[3,4,4,3,2],[2,2,2],[4,2,4,3,4],[2,2,3,4,3,2],[3,4,3,2,2,2],[2,3,4,3,2,2],[2,2],[2,2,3,4,3],[2,3,4,3,2],[3,4,4,3,2,2],[3,4,3,2,2]]

def pairWord (p q : Fin 25) : List (Fin 5) := pairTab.getD (25 * p.val + q.val) []
def stabWord (r : Fin 25) : List (Fin 5) := stabTab.getD r.val []

theorem pair_ok : ∀ p q : Fin 25, p ≠ q → wordP (pairWord p q) 0 = p ∧ wordP (pairWord p q) 1 = q := by
  decide +kernel

theorem stab_ok : ∀ r : Fin 25, col 0 1 r = false →
    wordP (stabWord r) 0 = 0 ∧ wordP (stabWord r) 1 = 1 ∧ wordP (stabWord r) 5 = r := by
  decide +kernel

theorem noncol_ne : ∀ p q r : Fin 25, col p q r = false → p ≠ q := by
  decide +kernel

/-- The ordered non-collinear triples. -/
abbrev Frame := {t : Fin 25 × Fin 25 × Fin 25 // col t.1 t.2.1 t.2.2 = false}

theorem card_frames : Fintype.card Frame = 12000 := by
  rw [Fintype.card_subtype]; decide +kernel

/-- The symmetries, as pairs. -/
abbrev Symm := {s : (Fin 25 → Fin 25) × (Fin 30 → Fin 30) // Sym s.1 s.2}

def frameOf (s : Symm) : Frame :=
  ⟨(s.1.1 0, s.1.1 1, s.1.1 5), by rw [col_sym s.2]; exact frame_noncol⟩

theorem frameOf_bijective : Function.Bijective frameOf := by
  constructor
  · rintro ⟨⟨σ, τ⟩, h⟩ ⟨⟨σ', τ'⟩, h'⟩ e
    simp only [frameOf, Subtype.mk.injEq, Prod.mk.injEq] at e
    obtain ⟨e0, e1, e5⟩ := e
    obtain ⟨hσ, hτ⟩ := sym_determined h h' e0 e1 e5
    subst hσ; subst hτ; rfl
  · rintro ⟨⟨p, q, r⟩, hc⟩
    have hpq := noncol_ne p q r hc
    obtain ⟨hp, hq⟩ := pair_ok p q hpq
    obtain ⟨r', hr'⟩ := (Finite.injective_iff_surjective.1 (wordP_injective (pairWord p q))) r
    have hc' : col 0 1 r' = false := by
      rw [← col_sym (word_sym (pairWord p q)), hp, hq, hr']; exact hc
    obtain ⟨s0, s1, s5⟩ := stab_ok r' hc'
    refine ⟨⟨(wordP (pairWord p q ++ stabWord r'), wordL (pairWord p q ++ stabWord r')),
      word_sym _⟩, ?_⟩
    simp only [frameOf, wordP_append, s0, s1, s5, hp, hq, hr']

/-- The AG25 table has exactly 12000 symmetries. -/
theorem card_symm : Nat.card Symm = 12000 := by
  rw [Nat.card_congr (Equiv.ofBijective _ frameOf_bijective), Nat.card_eq_fintype_card, card_frames]


/-! ## The orbit of `A` (new in this file) -/

/-- The rows of the pieces' fixed rectangle `A`. -/
def A6 : Finset (Fin 25) := {0, 1, 5, 6, 13, 23}

/-- The columns that are zero on every row of `S`. -/
def cols (S : Finset (Fin 25)) : Finset (Fin 30) := Finset.univ.filter (fun j => ∀ i ∈ S, z i j)

/-- Witness frames (images of `0`, `1`, `5`), one per six-set through `0, 1, 5` with nine zero columns. -/
def wit : List (Fin 25 × Fin 25 × Fin 25) :=
  [(0,1,5), (0,5,1), (0,7,5), (0,5,21), (0,5,8), (0,8,23), (0,1,9), (0,9,1), (0,1,16), (0,1,23)]

set_option maxRecDepth 100000 in
theorem wit_noncol : ∀ t ∈ wit, col t.1 t.2.1 t.2.2 = false := by decide +kernel

/-- A line holds at most five points. -/
theorem line_card : ∀ p q : Fin 25, p ≠ q →
    (Finset.univ.filter (fun r => col p q r = true)).card ≤ 5 := by decide +kernel

/-- Bool form of "column `j` is zero on the rows `0, 1, 5, a, b, c`". -/
def zc (a b c : Fin 25) (j : Fin 30) : Bool := !on 0 j && !on 1 j && !on 5 j && !on a j && !on b j && !on c j

def L6 (a b c : Fin 25) : List (Fin 25) := [0, 1, 5, a, b, c]

/-- The rows of `A` moved by the forced extension of the frame `t`. -/
def imgL (t : Fin 25 × Fin 25 × Fin 25) : List (Fin 25) := [0, 1, 5, 6, 13, 23].map (ext t.1 t.2.1 t.2.2)

def okB (a b c : Fin 25) (t : Fin 25 × Fin 25 × Fin 25) : Bool :=
  (L6 a b c).all (fun x => (imgL t).contains x) && (imgL t).all (fun x => (L6 a b c).contains x)

set_option maxRecDepth 100000 in
/-- Decided over all 15625 triples: for six distinct rows, nine zero columns on `0, 1, 5, a, b, c` force a witness frame whose
extension moves the rows of `A` onto exactly those rows. -/
theorem tableB : ∀ a b c : Fin 25, (L6 a b c).Nodup →
    ((List.finRange 30).filter (fun j => decide (zc a b c j = true))).length = 9 →
    ∃ t ∈ wit, okB a b c t = true := by
  decide +kernel

theorem cols_six (a b c : Fin 25) :
    cols {0, 1, 5, a, b, c} = Finset.univ.filter (fun j => zc a b c j = true) := by
  ext j
  simp [cols, zc, z_iff, and_assoc]

theorem card_six (a b c : Fin 25) :
    (Finset.univ.filter (fun j => zc a b c j = true)).card =
      ((List.finRange 30).filter (fun j => decide (zc a b c j = true))).length := rfl

theorem table (a b c : Fin 25) (hnd : (L6 a b c).Nodup) (h : (cols {0, 1, 5, a, b, c}).card = 9) :
    ∃ t ∈ wit, ({0, 1, 5, a, b, c} : Finset (Fin 25)) = A6.image (ext t.1 t.2.1 t.2.2) := by
  rw [cols_six, card_six] at h
  obtain ⟨t, ht, hok⟩ := tableB a b c hnd h
  refine ⟨t, ht, ?_⟩
  simp only [okB, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hok
  obtain ⟨h1, h2⟩ := hok
  have key : ∀ x, x ∈ L6 a b c ↔ x ∈ imgL t := fun x => ⟨h1 x, h2 x⟩
  ext x
  simpa [L6, imgL, A6] using key x

theorem sym_comp {σ σ' : Fin 25 → Fin 25} {τ τ' : Fin 30 → Fin 30} (h : Sym σ τ) (h' : Sym σ' τ') :
    Sym (σ ∘ σ') (τ ∘ τ') :=
  ⟨h.1.comp h'.1, h.2.1.comp h'.2.1, fun i j => (h.2.2 _ _).trans (h'.2.2 i j)⟩

/-- The forced extension of a non-collinear triple is a symmetry. -/
theorem ext_sym (a b c : Fin 25) (hc : col a b c = false) : Sym (ext a b c) (extL a b c) := by
  obtain ⟨s, hs⟩ := frameOf_bijective.2 ⟨(a, b, c), hc⟩
  have e := congrArg Subtype.val hs
  simp only [frameOf, Prod.mk.injEq] at e
  obtain ⟨e0, e1, e5⟩ := e
  have hd := determined s.2
  have h1 : s.1.1 = ext a b c := funext fun i => by rw [hd.1 i, e0, e1, e5]
  have h2 : s.1.2 = extL a b c := funext fun j => by rw [hd.2 j, e0, e1, e5]
  rw [← h1, ← h2]; exact s.2

/-- A symmetry carries zero columns to zero columns. -/
theorem cols_image {σ : Fin 25 → Fin 25} {τ : Fin 30 → Fin 30} (h : Sym σ τ) (X : Finset (Fin 25)) :
    cols (X.image σ) = (cols X).image τ := by
  have hτs : Function.Surjective τ := Finite.injective_iff_surjective.1 h.2.1
  ext x
  obtain ⟨j, rfl⟩ := hτs x
  simp only [cols, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro hx; exact ⟨j, fun i hi => (h.2.2 i j).1 (hx i hi), rfl⟩
  · rintro ⟨j', hj', e⟩ i hi
    rw [← h.2.1 e]
    exact (h.2.2 i j').2 (hj' i hi)

/-- **One orbit.** Every six rows with nine common zero columns are the rows of `A` moved by a symmetry, and the
nine columns are `A`'s columns moved by the same symmetry. -/
theorem one_orbit (S : Finset (Fin 25)) (hS : S.card = 6) (hT : (cols S).card = 9) :
    ∃ σ τ, Sym σ τ ∧ S = A6.image σ ∧ cols S = (cols A6).image τ := by
  -- a non-collinear triple in `S`
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (by rw [hS]; norm_num : 1 < S.card)
  have hr : ∃ r ∈ S, col p q r = false := by
    by_contra hno
    push_neg at hno
    have hsub : S ⊆ Finset.univ.filter (fun r => col p q r = true) := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := hno r hr
      cases h : col p q r
      · exact absurd h this
      · rfl
    have := (Finset.card_le_card hsub).trans (line_card p q hpq)
    omega
  obtain ⟨r, hrS, hc⟩ := hr
  -- the symmetry sending the frame to `(p, q, r)`
  obtain ⟨⟨⟨σ, τ⟩, h⟩, hs⟩ := frameOf_bijective.2 ⟨(p, q, r), hc⟩
  simp only [frameOf, Subtype.mk.injEq, Prod.mk.injEq] at hs
  obtain ⟨e0, e1, e5⟩ := hs
  have hσs : Function.Surjective σ := Finite.injective_iff_surjective.1 h.1
  -- pull `S` back
  obtain ⟨S', hS'⟩ : ∃ S' : Finset (Fin 25), S' = Finset.univ.filter (fun i => σ i ∈ S) := ⟨_, rfl⟩
  have himg : S'.image σ = S := by
    ext x
    simp only [Finset.mem_image, hS', Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx; obtain ⟨i, rfl⟩ := hσs x; exact ⟨i, hx, rfl⟩
  have hcard' : S'.card = 6 := by rw [← hS, ← himg, Finset.card_image_of_injective _ h.1]
  have hT' : (cols S').card = 9 := by
    rw [← hT, ← himg, cols_image h, Finset.card_image_of_injective _ h.2.1]
  have h0 : (0 : Fin 25) ∈ S' := by simp [hS', e0, hp]
  have h1 : (1 : Fin 25) ∈ S' := by simp [hS', e1, hq]
  have h5 : (5 : Fin 25) ∈ S' := by simp [hS', e5, hrS]
  have hsub3 : ({0, 1, 5} : Finset (Fin 25)) ⊆ S' := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h5
  have hc3 : ({0, 1, 5} : Finset (Fin 25)).card = 3 := by decide +kernel
  have h3 : (S' \ {0, 1, 5}).card = 3 := by
    have := Finset.card_sdiff_add_card_eq_card hsub3
    omega
  obtain ⟨a, b, c, hab, hac, hbc, habc⟩ := Finset.card_eq_three.1 h3
  have hSeq : S' = {0, 1, 5, a, b, c} := by
    ext x
    constructor
    · intro hx
      by_cases hx3 : x ∈ ({0, 1, 5} : Finset (Fin 25))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx3 ⊢
        rcases hx3 with e | e | e <;> simp [e]
      · have hm : x ∈ S' \ {0, 1, 5} := Finset.mem_sdiff.2 ⟨hx, hx3⟩
        rw [habc] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with e | e | e <;> simp [e]
    · intro hx
      have hmem : ∀ y ∈ ({a, b, c} : Finset (Fin 25)), y ∈ S' := by
        intro y hy
        rw [← habc] at hy
        exact (Finset.mem_sdiff.1 hy).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h5
      · exact hmem _ (by simp)
      · exact hmem _ (by simp)
      · exact hmem _ (by simp)
  rw [hSeq] at hT'
  have hout : ∀ y ∈ ({a, b, c} : Finset (Fin 25)), y ≠ 0 ∧ y ≠ 1 ∧ y ≠ 5 := by
    intro y hy
    rw [← habc] at hy
    have := (Finset.mem_sdiff.1 hy).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
    exact this
  obtain ⟨ha0, ha1, ha5⟩ := hout a (by simp)
  obtain ⟨hb0, hb1, hb5⟩ := hout b (by simp)
  obtain ⟨hc0, hc1, hc5⟩ := hout c (by simp)
  have hnd : (L6 a b c).Nodup := by
    simp only [L6, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_or]
    refine ⟨⟨by decide, by decide, Ne.symm ha0, Ne.symm hb0, Ne.symm hc0⟩,
      ⟨by decide, Ne.symm ha1, Ne.symm hb1, Ne.symm hc1⟩, ⟨Ne.symm ha5, Ne.symm hb5, Ne.symm hc5⟩,
      ⟨hab, hac⟩, hbc, not_false, trivial⟩
  obtain ⟨⟨t1, t2, t3⟩, ht, hteq⟩ := table a b c hnd hT'
  dsimp only at hteq
  have hnc := wit_noncol _ ht
  dsimp only at hnc
  have hs' := ext_sym t1 t2 t3 hnc
  have hcomp := sym_comp h hs'
  have hSA : S = A6.image (σ ∘ ext t1 t2 t3) := by
    rw [← himg, hSeq, hteq, Finset.image_image]
  exact ⟨σ ∘ ext t1 t2 t3, τ ∘ extL t1 t2 t3, hcomp, hSA, by rw [hSA, cols_image hcomp]⟩

end KBL.AG25O

#print axioms KBL.AG25O.tableB
#print axioms KBL.AG25O.one_orbit
