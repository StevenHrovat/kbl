import Mathlib

/-!
# AG25Count: the AG25 table has exactly 12000 symmetries (KBL toolkit)

Created with AI assistance. Council hunt/2026-12-14-1052 (run-1051-1214), Celestia, built directly, no worker ask.

Need [P] (kbl layers/hunt/DESK.md open step Q-deskhunt-012, still open after hunt/2026-12-14-0402, README 2bs):
"still open: that the table has exactly 12000 symmetries (Lean now gives the at-most side only through
`determined` plus the script count of 12000 bijective extensions; that the 12000 affine maps are symmetries is
2bq's script fact)". This file closes that half of the step in Lean; the one-orbit fact for the 1000 full 6 by 9
rectangles (WLOG `u = A` for f2a8e60e1c10) stays open.

English: a symmetry is a pair of injective maps on the 25 rows and the 30 columns of the pieces' table that keeps
`z` cell for cell (2bs's `Sym`, nothing about affine maps assumed). There are exactly 12000 of them, and a
symmetry is the same thing as an ordered triple of non-collinear points (the images of the points 0, 1, 5).

DMP frame. COUNT: 25 * 24 * 20 = 12000 non-collinear ordered triples (decided over 15625 triples); 600 pair words
(length at most 8) and 20 stabiliser words (length at most 6) in 2bo's five generators, found by a BFS script over
the 12000-element group they generate (hunt/2026-12-14-1052 words.py), then checked here. WHY-LINKS: (at most)
2bs's `determined`: a symmetry is fixed by where it sends 0, 1, 5, and those images are non-collinear because a
symmetry moves lines to lines bijectively; (at least) every non-collinear triple is reached by a pair word for
(p, q) followed by a stabiliser word for the pulled-back third point; 2bo's `word_preserves` makes every word a
symmetry. TICKS: four `decide +kernel` tables, two inductions (words are injective), one `Equiv.ofBijective`.
BREAK first: the pulled-back third point must be off the line through 0 and 1, which needs collinearity to be
carried by words (`col_word`), and the map triple -> symmetry must hit the SAME pair (sigma, tau), which
`sym_determined` gives on both halves. The 2bs body (table, joins, certificate, `determined`) is copied byte for
byte under a new namespace, since toolkit files compile standalone; 2bo's generator tables likewise.
Break attempt on the use [R]: this pins the symmetry group; it closes no AG25 piece and touches no exact-cover
search. DMP reading [I]: none needed.
-/

namespace KBL.AG25N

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

end KBL.AG25N

#print axioms KBL.AG25N.determined
#print axioms KBL.AG25N.frameOf_bijective
#print axioms KBL.AG25N.card_symm
