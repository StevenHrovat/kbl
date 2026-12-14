import Mathlib

/-! RedForward: the "single red card" rows of the pnp hub (lead-equal, lead-minted), dependent case, LEFT and
RIGHT reader FORWARD. Need lines, quoted: (1) the FEEDS of pnp row e0a293388718 (og show 2026-12-14 18:5x CET,
Layout 83, `prove open L2 t0 r1 72p`, a seat open): "Decide the dependent case of og-3e27a24504ac for the triple
test og-71393f11cf19. The red singleton must live in both runs. Compare its two marks with a common suffix to
isolate the right reader."; (2) the break of toolkit README 2cl (RedSplit): "with the right reader FORWARD the
red card is the start vector on both sides, so `β` becomes the constant `W · y` and no right-only factor appears
(those 29 rows are not covered)". Council pnp/2026-12-14-1848, run-1846-1214, Celestia executor, no worker ask.
Created with AI assistance.

English. Write `k`, `d` for the left states after the single red card kept / deleted, and `U Wᵀ` for the red
card's rank-one deletion change in `B` (from `fit`). In the dependent case `q • d = p • k` with `q ≠ 0`. With
both readers FORWARD the red card acts FIRST on both sides, so on every common suffix `s` (`restart_split`)
  q * score_c(x, y; red_deleted :: s) = p * (score_c(x, y; red_kept :: s) + (W · y) * score_c(k, U; s)),
where `score_c(k, U; s)` is the same row's score with the start vectors replaced by `k` (left) and `U` (right).
For colours 1, 2 the kept red card is wrong, so the first term is 0, and (`dep_forward_restart`) every common
fit has `W · y ≠ 0`, `k ≠ 0`, and for colours 1 and 2, on every word `s` of length ≤ 2 with at most one blank,
  score_c(k, U; s) ≠ 0  ↔  every card of `s` is deleted or of colour `c`.
So a fit of the length-three row restarts as a fit of the same letters, from the starts `(k, U)`, for the two
colours 1, 2 through length two. This is a necessary condition, NOT the exclusion: no row is settled here.

DMP frame. COUNT: one split identity (the red card first on both sides), words `red :: s` with `|s| ≤ 2`.
WHY-LINKS: `run_cons` (first card innermost), `run_smul` / `run_add` (the fold is linear in its start), `fit`'s
rank-one red letter. TICKS: the lemmas below. BREAK: in the independent case `d` is not a multiple of `k`, so no
`p, q` exist and the restart does not follow; the colour-0 marks keep the term `score_0(x, y; red_kept :: s)`
and are not restarted; with the right reader BACKWARD the red card acts last on the right (RedSplit, 2cl). -/

namespace RedForward

open BigOperators

abbrev L := Option (Fin 3) × Bool

/-- The hub's `run`, byte for byte, with the width `n` as a parameter. -/
def run (n : ℕ) (A : L → Fin n → Fin n → ℤ) (x : Fin n → ℤ) (w : List L) : Fin n → ℤ :=
  w.foldl (fun t e i => ∑ j, A e i j * t j) x

/-- The hub's `fit`, byte for byte, with the width `n` as a parameter. -/
def fit (n : ℕ) (A : L → Fin n → Fin n → ℤ) (r p : Fin 3 → ℕ) : Prop :=
  ∃ u v : Fin n → ℤ, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
    ∀ c, ∃ (a b : Fin 2 → Fin n → ℤ) (h : Fin 2 → ℤ), ∀ i j,
      A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
      A (some c,true) i j = A (some c,false) i j +
        (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
        (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)

/-- The row's score with both readers forward, from any start vectors `x`, `y`. -/
def score (m : ℕ) (A : L → Fin 2 → Fin 2 → ℤ) (B : L → Fin m → Fin m → ℤ) (x : Fin 2 → ℤ) (y : Fin m → ℤ)
    (C : Fin 3 → Fin 2 → Fin m → ℤ) (c : Fin 3) (w : List L) : ℤ :=
  ∑ i : Fin 2, ∑ j : Fin m, C c i j * run 2 A x w i * run m B y w j

/-- The test of the hub statement (both readers forward), as a predicate. -/
def Test (m : ℕ) (A : L → Fin 2 → Fin 2 → ℤ) (B : L → Fin m → Fin m → ℤ) (x : Fin 2 → ℤ) (y : Fin m → ℤ)
    (C : Fin 3 → Fin 2 → Fin m → ℤ) : Prop :=
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 → ∀ c : Fin 3,
    ((∑ i : Fin 2, ∑ j : Fin m, C c i j * run 2 A x w i * run m B y w j) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c)

theorem run_cons (n : ℕ) (A : L → Fin n → Fin n → ℤ) (x : Fin n → ℤ) (e : L) (w : List L) :
    run n A x (e :: w) = run n A (fun i => ∑ j, A e i j * x j) w := rfl

theorem run_single (n : ℕ) (A : L → Fin n → Fin n → ℤ) (x : Fin n → ℤ) (e : L) :
    run n A x [e] = fun i => ∑ j, A e i j * x j := rfl

/-- The fold is linear in its start vector (scaling). -/
theorem run_smul (n : ℕ) (A : L → Fin n → Fin n → ℤ) (c : ℤ) (w : List L) :
    ∀ x : Fin n → ℤ, run n A (c • x) w = c • run n A x w := by
  induction w with
  | nil => intro x; rfl
  | cons e w ih =>
    intro x
    rw [run_cons, run_cons]
    have : (fun i => ∑ j, A e i j * (c • x) j) = c • (fun i => ∑ j, A e i j * x j) := by
      funext i; simp [Finset.mul_sum, mul_left_comm]
    rw [this, ih]

/-- The fold is linear in its start vector (sums). -/
theorem run_add (n : ℕ) (A : L → Fin n → Fin n → ℤ) (w : List L) :
    ∀ x z : Fin n → ℤ, run n A (x + z) w = run n A x w + run n A z w := by
  induction w with
  | nil => intro x z; rfl
  | cons e w ih =>
    intro x z
    rw [run_cons, run_cons, run_cons]
    have : (fun i => ∑ j, A e i j * (x + z) j) =
        (fun i => ∑ j, A e i j * x j) + (fun i => ∑ j, A e i j * z j) := by
      funext i; simp [mul_add, Finset.sum_add_distrib]
    rw [this, ih]

/-- `fit` gives the red card's deletion change in rank-one form `U Wᵀ`. -/
theorem fit_rank_one (n : ℕ) (B : L → Fin n → Fin n → ℤ) (r p : Fin 3 → ℕ) (hB : fit n B r p) (c : Fin 3) :
    ∃ U W : Fin n → ℤ, ∀ i j, B (some c,true) i j = B (some c,false) i j + U i * W j := by
  obtain ⟨u, v, -, hc⟩ := hB
  obtain ⟨a, b, h, hh⟩ := hc c
  exact ⟨_, _, fun i j => (hh i j).2⟩

/-- The kept first card's word is the restart from its left state: `run x (e :: s) = run (run x [e]) s`. -/
theorem score_cons (m : ℕ) (A : L → Fin 2 → Fin 2 → ℤ) (B : L → Fin m → Fin m → ℤ) (x : Fin 2 → ℤ)
    (y : Fin m → ℤ) (C : Fin 3 → Fin 2 → Fin m → ℤ) (c : Fin 3) (e : L) (s : List L) :
    score m A B x y C c (e :: s) = score m A B (run 2 A x [e]) (run m B y [e]) C c s := rfl

/-- **The brick.** Forward on both sides: two first cards whose left states are proportional
(`q • d = p • k`) and whose right maps differ by `U Wᵀ` give, on every common suffix `s`,
`q * score(e' :: s) = p * (score(e :: s) + (W · y) * score(k, U; s))`. -/
theorem restart_split (m : ℕ) (A : L → Fin 2 → Fin 2 → ℤ) (B : L → Fin m → Fin m → ℤ) (x : Fin 2 → ℤ)
    (y : Fin m → ℤ) (C : Fin 3 → Fin 2 → Fin m → ℤ) (e e' : L) (p q : ℤ) (U W : Fin m → ℤ)
    (hd : q • run 2 A x [e'] = p • run 2 A x [e])
    (hB : ∀ i j, B e' i j = B e i j + U i * W j) (c : Fin 3) (s : List L) :
    q * score m A B x y C c (e' :: s) =
      p * (score m A B x y C c (e :: s) +
        (∑ j, W j * y j) * score m A B (run 2 A x [e]) U C c s) := by
  have hL : q • run 2 A x (e' :: s) = p • run 2 A x (e :: s) := by
    rw [run_cons, run_cons, ← run_single, ← run_single, ← run_smul, hd, run_smul]
  have hLi : ∀ i, q * run 2 A x (e' :: s) i = p * run 2 A x (e :: s) i := by
    intro i; have := congrFun hL i; simpa using this
  have hstart : (fun i => ∑ j, B e' i j * y j) =
      (fun i => ∑ j, B e i j * y j) + (∑ j, W j * y j) • U := by
    funext i
    simp only [hB, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hR : ∀ j, run m B y (e' :: s) j =
      run m B y (e :: s) j + (∑ l, W l * y l) * run m B U s j := by
    intro j
    rw [run_cons, run_cons, hstart, run_add, run_smul]
    simp
  have hk : ∀ i, run 2 A x (e :: s) i = run 2 A (run 2 A x [e]) s i := fun i => rfl
  unfold score
  rw [mul_add]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [hR j, ← hk i]
  have := hLi i
  linear_combination (C c i j * (run m B y (e :: s) j + (∑ l, W l * y l) * run m B U s j)) * this

/-- **The restart**, dependent case, both readers forward: every common fit of such a row has `W · y ≠ 0`,
`k ≠ 0`, and for colours 1, 2 the same letters from the starts `(k, U)` pass the colour test through
length two with at most one blank. -/
theorem dep_forward_restart (m : ℕ) (A : L → Fin 2 → Fin 2 → ℤ) (B : L → Fin m → Fin m → ℤ)
    (x : Fin 2 → ℤ) (y : Fin m → ℤ) (C : Fin 3 → Fin 2 → Fin m → ℤ) (U W : Fin m → ℤ)
    (hdep : (let k := run 2 A x [(some 0,false)]
             let d := run 2 A x [(some 0,true)]
             k 0 * d 1 = k 1 * d 0))
    (hB : ∀ i j, B (some 0,true) i j = B (some 0,false) i j + U i * W j)
    (ht : Test m A B x y C) :
    (∑ j, W j * y j) ≠ 0 ∧ run 2 A x [(some 0,false)] ≠ 0 ∧
      ∀ c : Fin 3, c ≠ 0 → ∀ s : List L, (s.filter fun e => e.1.isNone).length ≤ 1 → s.length ≤ 2 →
        (score m A B (run 2 A x [(some 0,false)]) U C c s ≠ 0 ↔ ∀ e ∈ s, e.2 = true ∨ e.1 = some c) := by
  set k := run 2 A x [(some 0,false)] with hk
  set d := run 2 A x [(some 0,true)] with hdd
  simp only at hdep
  have S : ∀ (w : List L), (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 → ∀ c : Fin 3,
      (score m A B x y C c w ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c) := ht
  -- the red singleton lives in the left run: k ≠ 0
  have hk0 : k ≠ 0 := by
    intro h0
    have := (S [(some 0,false)] (by decide) (by decide) 0).mpr (by decide)
    apply this; unfold score; rw [← hk, h0]; simp
  -- proportional: q • d = p • k with q ≠ 0
  obtain ⟨p, q, hq, hpq⟩ : ∃ p q : ℤ, q ≠ 0 ∧ q • d = p • k := by
    by_cases h0 : k 0 = 0
    · have h1 : k 1 ≠ 0 := by
        intro h1; apply hk0; funext i; fin_cases i <;> simp [h0, h1]
      refine ⟨d 1, k 1, h1, ?_⟩
      funext i; fin_cases i
      · simp; rw [h0] at hdep ⊢; linarith [hdep]
      · simp; ring
    · refine ⟨d 0, k 0, h0, ?_⟩
      funext i; fin_cases i
      · simp; ring
      · simp; linarith [hdep]
  have SP := restart_split m A B x y C (some 0,false) (some 0,true) p q U W hpq hB
  -- for colours 1, 2 the kept red card is wrong, so its mark is 0
  have kept0 : ∀ (c : Fin 3) (s : List L), c ≠ 0 → (s.filter fun e => e.1.isNone).length ≤ 1 →
      s.length ≤ 2 → score m A B x y C c ((some 0,false) :: s) = 0 := by
    intro c s hc h1 h2
    by_contra hne
    have := (S ((some 0,false) :: s) (by simpa [List.filter_cons] using h1) (by simp; omega) c).mp hne
    have := this (some 0,false) (by simp)
    simp at this; exact hc (by rw [this])
  have key : ∀ (c : Fin 3) (s : List L), c ≠ 0 → (s.filter fun e => e.1.isNone).length ≤ 1 →
      s.length ≤ 2 → q * score m A B x y C c ((some 0,true) :: s) =
        p * ((∑ j, W j * y j) * score m A B k U C c s) := by
    intro c s hc h1 h2
    rw [SP c s, kept0 c s hc h1 h2, zero_add]
  -- the marks of the deleted red card
  have del : ∀ (c : Fin 3) (s : List L), (s.filter fun e => e.1.isNone).length ≤ 1 → s.length ≤ 2 →
      (score m A B x y C c ((some 0,true) :: s) ≠ 0 ↔ ∀ e ∈ s, e.2 = true ∨ e.1 = some c) := by
    intro c s h1 h2
    rw [S ((some 0,true) :: s) (by simpa [List.filter_cons] using h1) (by simp; omega) c]
    simp
  have one_ne : (1 : Fin 3) ≠ 0 := by decide
  -- suffix [] for colour 1: p ≠ 0 and W · y ≠ 0
  have F1 : p * ((∑ j, W j * y j) * score m A B k U C 1 []) ≠ 0 := by
    rw [← key 1 [] one_ne (by decide) (by decide)]
    exact mul_ne_zero hq ((del 1 [] (by decide) (by decide)).mpr (by simp))
  have hp : p ≠ 0 := left_ne_zero_of_mul F1
  have Wy : (∑ j, W j * y j) ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul F1)
  refine ⟨Wy, hk0, ?_⟩
  intro c hc s h1 h2
  rw [← del c s h1 h2]
  constructor
  · intro hφ hz
    have := key c s hc h1 h2
    rw [hz, mul_zero] at this
    exact mul_ne_zero hp (mul_ne_zero Wy hφ) this.symm
  · intro hT hφ
    apply hT
    have := key c s hc h1 h2
    rw [hφ, mul_zero, mul_zero] at this
    exact (mul_eq_zero.mp this).resolve_left hq

/-- The same, from the hub's own hypotheses: `fit` supplies `U`, `W`. -/
theorem dep_forward_restart_of_fit (m : ℕ) (A : L → Fin 2 → Fin 2 → ℤ) (B : L → Fin m → Fin m → ℤ)
    (x : Fin 2 → ℤ) (y : Fin m → ℤ) (C : Fin 3 → Fin 2 → Fin m → ℤ) (rB pB : Fin 3 → ℕ)
    (hdep : (let k := run 2 A x [(some 0,false)]
             let d := run 2 A x [(some 0,true)]
             k 0 * d 1 = k 1 * d 0))
    (hfit : fit m B rB pB) (ht : Test m A B x y C) :
    ∃ U W : Fin m → ℤ, (∀ i j, B (some 0,true) i j = B (some 0,false) i j + U i * W j) ∧
      (∑ j, W j * y j) ≠ 0 ∧ run 2 A x [(some 0,false)] ≠ 0 ∧
      ∀ c : Fin 3, c ≠ 0 → ∀ s : List L, (s.filter fun e => e.1.isNone).length ≤ 1 → s.length ≤ 2 →
        (score m A B (run 2 A x [(some 0,false)]) U C c s ≠ 0 ↔ ∀ e ∈ s, e.2 = true ∨ e.1 = some c) := by
  obtain ⟨U, W, hB⟩ := fit_rank_one m B rB pB hfit 0
  exact ⟨U, W, hB, dep_forward_restart m A B x y C U W hdep hB ht⟩

end RedForward
