import Mathlib

/-! RedSplit: the "single red card" rows of the pnp hub (lead-equal, lead-minted, 72p/96p), dependent
case, right reader backward. Need line, quoted from the FEEDS of pnp row b1d11fd0f3e7 (og show 2026-12-14
14:5x CET, Layout 18): "Decide the dependent case of og-47355cd926d8 for the triple test og-e634f828fe83.
The red singleton must live in both runs. Compare its two marks with a common suffix to isolate the right
reader." Council pnp/2026-12-14-1451, run-1449-1214, Celestia executor, no worker ask. Created with AI
assistance.

English. Write `k`, `d` for the left states after the single red card kept / deleted. In the dependent
case `q • d = p • k` with `q ≠ 0`. With the right reader backward the first card acts LAST on the right,
so for every common suffix `s` the two marks differ by one product (`split`):
  q * score_c(red_deleted :: s) = p * (score_c(red_kept :: s) + α_c(s) * β(s)),
`α_c(s)` read off the LEFT run only, `β(s) = W · run B y s.reverse` off the RIGHT run only (`U Wᵀ` is the
rank-one deletion change of the red card in `B`, from `fit`). For colours 1, 2 the kept red card is wrong,
so `α_c(s) * β(s)` is nonzero exactly on the words good for `c`. With a left width of two this isolates the
right reader (`dep_backward_right_reader`): every common fit has
  W · y ≠ 0,   W · (B_redkept y) = 0,   W · U ≠ 0.
So the right reader's red-deletion functional `W` must see `y` and kill the kept-red state. This is a
necessary condition on any fit, NOT the exclusion: no row is settled by this file.

DMP frame. COUNT: one split identity, one width-two lemma, words used: [], [r⁺], [r], [1], [2] as
suffixes (each with the red card in front, lengths ≤ 2, no blank). WHY-LINKS: `run_cons` / `run_smul` /
`run_rev_cons` (the fold), `split`, `perp_two` (two independent lines in ℤ² meet only at 0), `fit_rank_one`.
TICKS: the lemmas below. BREAK: with the right reader FORWARD the red card acts first on both sides and
`β` becomes the constant `W · y`, so `split` does not isolate a right-only factor (those rows are not
covered); with a left width above two `perp_two` fails (two lines need not meet only at 0). -/

namespace RedSplit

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

/-- The row's score (right reader backward), as in the hub's statement. -/
def score (m : ℕ) (A : L → Fin 2 → Fin 2 → ℤ) (B : L → Fin m → Fin m → ℤ) (x : Fin 2 → ℤ) (y : Fin m → ℤ)
    (C : Fin 3 → Fin 2 → Fin m → ℤ) (c : Fin 3) (w : List L) : ℤ :=
  ∑ i : Fin 2, ∑ j : Fin m, C c i j * run 2 A x w i * run m B y w.reverse j

theorem run_cons (n : ℕ) (A : L → Fin n → Fin n → ℤ) (x : Fin n → ℤ) (e : L) (w : List L) :
    run n A x (e :: w) = run n A (fun i => ∑ j, A e i j * x j) w := rfl

theorem run_single (n : ℕ) (A : L → Fin n → Fin n → ℤ) (x : Fin n → ℤ) (e : L) :
    run n A x [e] = fun i => ∑ j, A e i j * x j := rfl

theorem run_rev_cons (n : ℕ) (A : L → Fin n → Fin n → ℤ) (x : Fin n → ℤ) (e : L) (w : List L) :
    run n A x (e :: w).reverse = fun i => ∑ j, A e i j * run n A x w.reverse j := by
  simp [run, List.foldl_append]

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

/-- `fit` gives the red card's deletion change in rank-one form `U Wᵀ`. -/
theorem fit_rank_one (n : ℕ) (B : L → Fin n → Fin n → ℤ) (r p : Fin 3 → ℕ) (hB : fit n B r p) (c : Fin 3) :
    ∃ U W : Fin n → ℤ, ∀ i j, B (some c,true) i j = B (some c,false) i j + U i * W j := by
  obtain ⟨u, v, -, hc⟩ := hB
  obtain ⟨a, b, h, hh⟩ := hc c
  exact ⟨_, _, fun i j => (hh i j).2⟩

/-- The split: two first cards whose left states are proportional (`q • d = p • k`) and whose right maps
differ by `U Wᵀ` give, on every common suffix, marks that differ by one left-times-right product. -/
theorem split (m : ℕ) (A : L → Fin 2 → Fin 2 → ℤ) (B : L → Fin m → Fin m → ℤ) (x : Fin 2 → ℤ)
    (y : Fin m → ℤ) (C : Fin 3 → Fin 2 → Fin m → ℤ) (e e' : L) (p q : ℤ) (U W : Fin m → ℤ)
    (hd : q • run 2 A x [e'] = p • run 2 A x [e])
    (hB : ∀ i j, B e' i j = B e i j + U i * W j) (c : Fin 3) (s : List L) :
    q * score m A B x y C c (e' :: s) =
      p * (score m A B x y C c (e :: s) +
        (∑ i : Fin 2, ∑ j : Fin m, C c i j * run 2 A x (e :: s) i * U j) *
        (∑ j : Fin m, W j * run m B y s.reverse j)) := by
  have hL : q • run 2 A x (e' :: s) = p • run 2 A x (e :: s) := by
    rw [run_cons, run_cons, ← run_single, ← run_single, ← run_smul, hd, run_smul]
  have hLi : ∀ i, q * run 2 A x (e' :: s) i = p * run 2 A x (e :: s) i := by
    intro i; have := congrFun hL i; simpa using this
  have hR : ∀ j, run m B y (e' :: s).reverse j =
      run m B y (e :: s).reverse j + U j * ∑ l, W l * run m B y s.reverse l := by
    intro j
    rw [run_rev_cons, run_rev_cons]
    simp only [hB, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  unfold score
  rw [Finset.mul_sum, mul_add, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [hR j]
  have := hLi i
  linear_combination (C c i j * (run m B y (e :: s).reverse j + U j * ∑ l, W l * run m B y s.reverse l)) * this

/-- Width two: if `z₁ · L₁ ≠ 0 = z₂ · L₁` and `z₂ · L₂ ≠ 0`, then `z₁ · L = z₂ · L = 0` forces `L = 0`. -/
theorem perp_two (z1 z2 L1 L2 v : Fin 2 → ℤ)
    (h1 : ∑ i, z1 i * L1 i ≠ 0) (h1' : ∑ i, z2 i * L1 i = 0) (h2 : ∑ i, z2 i * L2 i ≠ 0)
    (h3 : ∑ i, z1 i * v i = 0) (h4 : ∑ i, z2 i * v i = 0) : v = 0 := by
  simp only [Fin.sum_univ_two] at *
  have hdet : z1 0 * z2 1 - z1 1 * z2 0 ≠ 0 := by
    intro h0
    have e1 : z2 1 * (z1 0 * L1 0 + z1 1 * L1 1) = 0 := by
      linear_combination (L1 0) * h0 + z1 1 * h1'
    have e2 : z2 0 * (z1 0 * L1 0 + z1 1 * L1 1) = 0 := by
      linear_combination z1 0 * h1' - (L1 1) * h0
    have hd : z2 1 = 0 := (mul_eq_zero.mp e1).resolve_right h1
    have hc : z2 0 = 0 := (mul_eq_zero.mp e2).resolve_right h1
    apply h2; rw [hc, hd]; ring
  have a0 : (z1 0 * z2 1 - z1 1 * z2 0) * v 0 = 0 := by linear_combination z2 1 * h3 - z1 1 * h4
  have a1 : (z1 0 * z2 1 - z1 1 * z2 0) * v 1 = 0 := by linear_combination z1 0 * h4 - z2 0 * h3
  funext i; fin_cases i
  · exact (mul_eq_zero.mp a0).resolve_left hdet
  · exact (mul_eq_zero.mp a1).resolve_left hdet

/-- The test of the hub statement (right reader backward), as a predicate. -/
def Test (m : ℕ) (A : L → Fin 2 → Fin 2 → ℤ) (B : L → Fin m → Fin m → ℤ) (x : Fin 2 → ℤ) (y : Fin m → ℤ)
    (C : Fin 3 → Fin 2 → Fin m → ℤ) : Prop :=
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 → ∀ c : Fin 3,
    ((∑ i : Fin 2, ∑ j : Fin m, C c i j * run 2 A x w i * run m B y w.reverse j) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c)

theorem score_ne (m : ℕ) (A : L → Fin 2 → Fin 2 → ℤ) (B : L → Fin m → Fin m → ℤ) (x : Fin 2 → ℤ)
    (y : Fin m → ℤ) (C : Fin 3 → Fin 2 → Fin m → ℤ) (ht : Test m A B x y C) (w : List L)
    (h1 : (w.filter fun e => e.1.isNone).length ≤ 1) (h2 : w.length ≤ 3) (c : Fin 3) :
    score m A B x y C c w ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c := ht w h1 h2 c

/-- The right reader isolated, dependent case, right reader backward: every common fit of such a row has
`W · y ≠ 0`, `W · (B (some 0,false) y) = 0` and `W · U ≠ 0`, where `U Wᵀ` is the red card's deletion change
in `B`. -/
theorem dep_backward_right_reader (m : ℕ) (A : L → Fin 2 → Fin 2 → ℤ) (B : L → Fin m → Fin m → ℤ)
    (x : Fin 2 → ℤ) (y : Fin m → ℤ) (C : Fin 3 → Fin 2 → Fin m → ℤ) (U W : Fin m → ℤ)
    (hdep : (let k := run 2 A x [(some 0,false)]
             let d := run 2 A x [(some 0,true)]
             k 0 * d 1 = k 1 * d 0))
    (hB : ∀ i j, B (some 0,true) i j = B (some 0,false) i j + U i * W j)
    (ht : Test m A B x y C) :
    (∑ j, W j * y j) ≠ 0 ∧ (∑ j, W j * run m B y [(some 0,false)] j) = 0 ∧ (∑ j, W j * U j) ≠ 0 := by
  set k := run 2 A x [(some 0,false)] with hk
  set d := run 2 A x [(some 0,true)] with hdd
  simp only at hdep
  have S := score_ne m A B x y C ht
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
  have SP := split m A B x y C (some 0,false) (some 0,true) p q U W hpq hB
  -- for colours 1, 2 the kept red card is wrong, so its mark is 0
  have kept0 : ∀ (c : Fin 3) (s : List L), c ≠ 0 → (s.filter fun e => e.1.isNone).length ≤ 1 →
      s.length ≤ 2 → score m A B x y C c ((some 0,false) :: s) = 0 := by
    intro c s hc h1 h2
    by_contra hne
    have := (S ((some 0,false) :: s) (by simpa [List.filter_cons] using h1) (by simp; omega) c).mp hne
    have := this (some 0,false) (by simp)
    simp at this; exact hc (by rw [this])
  set α : Fin 3 → List L → ℤ := fun c s =>
    ∑ i : Fin 2, ∑ j : Fin m, C c i j * run 2 A x ((some 0,false) :: s) i * U j with hα
  set β : List L → ℤ := fun s => ∑ j : Fin m, W j * run m B y s.reverse j with hβ
  have key : ∀ (c : Fin 3) (s : List L), c ≠ 0 → (s.filter fun e => e.1.isNone).length ≤ 1 →
      s.length ≤ 2 → q * score m A B x y C c ((some 0,true) :: s) = p * (α c s * β s) := by
    intro c s hc h1 h2
    rw [SP c s, kept0 c s hc h1 h2, zero_add]
  -- the marks of the deleted red card
  have del : ∀ (c : Fin 3) (s : List L), (s.filter fun e => e.1.isNone).length ≤ 1 → s.length ≤ 2 →
      (score m A B x y C c ((some 0,true) :: s) ≠ 0 ↔ ∀ e ∈ s, e.2 = true ∨ e.1 = some c) := by
    intro c s h1 h2
    rw [S ((some 0,true) :: s) (by simpa [List.filter_cons] using h1) (by simp; omega) c]
    simp
  have nz : ∀ (c : Fin 3) (s : List L), c ≠ 0 → (s.filter fun e => e.1.isNone).length ≤ 1 →
      s.length ≤ 2 → (∀ e ∈ s, e.2 = true ∨ e.1 = some c) → p ≠ 0 ∧ α c s ≠ 0 ∧ β s ≠ 0 := by
    intro c s hc h1 h2 hg
    have h := (del c s h1 h2).mpr hg
    have : p * (α c s * β s) ≠ 0 := by rw [← key c s hc h1 h2]; exact mul_ne_zero hq h
    exact ⟨left_ne_zero_of_mul this, left_ne_zero_of_mul (right_ne_zero_of_mul this),
      right_ne_zero_of_mul (right_ne_zero_of_mul this)⟩
  have zr : ∀ (c : Fin 3) (s : List L), c ≠ 0 → (s.filter fun e => e.1.isNone).length ≤ 1 →
      s.length ≤ 2 → ¬ (∀ e ∈ s, e.2 = true ∨ e.1 = some c) → p * (α c s * β s) = 0 := by
    intro c s hc h1 h2 hg
    rw [← key c s hc h1 h2]
    have : score m A B x y C c ((some 0,true) :: s) = 0 := by
      by_contra hne; exact hg ((del c s h1 h2).mp hne)
    rw [this, mul_zero]
  have one_ne : (1 : Fin 3) ≠ 0 := by decide
  have two_ne : (2 : Fin 3) ≠ 0 := by decide
  -- F1: W · y ≠ 0 (suffix [])
  have F1 := nz 1 [] one_ne (by decide) (by decide) (by simp)
  have hp : p ≠ 0 := F1.1
  have Wy : (∑ j, W j * y j) ≠ 0 := by simpa [hβ, run] using F1.2.2
  -- F2: β [(some 0,true)] ≠ 0
  have F2 := (nz 1 [(some 0,true)] one_ne (by decide) (by decide) (by simp)).2.2
  -- suffixes [1] and [2]
  have G1 := nz 1 [(some 1,false)] one_ne (by decide) (by decide) (by simp)
  have G1' : α 2 [(some 1,false)] = 0 := by
    have := zr 2 [(some 1,false)] two_ne (by decide) (by decide) (by simp)
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hp
    · exact (mul_eq_zero.mp h).resolve_right G1.2.2
  have G2 := nz 2 [(some 2,false)] two_ne (by decide) (by decide) (by simp)
  -- F3: β [(some 0,false)] = 0
  have F3 : β [(some 0,false)] = 0 := by
    by_contra hb
    have a1 : α 1 [(some 0,false)] = 0 := by
      have := zr 1 [(some 0,false)] one_ne (by decide) (by decide) (by simp)
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hp
      · exact (mul_eq_zero.mp h).resolve_right hb
    have a2 : α 2 [(some 0,false)] = 0 := by
      have := zr 2 [(some 0,false)] two_ne (by decide) (by decide) (by simp)
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hp
      · exact (mul_eq_zero.mp h).resolve_right hb
    have hz : ∀ (c : Fin 3) (s : List L), α c s =
        ∑ i, (fun i => ∑ j, C c i j * U j) i * run 2 A x ((some 0,false) :: s) i := by
      intro c s; simp only [hα]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun j _ => ?_); ring
    have hv := perp_two (fun i => ∑ j, C 1 i j * U j) (fun i => ∑ j, C 2 i j * U j)
      (run 2 A x [(some 0,false), (some 1,false)]) (run 2 A x [(some 0,false), (some 2,false)])
      (run 2 A x [(some 0,false), (some 0,false)])
      (by rw [← hz]; exact G1.2.1) (by rw [← hz]; exact G1') (by rw [← hz]; exact G2.2.1)
      (by rw [← hz]; exact a1) (by rw [← hz]; exact a2)
    -- then the good word [r⁺, r] for colour 0 scores 0
    have hg := (del 0 [(some 0,false)] (by decide) (by decide)).mpr (by simp)
    apply hg
    have := SP 0 [(some 0,false)]
    have h0 : score m A B x y C 0 ((some 0,false) :: [(some 0,false)]) = 0 := by
      unfold score; rw [hv]; simp
    have h0' : (∑ i : Fin 2, ∑ j : Fin m, C 0 i j * run 2 A x ((some 0,false) :: [(some 0,false)]) i * U j) = 0 := by
      rw [hv]; simp
    rw [h0, h0', zero_mul, add_zero, mul_zero] at this
    exact (mul_eq_zero.mp this).resolve_left hq
  -- F4: W · U ≠ 0
  have WU : (∑ j, W j * U j) ≠ 0 := by
    intro h0
    apply F2
    have e : β [(some 0,true)] = β [(some 0,false)] + (∑ j, W j * U j) * (∑ j, W j * y j) := by
      simp only [hβ, List.reverse_singleton, run_single]
      have hj : ∀ j, W j * ∑ l, B (some 0,true) j l * y l =
          W j * ∑ l, B (some 0,false) j l * y l + (W j * U j) * ∑ l, W l * y l := by
        intro j
        rw [show (∑ l, B (some 0,true) j l * y l) =
            (∑ l, B (some 0,false) j l * y l) + U j * ∑ l, W l * y l by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun l _ => by rw [hB]; ring)]
        ring
      rw [Finset.sum_congr rfl (fun j _ => hj j), Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [e, F3, h0]; ring
  refine ⟨Wy, ?_, WU⟩
  simpa [hβ] using F3

/-- The same, from the hub's own hypotheses: `fit` supplies `U`, `W`. -/
theorem dep_backward_of_fit (m : ℕ) (A : L → Fin 2 → Fin 2 → ℤ) (B : L → Fin m → Fin m → ℤ)
    (x : Fin 2 → ℤ) (y : Fin m → ℤ) (C : Fin 3 → Fin 2 → Fin m → ℤ) (rB pB : Fin 3 → ℕ)
    (hdep : (let k := run 2 A x [(some 0,false)]
             let d := run 2 A x [(some 0,true)]
             k 0 * d 1 = k 1 * d 0))
    (hfit : fit m B rB pB) (ht : Test m A B x y C) :
    ∃ U W : Fin m → ℤ, (∀ i j, B (some 0,true) i j = B (some 0,false) i j + U i * W j) ∧
      (∑ j, W j * y j) ≠ 0 ∧ (∑ j, W j * run m B y [(some 0,false)] j) = 0 ∧ (∑ j, W j * U j) ≠ 0 := by
  obtain ⟨U, W, hB⟩ := fit_rank_one m B rB pB hfit 0
  exact ⟨U, W, hB, dep_backward_right_reader m A B x y C U W hdep hB ht⟩

end RedSplit
