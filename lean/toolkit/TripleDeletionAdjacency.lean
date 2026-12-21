import Mathlib

/-!
# BFR (2011) Triple-Deletion Surviving-Index Adjacency Library (`TripleDeletionAdjacency`)

Created with AI assistance (pnp/2026-12-21-0204, Celestia).

DMP / PDL IM Frame:
- COUNT: four surviving block lengths `a b c d : ℕ` separated by three deleted elements at input
  positions `a`, `a + 1 + b`, `a + 1 + b + 1 + c`, with the two middle blocks transposed in output
  order `[0, a), [a, a + c), [a + c, a + c + b), [a + c + b, a + c + b + d)`.
- WHY-LINKS:
  1. `bfr_fresh_adjacency_cuts` (exact statement of hub row `6084bb42e3da`, t1 L2 36p):
     any consecutive output pair `(i,j), (p,q)` with `j + 1 = q` is a fresh adjacency (`i + 1 ≠ p`)
     iff `q` sits at one of the three output joins `a`, `a + c`, or `a + c + b`, even when empty
     blocks make joins coincide.
  2. `bfr_suffix_join_iff` (exact statement of hub row `5e4e2ba1f87d`, t1 L2 36p):
     the suffix join `q = a + c + b` contributes a fresh adjacency iff both the pre-suffix output
     and the suffix are nonempty (`1 ≤ a + c + b ∧ 1 ≤ d`).
  3. `bfr_empty_first_middle_crossing` (exact statement of hub row `7f39026f092e`, t1 L2 30p):
     when `b = 0` and `1 ≤ c`, the unique crossing from `i ≤ a + c + 1` to `a + c + 3 ≤ p` is
     `(i, p) = (a + c + 1, a + c + 3)`.
  4. `bfr_triple_deletion_adjacency_bundle`: composed conjunction of all three statements.
- TICKS: finite block case splits (`rcases`) + linear arithmetic (`omega`); constructive (0 axioms).
- BREAK: three tightness break tests confirming `1 ≤ d`, `1 ≤ a + c + b`, and `b = 0` are each
  essential (`break_suffix_join_needs_d_pos`, `break_suffix_join_needs_prefix_pos`,
  `break_empty_middle_needs_b_zero`).
- Source: OpenGoat `pnp` BFR (2011) triple-deletion family (parent `b8c717eb1285`):
  rows `5e4e2ba1f87d` (36p), `6084bb42e3da` (36p), `7f39026f092e` (30p). Mathlib only.
-/

namespace KBL.TripleDeletionAdjacency

/-- Exact statement of OpenGoat `pnp` row `6084bb42e3da` (t1 L2 36p):
locate every fresh adjacency by its output cut `q ∈ {a, a + c, a + c + b}`. -/
theorem bfr_fresh_adjacency_cuts :
    ∀ (a b c d : ℕ), let R := fun i j : ℕ ↦ (∃ h : ℕ, h+1 ≤ a ∧ i=h ∧ j=h) ∨ (∃ h : ℕ, h+1 ≤ b ∧ i=a+1+h ∧ j=a+c+h) ∨ (∃ h : ℕ, h+1 ≤ c ∧ i=a+1+b+1+h ∧ j=a+h) ∨ (∃ h : ℕ, h+1 ≤ d ∧ i=a+1+b+1+c+1+h ∧ j=a+c+b+h); ∀ i j p q : ℕ, R i j → R p q → j+1=q → (i+1 ≠ p ↔ q=a ∨ q=a+c ∨ q=a+c+b) := by
  intro a b c d R i j p q hij hpq hstep
  rcases hij with ⟨h1, hh1, hi, hj⟩ | ⟨h1, hh1, hi, hj⟩ | ⟨h1, hh1, hi, hj⟩ | ⟨h1, hh1, hi, hj⟩ <;>
  rcases hpq with ⟨h2, hh2, hp, hq⟩ | ⟨h2, hh2, hp, hq⟩ | ⟨h2, hh2, hp, hq⟩ | ⟨h2, hh2, hp, hq⟩ <;>
  omega

/-- Exact statement of OpenGoat `pnp` row `5e4e2ba1f87d` (t1 L2 36p):
exact criterion for the suffix join `a + c + b` to contribute a fresh adjacency. -/
theorem bfr_suffix_join_iff :
    ∀ (a b c d : ℕ), let R := fun i j : ℕ ↦ (∃ h : ℕ, h+1 ≤ a ∧ i=h ∧ j=h) ∨ (∃ h : ℕ, h+1 ≤ b ∧ i=a+1+h ∧ j=a+c+h) ∨ (∃ h : ℕ, h+1 ≤ c ∧ i=a+1+b+1+h ∧ j=a+h) ∨ (∃ h : ℕ, h+1 ≤ d ∧ i=a+1+b+1+c+1+h ∧ j=a+c+b+h); ((∃ i j p : ℕ, R i j ∧ R p (a+c+b) ∧ j+1=a+c+b ∧ i+1 ≠ p) ↔ 1 ≤ a+c+b ∧ 1 ≤ d) := by
  intro a b c d R
  constructor
  · rintro ⟨i, j, p, -, hp, hj, -⟩
    rcases hp with ⟨h, hh, -, hq⟩ | ⟨h, hh, -, hq⟩ | ⟨h, hh, -, hq⟩ | ⟨h, hh, -, hq⟩ <;> omega
  · rintro ⟨habc, hd⟩
    have hp : R (a + 1 + b + 1 + c + 1 + 0) (a + c + b) :=
      Or.inr (Or.inr (Or.inr ⟨0, by omega, rfl, by omega⟩))
    by_cases hb : 1 ≤ b
    · refine ⟨a + 1 + (b - 1), a + c + (b - 1), a + 1 + b + 1 + c + 1 + 0, ?_, hp, by omega, by omega⟩
      exact Or.inr (Or.inl ⟨b - 1, by omega, rfl, rfl⟩)
    · by_cases hc : 1 ≤ c
      · refine ⟨a + 1 + b + 1 + (c - 1), a + (c - 1), a + 1 + b + 1 + c + 1 + 0, ?_, hp, by omega, by omega⟩
        exact Or.inr (Or.inr (Or.inl ⟨c - 1, by omega, rfl, rfl⟩))
      · refine ⟨a - 1, a - 1, a + 1 + b + 1 + c + 1 + 0, ?_, hp, by omega, by omega⟩
        exact Or.inl ⟨a - 1, by omega, rfl, rfl⟩

/-- Exact statement of OpenGoat `pnp` row `7f39026f092e` (t1 L2 30p):
when `b = 0` and `1 ≤ c`, the unique crossing from `i ≤ a+c+1` to `a+c+3 ≤ p` is `(a+c+1, a+c+3)`. -/
theorem bfr_empty_first_middle_crossing :
    ∀ (a b c d : ℕ), let R := fun i j : ℕ ↦ (∃ h : ℕ, h+1 ≤ a ∧ i=h ∧ j=h) ∨ (∃ h : ℕ, h+1 ≤ b ∧ i=a+1+h ∧ j=a+c+h) ∨ (∃ h : ℕ, h+1 ≤ c ∧ i=a+1+b+1+h ∧ j=a+h) ∨ (∃ h : ℕ, h+1 ≤ d ∧ i=a+1+b+1+c+1+h ∧ j=a+c+b+h); ∀ i j p q : ℕ, R i j → R p q → b=0 → 1 ≤ c → i ≤ a+c+1 → a+c+3 ≤ p → (j+1=q ↔ i=a+c+1 ∧ p=a+c+3) := by
  intro a b c d R i j p q hij hpq hb hc hi hp
  rcases hij with ⟨h1, hh1, hi1, hj1⟩ | ⟨h1, hh1, hi1, hj1⟩ | ⟨h1, hh1, hi1, hj1⟩ | ⟨h1, hh1, hi1, hj1⟩ <;>
  rcases hpq with ⟨h2, hh2, hp2, hq2⟩ | ⟨h2, hh2, hp2, hq2⟩ | ⟨h2, hh2, hp2, hq2⟩ | ⟨h2, hh2, hp2, hq2⟩ <;>
  omega

/-- Composed BFR (2011) triple-deletion adjacency bundle covering all 3 rows (`6084bb42e3da`,
`5e4e2ba1f87d`, `7f39026f092e`). -/
theorem bfr_triple_deletion_adjacency_bundle :
    (∀ (a b c d : ℕ), let R := fun i j : ℕ ↦ (∃ h : ℕ, h+1 ≤ a ∧ i=h ∧ j=h) ∨ (∃ h : ℕ, h+1 ≤ b ∧ i=a+1+h ∧ j=a+c+h) ∨ (∃ h : ℕ, h+1 ≤ c ∧ i=a+1+b+1+h ∧ j=a+h) ∨ (∃ h : ℕ, h+1 ≤ d ∧ i=a+1+b+1+c+1+h ∧ j=a+c+b+h); ∀ i j p q : ℕ, R i j → R p q → j+1=q → (i+1 ≠ p ↔ q=a ∨ q=a+c ∨ q=a+c+b)) ∧
    (∀ (a b c d : ℕ), let R := fun i j : ℕ ↦ (∃ h : ℕ, h+1 ≤ a ∧ i=h ∧ j=h) ∨ (∃ h : ℕ, h+1 ≤ b ∧ i=a+1+h ∧ j=a+c+h) ∨ (∃ h : ℕ, h+1 ≤ c ∧ i=a+1+b+1+h ∧ j=a+h) ∨ (∃ h : ℕ, h+1 ≤ d ∧ i=a+1+b+1+c+1+h ∧ j=a+c+b+h); ((∃ i j p : ℕ, R i j ∧ R p (a+c+b) ∧ j+1=a+c+b ∧ i+1 ≠ p) ↔ 1 ≤ a+c+b ∧ 1 ≤ d)) ∧
    (∀ (a b c d : ℕ), let R := fun i j : ℕ ↦ (∃ h : ℕ, h+1 ≤ a ∧ i=h ∧ j=h) ∨ (∃ h : ℕ, h+1 ≤ b ∧ i=a+1+h ∧ j=a+c+h) ∨ (∃ h : ℕ, h+1 ≤ c ∧ i=a+1+b+1+h ∧ j=a+h) ∨ (∃ h : ℕ, h+1 ≤ d ∧ i=a+1+b+1+c+1+h ∧ j=a+c+b+h); ∀ i j p q : ℕ, R i j → R p q → b=0 → 1 ≤ c → i ≤ a+c+1 → a+c+3 ≤ p → (j+1=q ↔ i=a+c+1 ∧ p=a+c+3)) :=
  ⟨bfr_fresh_adjacency_cuts, bfr_suffix_join_iff, bfr_empty_first_middle_crossing⟩

/-- Break test 1: `d = 0` destroys the suffix-join witness even when `a = b = c = 1`. -/
theorem break_suffix_join_needs_d_pos :
    let a := 1; let b := 1; let c := 1; let d := 0
    let R := fun i j : ℕ ↦ (∃ h : ℕ, h+1 ≤ a ∧ i=h ∧ j=h) ∨ (∃ h : ℕ, h+1 ≤ b ∧ i=a+1+h ∧ j=a+c+h) ∨ (∃ h : ℕ, h+1 ≤ c ∧ i=a+1+b+1+h ∧ j=a+h) ∨ (∃ h : ℕ, h+1 ≤ d ∧ i=a+1+b+1+c+1+h ∧ j=a+c+b+h)
    ¬ ∃ i j p : ℕ, R i j ∧ R p (a+c+b) ∧ j+1=a+c+b ∧ i+1 ≠ p := by
  intro a b c d R h
  have := (bfr_suffix_join_iff a b c d).mp h
  omega

/-- Break test 2: `a = b = c = 0` destroys the suffix-join witness even when `d = 1`. -/
theorem break_suffix_join_needs_prefix_pos :
    let a := 0; let b := 0; let c := 0; let d := 1
    let R := fun i j : ℕ ↦ (∃ h : ℕ, h+1 ≤ a ∧ i=h ∧ j=h) ∨ (∃ h : ℕ, h+1 ≤ b ∧ i=a+1+h ∧ j=a+c+h) ∨ (∃ h : ℕ, h+1 ≤ c ∧ i=a+1+b+1+h ∧ j=a+h) ∨ (∃ h : ℕ, h+1 ≤ d ∧ i=a+1+b+1+c+1+h ∧ j=a+c+b+h)
    ¬ ∃ i j p : ℕ, R i j ∧ R p (a+c+b) ∧ j+1=a+c+b ∧ i+1 ≠ p := by
  intro a b c d R h
  have := (bfr_suffix_join_iff a b c d).mp h
  omega

/-- Break test 3: `b = 1` breaks the `b = 0` crossing characterization (`j + 1 = q` holds for
`i = 1, p = 5` when `a = 0, b = 1, c = 1, d = 1`, because block 2 inserts output index 1). -/
theorem break_empty_middle_needs_b_zero :
    let a := 0; let b := 1; let c := 1; let d := 1
    let R := fun i j : ℕ ↦ (∃ h : ℕ, h+1 ≤ a ∧ i=h ∧ j=h) ∨ (∃ h : ℕ, h+1 ≤ b ∧ i=a+1+h ∧ j=a+c+h) ∨ (∃ h : ℕ, h+1 ≤ c ∧ i=a+1+b+1+h ∧ j=a+h) ∨ (∃ h : ℕ, h+1 ≤ d ∧ i=a+1+b+1+c+1+h ∧ j=a+c+b+h)
    ∃ i j p q : ℕ, R i j ∧ R p q ∧ i ≤ a+c+1 ∧ a+c+3 ≤ p ∧ j+1=q ∧ ¬ (i=a+c+1 ∧ p=a+c+3) := by
  refine ⟨1, 1, 5, 2, ?_, ?_, by omega, by omega, by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨0, by omega, rfl, rfl⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨0, by omega, rfl, rfl⟩))

end KBL.TripleDeletionAdjacency
