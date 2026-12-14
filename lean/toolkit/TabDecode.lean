import Mathlib

/-! TabDecode: the digit table of pnp row 32e2b4f41d7c (layout 94) read out, and the layout-9 one-argument
`fit` of pnp row 7a71e32d5dba as the `p = r` instance of the two-argument `fit` of the same family.
Need line (council opengoat/hunter/MAP.md, hunt desk state block {Q-deskhunt-001}): "32e2b4f41d7c (layout 94,
...): finrank-6 / span condition over ℚ on words up to length 35; not measured. Map: none." Its `fit A`/`fit B`
take `tab [..] ` arguments whose ranks are hidden behind the code 650. Rows read first-hand (og show
2026-12-14 21:0x CET, council hunt/2026-12-14-2102, run-2100-1214, Celestia executor, no worker ask).
Created with AI assistance.

English: in 32e2b4f41d7c, `tab l c = l.getD ((650 / 10^c) % 10) 0` reads list entries 0, 5, 6 for
colours 0, 1, 2, so its readers are `fit A ![2,1,1] ![2,0,0]` and `fit B ![0,1,1] ![0,1,0]`. In
7a71e32d5dba (layout 9) the readers are `fit A ![2,1,1]`, `fit B ![0,1,1]` with the one-argument `fit`,
which is exactly the two-argument `fit` at `p = r` (the `p c ≤ k < r c` sum is empty). So the two rows share
their rank vectors and differ only in `p`: on colours 1 and 2 of reader A and on colour 2 of reader B
(`p = 0` there in layout 94, `p = r = 1` in layout 9); everywhere else the two `fit`s coincide. Necessary bookkeeping only: no row is settled here.

DMP frame. COUNT: one digit code (650 → 0,5,6), four lists, one empty-sum lemma, one iff.
WHY-LINKS: `tab_*` (decide on the row's own `tab`), `sum_empty`, `fit9_iff_fit_self`, `rows_share_r`.
TICKS: the lemmas below. BREAK: `p` is not irrelevant in general: `p_matters` shows the two-argument update
at `p = 0` and at `p = r = 1` differ on a concrete instance, so the rows really are different rows. -/

namespace TabDecode

abbrev I := Fin 3
abbrev V := I → ℤ
abbrev M := I → I → ℤ
abbrev L := Option (Fin 3) × Bool

/-- `tab` of row 32e2b4f41d7c, byte for byte. -/
def tab := fun (l : List ℕ) (c : Fin 3) => l.getD ((650 / 10^c.val) % 10) 0

/-- the two-argument `fit` of row 32e2b4f41d7c (layout 94), byte for byte; 2772ad2eeeff states the same text on one line. -/
def fit := fun (A : L → M) (r p : Fin 3 → ℕ) =>
  ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → V) (h : Fin 2 → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)

/-- the one-argument `fit` of row 7a71e32d5dba (layout 9), byte for byte. -/
def fit9 := fun (A:L→M) (r:I→ℕ) =>
 ∃u v:V, (∀i j, A (none,true) i j=A (none,false) i j + u i*v j) ∧
 ∀c, ∃(a b:Fin 2→V) (h:Fin 2→ℤ), ∀i j,
  A (some c,false) i j=A (none,false) i j + (∑ k:Fin 2, if k.val<r c then a k i*b k j else 0) ∧
  A (some c,true) i j=A (some c,false) i j + u i*(v j + ∑ k:Fin 2, if k.val<r c then h k*b k j else 0)

theorem tab_A_r : tab [2,2,2,1,1,1,1,0,0,0] = ![2,1,1] := by
  funext c; fin_cases c <;> rfl
theorem tab_A_p : tab [2,1,0,1,1,0,0,0,0,0] = ![2,0,0] := by
  funext c; fin_cases c <;> rfl
theorem tab_B_r : tab [0,0,0,1,1,1,1,2,2,2] = ![0,1,1] := by
  funext c; fin_cases c <;> rfl
theorem tab_B_p : tab [0,0,0,1,0,1,0,2,1,0] = ![0,1,0] := by
  funext c; fin_cases c <;> rfl

/-- the digits 650 reads: entries 0, 5, 6. -/
theorem tab_digits (l : List ℕ) : tab l 0 = l.getD 0 0 ∧ tab l 1 = l.getD 5 0 ∧ tab l 2 = l.getD 6 0 := by
  refine ⟨rfl, rfl, rfl⟩

theorem sum_empty (n : ℕ) (f : Fin 2 → ℤ) :
    (∑ k : Fin 2, if n ≤ k.val ∧ k.val < n then f k else 0) = 0 :=
  Finset.sum_eq_zero fun k _ => ite_eq_right_iff.mpr (fun h => absurd h (by omega))

/-- layout 9's `fit` is the two-argument `fit` at `p = r`. -/
theorem fit9_iff_fit_self (A : L → M) (r : I → ℕ) : fit9 A r ↔ fit A r r := by
  simp only [fit9, fit, sum_empty, add_zero]

/-- 32e2b4f41d7c's readers, decoded. -/
theorem row32e2_readers (A B : L → M) :
    (fit A (tab [2,2,2,1,1,1,1,0,0,0]) (tab [2,1,0,1,1,0,0,0,0,0]) ↔ fit A ![2,1,1] ![2,0,0]) ∧
    (fit B (tab [0,0,0,1,1,1,1,2,2,2]) (tab [0,0,0,1,0,1,0,2,1,0]) ↔ fit B ![0,1,1] ![0,1,0]) := by
  rw [tab_A_r, tab_A_p, tab_B_r, tab_B_p]; exact ⟨Iff.rfl, Iff.rfl⟩

/-- 7a71e32d5dba's readers in the two-argument form: same `r` as 32e2b4f41d7c, `p = r`. -/
theorem rows_share_r (A B : L → M) :
    (fit9 A ![2,1,1] ↔ fit A ![2,1,1] ![2,1,1]) ∧ (fit9 B ![0,1,1] ↔ fit B ![0,1,1] ![0,1,1]) :=
  ⟨fit9_iff_fit_self A _, fit9_iff_fit_self B _⟩

/-- the colours where the two rows' `p` differ: 1 and 2 for reader A, only 2 for reader B. -/
theorem p_differ :
    (∀ c : Fin 3, (![2,0,0] : Fin 3 → ℕ) c = ![2,1,1] c ↔ c = 0) ∧
    (∀ c : Fin 3, (![0,1,0] : Fin 3 → ℕ) c = ![0,1,1] c ↔ c ≠ 2) := by
  constructor <;> intro c <;> fin_cases c <;> decide

/-- BREAK: the true-update factor at `r c = 1` with `p c = 0` vs `p c = 1` differs (u = 1, v = 0,
`h 0 = a 0 = b 0 = 1`: values 0 and 1): `p` is a real parameter. -/
theorem p_matters :
    let f := fun (p : ℕ) =>
      ((1:ℤ) + ∑ k : Fin 2, if p ≤ k.val ∧ k.val < 1 then (1:ℤ) * 1 else 0) *
      ((0:ℤ) + ∑ k : Fin 2, if k.val < p then (1:ℤ) * 1 else 0)
    f 0 ≠ f 1 := by
  decide

end TabDecode

#print axioms TabDecode.fit9_iff_fit_self
#print axioms TabDecode.row32e2_readers
#print axioms TabDecode.p_matters
