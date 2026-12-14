import Mathlib

/-! Layout52Family: the four lead-minted pnp rows "Layout 52 left forward right backward" seen open on the board
(749046375370, og show 2026-12-14 20:5x CET, pnp/2026-12-14-2050; 7ee450518c56, 19a038a56862, 45a15896980f, og show
2026-12-14 21:3x CET, pnp/2026-12-14-2131) are ONE statement with four determinant patterns. Council pnp/2026-12-14-2131,
run-2129-1214, Celestia executor, no worker ask. Created with AI assistance.

English. The four row statements agree byte for byte except the `s` arguments of `fit` (the "Deleted red blue green
determinants" pattern of the ask: left SSI/SSI/ISI/SSI, right III/IIS/IIS/SSI); the `p` arguments (early/late) are the
same in all four. Each row is `rowStmt pA sA pB sB` by `Iff.rfl` (the four `row_*_iff` lines, statements pasted from
og show unchanged). Dropping the determinant clause from `fit` gives `weakStmt pA pB`, and `row_of_weak` proves that ONE
determinant-free exclusion settles all four rows at once (and any later row of this family with other `s`).
Necessary-direction only: no row is settled here, and data for one row (a fit with its own det pattern) is NOT data for
another; a proof that never uses `det` is the only kind that transfers.

DMP frame. COUNT: four rows, one shape, two free slots per side (`p`, `s`); `p` fixed, `s` varies. WHY-LINKS: `Iff.rfl`
(definitional unfolding of `let`), weakening `fit` to `fitW`. TICKS: `row_of_weak`, `row_*_iff`, `rows_of_weak`.
BREAK: the converse fails as a transfer: an exclusion that uses the det pattern settles only its own row; BadRestart
(README 2cu) never uses `det`, so its necessary conditions hold for all four rows unchanged (an echo, no new weight). -/

namespace Layout52Family

open Matrix

/-- The family's statement with the four pattern arguments free (otherwise the rows' text, byte for byte). -/
def rowStmt (pA sA pB sB : Fin 3 → Bool) : Prop :=
  let I := Fin 3
  let V := I → ℤ
  let M := Matrix I I ℤ
  let L := Option I × Bool
  let fit := fun (A : L → M) (p s : I → Bool) =>
    ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
    ∀ c : I, ((A (some c,true)).det = 0 ↔ s c = true) ∧
      ∃ (a b : V) (h : ℤ), ∀ i j,
        A (some c,false) i j = A (none,false) i j + a i * b j ∧
        A (some c,true) i j = A (some c,false) i j +
          (if p c then u i else u i + h * a i) * (if p c then v j + h * b j else v j)
  let run := fun (A : L → M) (x : V) (w : List L) => w.foldl (fun z e => (A e).mulVec z) x
  let out := fun (P : I → Fin 2 → V) (c : I) (z : V) (k : Fin 2) => ∑ i, P c k i * z i
  ¬ ∃ (A B : L → M) (x y : V) (P Q : I → Fin 2 → V),
    fit A pA sA ∧ fit B pB sB ∧
    ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : I,
      let ok := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
      let z := ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w.reverse) k
      (¬ ok → z = 0) ∧ (w.length ≤ 3 → ok → z ≠ 0)

/-- The same statement with the determinant clause of `fit` dropped (`fit`'s second slot `_s` is then unused; `pA`, `pB` only fill it). -/
def weakStmt (pA pB : Fin 3 → Bool) : Prop :=
  let I := Fin 3
  let V := I → ℤ
  let M := Matrix I I ℤ
  let L := Option I × Bool
  let fit := fun (A : L → M) (p _s : I → Bool) =>
    ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
    ∀ c : I,
      ∃ (a b : V) (h : ℤ), ∀ i j,
        A (some c,false) i j = A (none,false) i j + a i * b j ∧
        A (some c,true) i j = A (some c,false) i j +
          (if p c then u i else u i + h * a i) * (if p c then v j + h * b j else v j)
  let run := fun (A : L → M) (x : V) (w : List L) => w.foldl (fun z e => (A e).mulVec z) x
  let out := fun (P : I → Fin 2 → V) (c : I) (z : V) (k : Fin 2) => ∑ i, P c k i * z i
  ¬ ∃ (A B : L → M) (x y : V) (P Q : I → Fin 2 → V),
    fit A pA pA ∧ fit B pB pB ∧
    ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : I,
      let ok := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
      let z := ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w.reverse) k
      (¬ ok → z = 0) ∧ (w.length ≤ 3 → ok → z ≠ 0)

/-- One determinant-free exclusion settles the family for every determinant pattern. -/
theorem row_of_weak (pA pB sA sB : Fin 3 → Bool) (h : weakStmt pA pB) : rowStmt pA sA pB sB := by
  intro hex
  apply h
  obtain ⟨A, B, x, y, P, Q, hA, hB, hw⟩ := hex
  refine ⟨A, B, x, y, P, Q, ?_, ?_, hw⟩
  · obtain ⟨u, v, h1, h2⟩ := hA
    exact ⟨u, v, h1, fun c => (h2 c).2⟩
  · obtain ⟨u, v, h1, h2⟩ := hB
    exact ⟨u, v, h1, fun c => (h2 c).2⟩

/-- Row 749046375370, statement pasted from og show unchanged, is the family at its own pattern. -/
theorem row_r749046375370_iff :
  (let I := Fin 3
  let V := I → ℤ
  let M := Matrix I I ℤ
  let L := Option I × Bool
  let fit := fun (A : L → M) (p s : I → Bool) =>
    ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
    ∀ c : I, ((A (some c,true)).det = 0 ↔ s c = true) ∧
      ∃ (a b : V) (h : ℤ), ∀ i j,
        A (some c,false) i j = A (none,false) i j + a i * b j ∧
        A (some c,true) i j = A (some c,false) i j +
          (if p c then u i else u i + h * a i) * (if p c then v j + h * b j else v j)
  let run := fun (A : L → M) (x : V) (w : List L) => w.foldl (fun z e => (A e).mulVec z) x
  let out := fun (P : I → Fin 2 → V) (c : I) (z : V) (k : Fin 2) => ∑ i, P c k i * z i
  ¬ ∃ (A B : L → M) (x y : V) (P Q : I → Fin 2 → V),
    fit A ![true,true,false] ![true,true,false] ∧ fit B ![true,false,false] ![false,false,false] ∧
    ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : I,
      let ok := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
      let z := ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w.reverse) k
      (¬ ok → z = 0) ∧ (w.length ≤ 3 → ok → z ≠ 0)) ↔ rowStmt ![true,true,false] ![true,true,false] ![true,false,false] ![false,false,false] := Iff.rfl

/-- Row 7ee450518c56, statement pasted from og show unchanged, is the family at its own pattern. -/
theorem row_r7ee450518c56_iff :
  (let I := Fin 3
  let V := I → ℤ
  let M := Matrix I I ℤ
  let L := Option I × Bool
  let fit := fun (A : L → M) (p s : I → Bool) =>
    ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
    ∀ c : I, ((A (some c,true)).det = 0 ↔ s c = true) ∧
      ∃ (a b : V) (h : ℤ), ∀ i j,
        A (some c,false) i j = A (none,false) i j + a i * b j ∧
        A (some c,true) i j = A (some c,false) i j +
          (if p c then u i else u i + h * a i) * (if p c then v j + h * b j else v j)
  let run := fun (A : L → M) (x : V) (w : List L) => w.foldl (fun z e => (A e).mulVec z) x
  let out := fun (P : I → Fin 2 → V) (c : I) (z : V) (k : Fin 2) => ∑ i, P c k i * z i
  ¬ ∃ (A B : L → M) (x y : V) (P Q : I → Fin 2 → V),
    fit A ![true,true,false] ![true,true,false] ∧ fit B ![true,false,false] ![false,false,true] ∧
    ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : I,
      let ok := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
      let z := ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w.reverse) k
      (¬ ok → z = 0) ∧ (w.length ≤ 3 → ok → z ≠ 0)) ↔ rowStmt ![true,true,false] ![true,true,false] ![true,false,false] ![false,false,true] := Iff.rfl

/-- Row 19a038a56862, statement pasted from og show unchanged, is the family at its own pattern. -/
theorem row_r19a038a56862_iff :
  (let I := Fin 3
  let V := I → ℤ
  let M := Matrix I I ℤ
  let L := Option I × Bool
  let fit := fun (A : L → M) (p s : I → Bool) =>
    ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
    ∀ c : I, ((A (some c,true)).det = 0 ↔ s c = true) ∧
      ∃ (a b : V) (h : ℤ), ∀ i j,
        A (some c,false) i j = A (none,false) i j + a i * b j ∧
        A (some c,true) i j = A (some c,false) i j +
          (if p c then u i else u i + h * a i) * (if p c then v j + h * b j else v j)
  let run := fun (A : L → M) (x : V) (w : List L) => w.foldl (fun z e => (A e).mulVec z) x
  let out := fun (P : I → Fin 2 → V) (c : I) (z : V) (k : Fin 2) => ∑ i, P c k i * z i
  ¬ ∃ (A B : L → M) (x y : V) (P Q : I → Fin 2 → V),
    fit A ![true,true,false] ![false,true,false] ∧ fit B ![true,false,false] ![false,false,true] ∧
    ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : I,
      let ok := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
      let z := ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w.reverse) k
      (¬ ok → z = 0) ∧ (w.length ≤ 3 → ok → z ≠ 0)) ↔ rowStmt ![true,true,false] ![false,true,false] ![true,false,false] ![false,false,true] := Iff.rfl

/-- Row 45a15896980f, statement pasted from og show unchanged, is the family at its own pattern. -/
theorem row_r45a15896980f_iff :
  (let I := Fin 3
  let V := I → ℤ
  let M := Matrix I I ℤ
  let L := Option I × Bool
  let fit := fun (A : L → M) (p s : I → Bool) =>
    ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
    ∀ c : I, ((A (some c,true)).det = 0 ↔ s c = true) ∧
      ∃ (a b : V) (h : ℤ), ∀ i j,
        A (some c,false) i j = A (none,false) i j + a i * b j ∧
        A (some c,true) i j = A (some c,false) i j +
          (if p c then u i else u i + h * a i) * (if p c then v j + h * b j else v j)
  let run := fun (A : L → M) (x : V) (w : List L) => w.foldl (fun z e => (A e).mulVec z) x
  let out := fun (P : I → Fin 2 → V) (c : I) (z : V) (k : Fin 2) => ∑ i, P c k i * z i
  ¬ ∃ (A B : L → M) (x y : V) (P Q : I → Fin 2 → V),
    fit A ![true,true,false] ![true,true,false] ∧ fit B ![true,false,false] ![true,true,false] ∧
    ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : I,
      let ok := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
      let z := ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w.reverse) k
      (¬ ok → z = 0) ∧ (w.length ≤ 3 → ok → z ≠ 0)) ↔ rowStmt ![true,true,false] ![true,true,false] ![true,false,false] ![true,true,false] := Iff.rfl

/-- The weak exclusion settles all four rows. -/
theorem rows_of_weak (h : weakStmt ![true,true,false] ![true,false,false]) :
    rowStmt ![true,true,false] ![true,true,false] ![true,false,false] ![false,false,false] ∧
    rowStmt ![true,true,false] ![true,true,false] ![true,false,false] ![false,false,true] ∧
    rowStmt ![true,true,false] ![false,true,false] ![true,false,false] ![false,false,true] ∧
    rowStmt ![true,true,false] ![true,true,false] ![true,false,false] ![true,true,false] :=
  ⟨row_of_weak _ _ _ _ h, row_of_weak _ _ _ _ h, row_of_weak _ _ _ _ h, row_of_weak _ _ _ _ h⟩

end Layout52Family
