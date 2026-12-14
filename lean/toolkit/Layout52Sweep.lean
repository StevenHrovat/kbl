import Mathlib

/-! Layout52Sweep: the "Layout 52 left forward right backward" family of lead-minted pnp rows is 23 open rows plus one
certified-cut piece, not four. Council hunt/2026-12-14-2147, run-2146-1214, Celestia executor, no worker ask.
Created with AI assistance.

English. `og --hub pnp board --all --json` (2026-12-14 21:49 CET) lists 23 open `prove` rows by lead-equal whose ask
begins "Layout 52 left forward right backward. Red early on both, green late on both, blue early on left only.", each
at its own "Deleted red blue green determinants" pattern, plus the cut piece 813c088201f3 (piece 1 of 2, depth 1) at
pattern left SII, right SII. Layout52Family (README 2cw) bridged four of them. This file bridges the other 19 rows
(statements pasted from og show 2026-12-14 21:5x CET unchanged) to the same `rowStmt` by `Iff.rfl`, and the cut piece
(whose statement adds the antecedent `∃ A, fit A pA sA`) to `weakStmt`. So ONE determinant-free exclusion
`weakStmt ![true,true,false] ![true,false,false]` settles all 24 rows. `rowStmt`, `weakStmt` and `row_of_weak` are
copied from Layout52Family.lean byte for byte (this file is self-contained so it compiles alone).
Necessary-direction only: no row is settled; whether `weakStmt` holds is open.

DMP frame. COUNT: 24 rows, one shape; `p` fixed (A early/early/late, B early/late/late), `s` takes 23 of the
64 patterns. WHY-LINKS: `Iff.rfl` through the `let`s; weakening `fit` by dropping its det clause. TICKS: one `_iff`
per row, one bridge for the piece. BREAK: data for one row is not data for another (each row's own det pattern), so
only a det-free exclusion transfers; 24 rows of one author and one generator are one family, not 24 witnesses. -/

namespace Layout52Sweep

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

/-- Row 46620d394786 (ask pattern left SSS, right IIS), statement pasted from og show unchanged, is the family at its own pattern. -/
theorem row_r46620d394786_iff :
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
    fit A ![true,true,false] ![true,true,true] ∧ fit B ![true,false,false] ![false,false,true] ∧
    ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : I,
      let ok := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
      let z := ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w.reverse) k
      (¬ ok → z = 0) ∧ (w.length ≤ 3 → ok → z ≠ 0)) ↔ rowStmt ![true,true,false] ![true,true,true] ![true,false,false] ![false,false,true] := Iff.rfl

/-- Row 801441051310 (ask pattern left IIS, right ISI), statement pasted from og show unchanged, is the family at its own pattern. -/
theorem row_r801441051310_iff :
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
    fit A ![true,true,false] ![false,false,true] ∧ fit B ![true,false,false] ![false,true,false] ∧
    ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : I,
      let ok := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
      let z := ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w.reverse) k
      (¬ ok → z = 0) ∧ (w.length ≤ 3 → ok → z ≠ 0)) ↔ rowStmt ![true,true,false] ![false,false,true] ![true,false,false] ![false,true,false] := Iff.rfl

/-- Row e56602199598 (ask pattern left SSI, right ISI), statement pasted from og show unchanged, is the family at its own pattern. -/
theorem row_re56602199598_iff :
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
    fit A ![true,true,false] ![true,true,false] ∧ fit B ![true,false,false] ![false,true,false] ∧
    ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : I,
      let ok := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
      let z := ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w.reverse) k
      (¬ ok → z = 0) ∧ (w.length ≤ 3 → ok → z ≠ 0)) ↔ rowStmt ![true,true,false] ![true,true,false] ![true,false,false] ![false,true,false] := Iff.rfl

/-- Row fb1e44601019 (ask pattern left ISS, right SSI), statement pasted from og show unchanged, is the family at its own pattern. -/
theorem row_rfb1e44601019_iff :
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
    fit A ![true,true,false] ![false,true,true] ∧ fit B ![true,false,false] ![true,true,false] ∧
    ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : I,
      let ok := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
      let z := ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w.reverse) k
      (¬ ok → z = 0) ∧ (w.length ≤ 3 → ok → z ≠ 0)) ↔ rowStmt ![true,true,false] ![false,true,true] ![true,false,false] ![true,true,false] := Iff.rfl

/-- Row aa43a211d583 (ask pattern left SIS, right SSI), statement pasted from og show unchanged, is the family at its own pattern. -/
theorem row_raa43a211d583_iff :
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
    fit A ![true,true,false] ![true,false,true] ∧ fit B ![true,false,false] ![true,true,false] ∧
    ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : I,
      let ok := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
      let z := ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w.reverse) k
      (¬ ok → z = 0) ∧ (w.length ≤ 3 → ok → z ≠ 0)) ↔ rowStmt ![true,true,false] ![true,false,true] ![true,false,false] ![true,true,false] := Iff.rfl

/-- Row 7787d4651b1c (ask pattern left SSS, right SSI), statement pasted from og show unchanged, is the family at its own pattern. -/
theorem row_r7787d4651b1c_iff :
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
    fit A ![true,true,false] ![true,true,true] ∧ fit B ![true,false,false] ![true,true,false] ∧
    ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : I,
      let ok := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
      let z := ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w.reverse) k
      (¬ ok → z = 0) ∧ (w.length ≤ 3 → ok → z ≠ 0)) ↔ rowStmt ![true,true,false] ![true,true,true] ![true,false,false] ![true,true,false] := Iff.rfl

/-- Row 1b335ef9ed1b (ask pattern left IIS, right SIS), statement pasted from og show unchanged, is the family at its own pattern. -/
theorem row_r1b335ef9ed1b_iff :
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
    fit A ![true,true,false] ![false,false,true] ∧ fit B ![true,false,false] ![true,false,true] ∧
    ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : I,
      let ok := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
      let z := ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w.reverse) k
      (¬ ok → z = 0) ∧ (w.length ≤ 3 → ok → z ≠ 0)) ↔ rowStmt ![true,true,false] ![false,false,true] ![true,false,false] ![true,false,true] := Iff.rfl

/-- Row c0a6c5cd6625 (ask pattern left SSI, right ISS), statement pasted from og show unchanged, is the family at its own pattern. -/
theorem row_rc0a6c5cd6625_iff :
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
    fit A ![true,true,false] ![true,true,false] ∧ fit B ![true,false,false] ![false,true,true] ∧
    ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : I,
      let ok := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
      let z := ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w.reverse) k
      (¬ ok → z = 0) ∧ (w.length ≤ 3 → ok → z ≠ 0)) ↔ rowStmt ![true,true,false] ![true,true,false] ![true,false,false] ![false,true,true] := Iff.rfl

/-- Row c487032a56cf (ask pattern left SII, right SIS), statement pasted from og show unchanged, is the family at its own pattern. -/
theorem row_rc487032a56cf_iff :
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
    fit A ![true,true,false] ![true,false,false] ∧ fit B ![true,false,false] ![true,false,true] ∧
    ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : I,
      let ok := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
      let z := ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w.reverse) k
      (¬ ok → z = 0) ∧ (w.length ≤ 3 → ok → z ≠ 0)) ↔ rowStmt ![true,true,false] ![true,false,false] ![true,false,false] ![true,false,true] := Iff.rfl

/-- Row a4b2c7893552 (ask pattern left III, right SIS), statement pasted from og show unchanged, is the family at its own pattern. -/
theorem row_ra4b2c7893552_iff :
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
    fit A ![true,true,false] ![false,false,false] ∧ fit B ![true,false,false] ![true,false,true] ∧
    ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : I,
      let ok := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
      let z := ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w.reverse) k
      (¬ ok → z = 0) ∧ (w.length ≤ 3 → ok → z ≠ 0)) ↔ rowStmt ![true,true,false] ![false,false,false] ![true,false,false] ![true,false,true] := Iff.rfl

/-- Row 5b623a82afc4 (ask pattern left SIS, right SIS), statement pasted from og show unchanged, is the family at its own pattern. -/
theorem row_r5b623a82afc4_iff :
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
    fit A ![true,true,false] ![true,false,true] ∧ fit B ![true,false,false] ![true,false,true] ∧
    ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : I,
      let ok := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
      let z := ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w.reverse) k
      (¬ ok → z = 0) ∧ (w.length ≤ 3 → ok → z ≠ 0)) ↔ rowStmt ![true,true,false] ![true,false,true] ![true,false,false] ![true,false,true] := Iff.rfl

/-- Row 26a88edccfc7 (ask pattern left SSI, right SIS), statement pasted from og show unchanged, is the family at its own pattern. -/
theorem row_r26a88edccfc7_iff :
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
    fit A ![true,true,false] ![true,true,false] ∧ fit B ![true,false,false] ![true,false,true] ∧
    ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : I,
      let ok := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
      let z := ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w.reverse) k
      (¬ ok → z = 0) ∧ (w.length ≤ 3 → ok → z ≠ 0)) ↔ rowStmt ![true,true,false] ![true,true,false] ![true,false,false] ![true,false,true] := Iff.rfl

/-- Row edfba5240bb0 (ask pattern left III, right ISS), statement pasted from og show unchanged, is the family at its own pattern. -/
theorem row_redfba5240bb0_iff :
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
    fit A ![true,true,false] ![false,false,false] ∧ fit B ![true,false,false] ![false,true,true] ∧
    ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : I,
      let ok := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
      let z := ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w.reverse) k
      (¬ ok → z = 0) ∧ (w.length ≤ 3 → ok → z ≠ 0)) ↔ rowStmt ![true,true,false] ![false,false,false] ![true,false,false] ![false,true,true] := Iff.rfl

/-- Row 7a9f73831a30 (ask pattern left SSS, right SSS), statement pasted from og show unchanged, is the family at its own pattern. -/
theorem row_r7a9f73831a30_iff :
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
    fit A ![true,true,false] ![true,true,true] ∧ fit B ![true,false,false] ![true,true,true] ∧
    ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : I,
      let ok := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
      let z := ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w.reverse) k
      (¬ ok → z = 0) ∧ (w.length ≤ 3 → ok → z ≠ 0)) ↔ rowStmt ![true,true,false] ![true,true,true] ![true,false,false] ![true,true,true] := Iff.rfl

/-- Row a18c156dd389 (ask pattern left IIS, right ISS), statement pasted from og show unchanged, is the family at its own pattern. -/
theorem row_ra18c156dd389_iff :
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
    fit A ![true,true,false] ![false,false,true] ∧ fit B ![true,false,false] ![false,true,true] ∧
    ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : I,
      let ok := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
      let z := ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w.reverse) k
      (¬ ok → z = 0) ∧ (w.length ≤ 3 → ok → z ≠ 0)) ↔ rowStmt ![true,true,false] ![false,false,true] ![true,false,false] ![false,true,true] := Iff.rfl

/-- Row 42c8bd668b8d (ask pattern left SII, right SSS), statement pasted from og show unchanged, is the family at its own pattern. -/
theorem row_r42c8bd668b8d_iff :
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
    fit A ![true,true,false] ![true,false,false] ∧ fit B ![true,false,false] ![true,true,true] ∧
    ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : I,
      let ok := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
      let z := ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w.reverse) k
      (¬ ok → z = 0) ∧ (w.length ≤ 3 → ok → z ≠ 0)) ↔ rowStmt ![true,true,false] ![true,false,false] ![true,false,false] ![true,true,true] := Iff.rfl

/-- Row a151c05f02e0 (ask pattern left III, right SSS), statement pasted from og show unchanged, is the family at its own pattern. -/
theorem row_ra151c05f02e0_iff :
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
    fit A ![true,true,false] ![false,false,false] ∧ fit B ![true,false,false] ![true,true,true] ∧
    ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : I,
      let ok := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
      let z := ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w.reverse) k
      (¬ ok → z = 0) ∧ (w.length ≤ 3 → ok → z ≠ 0)) ↔ rowStmt ![true,true,false] ![false,false,false] ![true,false,false] ![true,true,true] := Iff.rfl

/-- Row dd35f24d4503 (ask pattern left SSI, right SSS), statement pasted from og show unchanged, is the family at its own pattern. -/
theorem row_rdd35f24d4503_iff :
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
    fit A ![true,true,false] ![true,true,false] ∧ fit B ![true,false,false] ![true,true,true] ∧
    ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : I,
      let ok := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
      let z := ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w.reverse) k
      (¬ ok → z = 0) ∧ (w.length ≤ 3 → ok → z ≠ 0)) ↔ rowStmt ![true,true,false] ![true,true,false] ![true,false,false] ![true,true,true] := Iff.rfl

/-- Row 45f5654bd064 (ask pattern left ISI, right SII), statement pasted from og show unchanged, is the family at its own pattern. -/
theorem row_r45f5654bd064_iff :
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
    fit A ![true,true,false] ![false,true,false] ∧ fit B ![true,false,false] ![true,false,false] ∧
    ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : I,
      let ok := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
      let z := ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w.reverse) k
      (¬ ok → z = 0) ∧ (w.length ≤ 3 → ok → z ≠ 0)) ↔ rowStmt ![true,true,false] ![false,true,false] ![true,false,false] ![true,false,false] := Iff.rfl

/-- Cut piece 813c088201f3 (piece 1 of 2, depth 1; ask pattern left SII, right SII), statement pasted from og show
unchanged: the family's statement under an extra antecedent, so the same det-free exclusion settles it. -/
theorem piece_r813c088201f3_of_weak (h : weakStmt ![true,true,false] ![true,false,false]) :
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
(∃ A : L → M, fit A ![true,true,false] ![true,false,false]) →
  
¬ ∃ (A B : L → M) (x y : V) (P Q : I → Fin 2 → V),
  fit A ![true,true,false] ![true,false,false] ∧ fit B ![true,false,false] ![true,false,false] ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : I,
    let ok := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
    let z := ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w.reverse) k
    (¬ ok → z = 0) ∧ (w.length ≤ 3 → ok → z ≠ 0)) :=
  fun _ => row_of_weak ![true,true,false] ![true,false,false] ![true,false,false] ![true,false,false] h

/-- The 19 rows bridged here, all at once, from one det-free exclusion (with Layout52Family.rows_of_weak for the
other four and `piece_r813c088201f3_of_weak` for the cut piece: 24 rows). -/
theorem rows19_of_weak (h : weakStmt ![true,true,false] ![true,false,false]) :
    rowStmt ![true,true,false] ![true,true,true] ![true,false,false] ![false,false,true] ∧
    rowStmt ![true,true,false] ![false,false,true] ![true,false,false] ![false,true,false] ∧
    rowStmt ![true,true,false] ![true,true,false] ![true,false,false] ![false,true,false] ∧
    rowStmt ![true,true,false] ![false,true,true] ![true,false,false] ![true,true,false] ∧
    rowStmt ![true,true,false] ![true,false,true] ![true,false,false] ![true,true,false] ∧
    rowStmt ![true,true,false] ![true,true,true] ![true,false,false] ![true,true,false] ∧
    rowStmt ![true,true,false] ![false,false,true] ![true,false,false] ![true,false,true] ∧
    rowStmt ![true,true,false] ![true,true,false] ![true,false,false] ![false,true,true] ∧
    rowStmt ![true,true,false] ![true,false,false] ![true,false,false] ![true,false,true] ∧
    rowStmt ![true,true,false] ![false,false,false] ![true,false,false] ![true,false,true] ∧
    rowStmt ![true,true,false] ![true,false,true] ![true,false,false] ![true,false,true] ∧
    rowStmt ![true,true,false] ![true,true,false] ![true,false,false] ![true,false,true] ∧
    rowStmt ![true,true,false] ![false,false,false] ![true,false,false] ![false,true,true] ∧
    rowStmt ![true,true,false] ![true,true,true] ![true,false,false] ![true,true,true] ∧
    rowStmt ![true,true,false] ![false,false,true] ![true,false,false] ![false,true,true] ∧
    rowStmt ![true,true,false] ![true,false,false] ![true,false,false] ![true,true,true] ∧
    rowStmt ![true,true,false] ![false,false,false] ![true,false,false] ![true,true,true] ∧
    rowStmt ![true,true,false] ![true,true,false] ![true,false,false] ![true,true,true] ∧
    rowStmt ![true,true,false] ![false,true,false] ![true,false,false] ![true,false,false] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact row_of_weak _ _ _ _ h

/-- The 23 lead rows' `s` patterns are pairwise distinct: 23 different rows, one statement shape. -/
theorem patterns_distinct :
    ([(![true,true,true], ![false,false,true]), (![false,false,true], ![false,true,false]), (![true,true,false], ![false,true,false]), (![false,true,true], ![true,true,false]), (![true,false,true], ![true,true,false]), (![true,true,true], ![true,true,false]), (![false,false,true], ![true,false,true]), (![true,true,false], ![false,true,true]), (![true,false,false], ![true,false,true]), (![false,false,false], ![true,false,true]), (![true,false,true], ![true,false,true]), (![true,true,false], ![true,false,true]), (![false,false,false], ![false,true,true]), (![true,true,true], ![true,true,true]), (![false,false,true], ![false,true,true]), (![true,false,false], ![true,true,true]), (![false,false,false], ![true,true,true]), (![true,true,false], ![true,true,true]), (![false,true,false], ![true,false,false]), (![true,true,false], ![false,false,false]), (![true,true,false], ![false,false,true]), (![false,true,false], ![false,false,true]), (![true,true,false], ![true,true,false])] : List ((Fin 3 → Bool) × (Fin 3 → Bool))).Nodup := by
  decide

end Layout52Sweep
