import Mathlib

/-!
# SpanReduce: row ed451d9c797b reduces to one span claim (lean/toolkit/README 2ga)

Created with AI assistance (pnp/2026-12-17-0249, council run-0249-1217, Celestia).

Row ed451d9c797b (parent 371c0711e921) asks: if the scores C pass the exact test through
length 30 (passN T x C 30), then C (phase u) d kills st T x u for every legal word u that is
not clean for d. The definitions below copy the row's lets (phase, go, st, legal, clean, passN,
marked, shortSet) word for word as defs.

Theorem reduce: the row's conclusion follows from passN 30 plus the span claim
  for every legal u and every letter a in u, st T x u lies in the ℚ-span of shortSet T x (phase u) a.
This is the "final step" of the row's recorded outside dead end, now checked; the span claim
itself (hspan) is NOT proved here and stays the open hard part. A tool, not a proof of the row.
-/

namespace SpanReduce

abbrev I := Fin 3
abbrev L := Option I × Bool
abbrev W := List L
abbrev V := Fin 9 → ℚ
abbrev F := V →ₗ[ℚ] ℚ
abbrev R := Bool → L → V →ₗ[ℚ] V
abbrev S := Bool → I → F

def phase (w : W) : Bool := decide (w.length % 2 = 1)
def go (T : R) (b : Bool) (u : V) (w : W) : Bool × V := w.foldl (fun z e ↦ (!z.1, T z.1 e z.2)) (b,u)
def st (T : R) (x : V) (w : W) : V := (go T false x w).2
def legal (w : W) : Prop :=
  (w.filter fun a ↦ a.1.isNone).length ≤ 1 ∧ (w.length ≤ 3 ∨ (w.filter fun a ↦ !a.2).length ≤ 2)
def clean (d : I) (w : W) : Prop := ∀ e ∈ w, e.2 = true ∨ e.1 = some d
def passN (T : R) (x : V) (C : S) (n : ℕ) : Prop :=
  ∀ w : W, legal w → w.length ≤ n → ∀ d, (C (phase w) d (st T x w) ≠ 0 ↔ clean d w)
def marked (a : L) (b : Bool) (w : W) : Prop := legal w ∧ phase w = b ∧ a ∈ w
def shortSet (T : R) (x : V) (b : Bool) (a : L) : Set V :=
  Set.range (fun w : {w : W // marked a b w ∧ w.length ≤ 29} ↦ st T x w.val)

/-- A word that is not clean for d carries a deleted letter whose colour is not d. -/
theorem bad_letter (d : I) (u : W) (h : ¬ clean d u) : ∃ a ∈ u, a.2 = false ∧ a.1 ≠ some d := by
  unfold clean at h
  push_neg at h
  obtain ⟨e, he, h1, h2⟩ := h
  refine ⟨e, he, ?_, h2⟩
  cases h' : e.2 <;> simp_all

/-- Every short state marked by such a letter, in the same phase, is killed by C (phase u) d. -/
theorem short_zero (T : R) (x : V) (C : S) (hp : passN T x C 30) (u : W) (d : I) (a : L)
    (ha2 : a.2 = false) (ha1 : a.1 ≠ some d) :
    ∀ v ∈ shortSet T x (phase u) a, C (phase u) d v = 0 := by
  rintro v ⟨⟨w, ⟨hl, hph, haw⟩, hlen⟩, rfl⟩
  have hnc : ¬ clean d w := by
    intro hc
    rcases hc a haw with h | h <;> simp_all
  have key := hp w hl (by omega) d
  show C (phase u) d (st T x w) = 0
  rw [← hph]
  by_contra hne
  exact hnc (key.mp hne)

/-- The row's conclusion from passN 30 and the span claim hspan (open). -/
theorem reduce (T : R) (x : V) (C : S) (hp : passN T x C 30)
    (hspan : ∀ u : W, legal u → ∀ a ∈ u, st T x u ∈ Submodule.span ℚ (shortSet T x (phase u) a)) :
    ∀ (u : W) (d : I), legal u → ¬ clean d u → C (phase u) d (st T x u) = 0 := by
  intro u d hl hc
  obtain ⟨a, hau, ha2, ha1⟩ := bad_letter d u hc
  have key : Submodule.span ℚ (shortSet T x (phase u) a) ≤ LinearMap.ker (C (phase u) d) := by
    rw [Submodule.span_le]
    intro v hv
    exact short_zero T x C hp u d a ha2 ha1 v hv
  exact LinearMap.mem_ker.mp (key (hspan u hl a hau))

end SpanReduce
