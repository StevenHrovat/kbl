import Mathlib

/-!
# Saturation: a sum of lower bounds that already meets its ceiling forces every term to the bound

Built in council session pnp/2026-12-12-1925 (run-1923, Entropy executor, no worker ask).
Created with AI assistance.

Need (Steven 22:46: "deliver the tools that are needed not just those thought are needed"): four
pnp window rows opened 19:17-19:22 CET 2026-12-12 share one step, read from `og show` (statements
byte for byte below):
* 1c06d5ec6a97 "At the exact multiplicity ceiling, every orientation fiber must be saturated. Sum
  over the binary words." (fibres of `w : Fin t → Fin m → Fin 2`, each `≤ d`, `d * 2^m ≤ t`);
* 509215f28b79 "When rounded row demand saturates capacity, force exact rounded loads on every
  fibre." (`Fin 25`, widths six and nine, total 540, rounded demand 180);
* 675f5c1c4891 and e469b4d9ca8e, the per-fibre lower bounds those counts start from (`Fin 30`).

English first: if `f i ≤ g i` for every `i` in a finite set and `∑ g ≤ ∑ f`, then `f i = g i` for
every `i` (`saturate`). Two shapes reach it: a fibre count (the fibres of a map partition the
domain, so their sizes sum to its size, `fibre_saturate`), and a capacity count (per-fibre demand
in units of three below a total, `row_509215f28b79`). The per-fibre step is pure arithmetic on
`ℕ` (`omega`), including the truncated subtraction `26 - u i`.

DMP frame: COUNT = the total; WHY-LINK = each term is pinned between its lower bound and the
shared ceiling; TICK = one fibre; BREAK = drop the ceiling (`∑ g ≤ ∑ f`) and one fibre may carry
the slack (`saturate_needs_ceiling`, a two-fibre counterexample). DMP gloss [S] only: O-ETM-1's
"step counts add" is the same additive accounting, nothing more is claimed.
-/

namespace Saturation

open Finset

/-- The brick: terms bounded below whose sum does not exceed the sum of the bounds are equal to
the bounds. -/
theorem saturate {ι : Type*} (s : Finset ι) (f g : ι → ℕ) (hle : ∀ i ∈ s, f i ≤ g i)
    (hsum : ∑ i ∈ s, g i ≤ ∑ i ∈ s, f i) : ∀ i ∈ s, f i = g i := by
  have h1 : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := sum_le_sum hle
  exact (sum_eq_sum_iff_of_le hle).1 (le_antisymm h1 hsum)

/-- Same brick, upper-bound form: terms bounded above by `d` whose sum reaches `card * d` are
all `d`. -/
theorem saturate_const {ι : Type*} (s : Finset ι) (f : ι → ℕ) (d : ℕ) (hle : ∀ i ∈ s, f i ≤ d)
    (hsum : s.card * d ≤ ∑ i ∈ s, f i) : ∀ i ∈ s, f i = d := by
  have := saturate s f (fun _ => d) hle (by simpa [sum_const, smul_eq_mul] using hsum)
  exact this

/-- Break: without the ceiling the conclusion fails (two fibres, bounds 0, values 0 and 1). -/
theorem saturate_needs_ceiling :
    ¬ ∀ (f g : Fin 2 → ℕ), (∀ i, f i ≤ g i) → ∀ i, f i = g i := by
  intro h
  have := h (fun _ => 0) (fun i => i.val) (fun _ => Nat.zero_le _) 1
  simp at this

/-- Fibre form: the fibres of any map out of a finite type sum to its size, so fibres bounded
by `d` whose number times `d` is at most the size are all of size `d`. -/
theorem fibre_saturate {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (w : α → β)
    (d : ℕ) (hle : ∀ b, Fintype.card {a : α // w a = b} ≤ d)
    (hd : d * Fintype.card β ≤ Fintype.card α) : ∀ b, Fintype.card {a : α // w a = b} = d := by
  classical
  have hcard : ∀ b, Fintype.card {a : α // w a = b} = (univ.filter (fun a => w a = b)).card :=
    fun b => Fintype.card_subtype _
  have hsum : (univ : Finset α).card = ∑ b ∈ (univ : Finset β), (univ.filter (fun a => w a = b)).card :=
    card_eq_sum_card_fiberwise (fun x _ => mem_univ _)
  intro b
  rw [hcard b]
  refine saturate_const univ (fun b => (univ.filter (fun a => w a = b)).card) d
    (fun b _ => hcard b ▸ hle b) ?_ b (mem_univ _)
  rw [← hsum, card_univ, card_univ, mul_comm]
  exact hd

/-- Row 1c06d5ec6a97, statement byte for byte from `og show`. -/
theorem row_1c06d5ec6a97 : ∀ (m t d : ℕ) (w : Fin t → Fin m → Fin 2),
    (∀ b, Fintype.card {a : Fin t // w a = b} ≤ d) → d * 2^m ≤ t →
    ∀ b, Fintype.card {a : Fin t // w a = b} = d := by
  intro m t d w hle hd
  exact fibre_saturate w d hle (by simpa [Fintype.card_fun, Fintype.card_fin] using hd)

/-- Per-fibre step of row 675f5c1c4891 (statement byte for byte from `og show`). -/
theorem row_675f5c1c4891 : ∀ (u x y : Fin 30 → ℕ), (∀ i, 20 ≤ u i + 6 * x i + 9 * y i) →
    ∀ i, (22 - u i) / 3 ≤ 2 * x i + 3 * y i := by
  intro u x y h i
  have := h i
  omega

/-- Per-fibre step of row e469b4d9ca8e (statement byte for byte from `og show`). -/
theorem row_e469b4d9ca8e : ∀ (u x y : Fin 30 → ℕ), (∀ i, 20 ≤ u i + 6 * x i + 9 * y i) →
    ∀ i, u i = 0 → 21 ≤ 6 * x i + 9 * y i := by
  intro u x y h i hu
  have := h i
  omega

/-- Row 509215f28b79, statement byte for byte from `og show`: the per-fibre bound
(`omega`, as in row 675f5c1c4891), then `saturate`. -/
theorem row_509215f28b79 : ∀ (u x y : Fin 25 → ℕ), (∀ i, 24 ≤ u i + 6 * x i + 9 * y i) →
    (∑ i, (6 * x i + 9 * y i)) ≤ 540 → (∑ i, ((26 - u i) / 3)) = 180 →
    ∀ i, 2 * x i + 3 * y i = (26 - u i) / 3 := by
  intro u x y h hcap hdem i
  set f : Fin 25 → ℕ := fun i => (26 - u i) / 3 with hf
  set g : Fin 25 → ℕ := fun i => 2 * x i + 3 * y i with hg
  have hle : ∀ i ∈ (univ : Finset (Fin 25)), f i ≤ g i := by
    intro i _
    have := h i
    simp only [hf, hg]
    omega
  have h3 : ∑ i, (6 * x i + 9 * y i) = 3 * ∑ i, g i := by
    rw [mul_sum]
    refine sum_congr rfl (fun i _ => ?_)
    simp only [hg]
    ring
  have hc : 3 * ∑ i, g i ≤ 540 := by rw [← h3]; exact hcap
  have hd : ∑ i, f i = 180 := hdem
  have hsum : ∑ i ∈ (univ : Finset (Fin 25)), g i ≤ ∑ i ∈ (univ : Finset (Fin 25)), f i := by
    rw [hd]
    omega
  exact (saturate univ f g hle hsum i (mem_univ _)).symm

end Saturation

#print axioms Saturation.saturate
#print axioms Saturation.fibre_saturate
#print axioms Saturation.row_1c06d5ec6a97
#print axioms Saturation.row_509215f28b79
#print axioms Saturation.row_675f5c1c4891
#print axioms Saturation.row_e469b4d9ca8e
#print axioms Saturation.saturate_needs_ceiling
