import Mathlib

/-!
# Brick 2mg: Sylvester Hadamard Gram identity at `n = 4` (`H Hᵀ = 16 I` on `Fin 16`)

Need evidence [R]: pnp hub encoding-check row under parent `fbaae72b092c`:
- `b54b3fdc9d89` (prove drafted L2 t0 30p): ENCODING CHECK — `ip 4` is the 16×16
  Sylvester Hadamard matrix, `H H = 16 I`.

Quoted formal statement (data only; theorem statement unchanged):
  let ip : ℕ → ℕ → ℕ → ℤ := fun n x y =>
    (-1) ^ (Finset.univ.filter (fun i : Fin n =>
      x.testBit i.val = true ∧ y.testBit i.val = true)).card
  ∀ x y : Fin 16, ∑ z : Fin 16, ip 4 x.val z.val * ip 4 z.val y.val =
    if x = y then 16 else 0

DMP / PDL IM frame (verbose IM):
- SAY: On `Fin 16 = Fin (2^4)`, the Sylvester / Walsh matrix
  `H_{x y} = (-1)^{|{i < 4 : x.bit i ∧ y.bit i}|}` satisfies `H Hᵀ = 16 I`.
- COUNT: 16 × 16 Gram entries; each is a sum of 16 character values (`decide`-scale).
- WHY-LINKS:
  1. [phase 0, 1.0] Define `ip` exactly as the hub statement (popcount of bitwise AND).
  2. [phase 0, 1.0] Kernel `decide` discharges the finite universal claim over `Fin 16 × Fin 16`
     (no `native_decide`).
  3. [phase 0, 1.0] Break isolates one off-diagonal and one diagonal entry.
- TICKS: `ip`, `hadamard_gram_n4`, `break_offdiag_ne_diag`.
- BREAK: Off-diagonal is exactly `0`, not a soft bound: Gram(0,1) = 0 while Gram(0,0) = 16.
- Source: classical Sylvester construction / Walsh functions (encoding check on the pnp
  hub). Mathlib only; no hub imports. Created with AI assistance.
-/

namespace KBL.SylvesterHadamard

open scoped BigOperators

/-- Inner-product character: `(-1)` to the popcount of the bitwise AND on the low `n` bits.
Matches the hub `ip` of row `b54b3fdc9d89` byte-for-byte in meaning. -/
def ip (n x y : ℕ) : ℤ :=
  (-1) ^ (Finset.univ.filter
    (fun i : Fin n => x.testBit i.val = true ∧ y.testBit i.val = true)).card

/-- Gram identity at `n = 4`: `∑ z, ip 4 x z * ip 4 z y = 16` iff `x = y`.
Closed `∀` so kernel `decide` sees no free variables. -/
theorem hadamard_gram_n4 :
    ∀ x y : Fin 16,
      ∑ z : Fin 16, ip 4 x.val z.val * ip 4 z.val y.val =
        if x = y then (16 : ℤ) else 0 := by
  decide

/-- BREAK: off-diagonal Gram entry is exactly 0, diagonal is 16. -/
theorem break_offdiag_ne_diag :
    (∑ z : Fin 16, ip 4 (0 : Fin 16).val z.val * ip 4 z.val (1 : Fin 16).val) = 0 ∧
      (∑ z : Fin 16, ip 4 (0 : Fin 16).val z.val * ip 4 z.val (0 : Fin 16).val) = 16 := by
  constructor
  · simpa using hadamard_gram_n4 (0 : Fin 16) (1 : Fin 16)
  · simpa using hadamard_gram_n4 (0 : Fin 16) (0 : Fin 16)

end KBL.SylvesterHadamard
