import Mathlib

/-!
# F3Probe: reading the coefficients of a quadratic off its values on `ZMod 3`

Council pnp/2026-12-12-1120 (run-1119), Entropy, no worker ask. Need evidence: pnp row
6255384203cf (60p, family def70cc553bd, owner lead-equal): "Prove the obstruction from
normalized equations for arbitrary g and affine h removed. ... Extract mixed and unit square
constraints, then contradict rejection at the two forbidden origins."

Over `ZMod 3`, a quadratic in two probe coordinates is determined on few points, and three
fixed sums read off the pieces the row asks for, whatever the constant and linear parts are
(so free unknowns such as `g u v`, `L`, `D`, `E`, `F` cancel inside one direction `(u,v)`):
* `f3_mixed`: `Q 1 1 + 2 Q 1 2 + 2 Q 2 1 + Q 2 2` is the mixed `xt` coefficient (only the
  four points with both coordinates nonzero are used, so it works at every direction);
* `f3_square`: `2 (Q 0 + Q 1 + Q 2)` is the `x²` coefficient (needs all three `x`);
* `f3_origin`: `2 (Q 1 + Q 2)` is `Q 0` plus the `x²` coefficient, so the value at a
  forbidden origin `x = 0` is fixed by the two allowed values and the leading coefficient.
Created with AI assistance.
-/

namespace F3Probe

/-- The mixed coefficient of a two-variable quadratic over `ZMod 3`, read on `{1,2}²`. -/
theorem f3_mixed (A B M X T K : ZMod 3) :
    let Q := fun x t : ZMod 3 => A*x^2 + B*t^2 + M*x*t + X*x + T*t + K
    Q 1 1 + 2 * Q 1 2 + 2 * Q 2 1 + Q 2 2 = M := by
  simp only
  ring_nf
  reduce_mod_char

/-- The square coefficient of a one-variable quadratic over `ZMod 3`, read on all of `ZMod 3`. -/
theorem f3_square (A X K : ZMod 3) :
    let Q := fun x : ZMod 3 => A*x^2 + X*x + K
    2 * (Q 0 + Q 1 + Q 2) = A := by
  simp only
  ring_nf
  reduce_mod_char

/-- The value at the forbidden origin `x = 0` from the two allowed values and the square coefficient. -/
theorem f3_origin (A X K : ZMod 3) :
    let Q := fun x : ZMod 3 => A*x^2 + X*x + K
    2 * (Q 1 + Q 2) = Q 0 + A := by
  simp only
  ring_nf
  reduce_mod_char

/-- Coefficient core over `ZMod 3` (decided). For one index, the mixed `xt` coefficients at the
directions (1,0), (2,0), (0,1), (1,1) and the `x²` coefficient on the direction (0,1) all vanish;
if the second slope `s` is nonzero, the first forbidden-origin defect `a p² + b p` vanishes.
Created with AI assistance. -/
theorem zmod3_core (p q r s a b c : ZMod 3)
    (g10 : 2*a*p*q + b*q + c*p = 0) (g20 : 2*a*(2*p)*(2*q) + b*(2*q) + c*(2*p) = 0)
    (g01 : 2*a*r*s + b*s + c*r = 0) (g11 : 2*a*(p+r)*(q+s) + b*(q+s) + c*(p+r) = 0)
    (x01 : a*r^2 + b*r = 0) (hs : s ≠ 0) : a*p^2 + b*p = 0 := by
  revert p q r s a b c
  decide

/-- Two-coordinate scalar witness obstruction (6255384203cf, family def70cc553bd).
Read each allowed equation as a quadratic `Q(x,t)` in the probe coordinates. Over `ZMod 3`,
`Σ_{x,t∈{1,2}} x·t·Q(x,t)` is the mixed coefficient `2aαβ + bβ + cα` (α = p u + r v, β = q u + s v),
`-Σ_x Q(x,1)` on the direction (0,1) is the unit-square coefficient `a r² + b r`, and
`2(Q(1,0)+Q(2,0))` on the direction (1,0) is `Q(0,0) + a p² + b p` (the forbidden origin).
So the first origin is rejected only where `a p² + b p ≠ 0`, the second only where
`a s² + c s ≠ 0`; `zmod3_core` shows the first forces `s = 0`, which kills the second.
`g`, `L`, `D`, `E`, `F` may depend on `(u,v)` arbitrarily: every extraction stays inside one `(u,v)`.
Created with AI assistance. -/
theorem row_6255384203cf : ∀ (I : Type) (a b c : I → ZMod 3) (p q r s : ZMod 3) (g : ZMod 3 → ZMod 3 → ZMod 3) (L D E F : I → ZMod 3 → ZMod 3 → ZMod 3), let P := fun x t u v => ∀ i, let z := g u v+(p*u+r*v)*x+(q*u+s*v)*t; a i*z^2+(b i*x+c i*t+L i u v)*z+D i u v*x+E i u v*t+F i u v=0; (∀ x t u v, (x=0 → u=0) → (t=0 → v=0) → P x t u v) → P 0 0 1 0 ∨ P 0 0 0 1 := by
  intro I a b c p q r s g L D E F
  simp only
  intro h
  by_cases hs : s = 0
  · right
    intro i
    have e1 := h 0 1 0 1 (by decide) (by decide) i
    have e2 := h 0 2 0 1 (by decide) (by decide) i
    linear_combination (norm := skip) 2*e1 + 2*e2 - (a i * s + c i) * hs
    ring_nf
    reduce_mod_char
  · left
    intro i
    have key : a i * p^2 + b i * p = 0 := by
      have h11 := h 1 1 1 0 (by decide) (by decide) i
      have h12 := h 1 2 1 0 (by decide) (by decide) i
      have h21 := h 2 1 1 0 (by decide) (by decide) i
      have h22 := h 2 2 1 0 (by decide) (by decide) i
      have k11 := h 1 1 2 0 (by decide) (by decide) i
      have k12 := h 1 2 2 0 (by decide) (by decide) i
      have k21 := h 2 1 2 0 (by decide) (by decide) i
      have k22 := h 2 2 2 0 (by decide) (by decide) i
      have m11 := h 1 1 0 1 (by decide) (by decide) i
      have m12 := h 1 2 0 1 (by decide) (by decide) i
      have m21 := h 2 1 0 1 (by decide) (by decide) i
      have m22 := h 2 2 0 1 (by decide) (by decide) i
      have n11 := h 1 1 1 1 (by decide) (by decide) i
      have n12 := h 1 2 1 1 (by decide) (by decide) i
      have n21 := h 2 1 1 1 (by decide) (by decide) i
      have n22 := h 2 2 1 1 (by decide) (by decide) i
      have x0 := h 0 1 0 1 (by decide) (by decide) i
      have x2 := h 2 1 0 1 (by decide) (by decide) i
      have g10 : 2*a i*p*q + b i*q + c i*p = 0 := by
        linear_combination (norm := skip) h11 + 2*h12 + 2*h21 + h22
        ring_nf
        reduce_mod_char
      have g20 : 2*a i*(2*p)*(2*q) + b i*(2*q) + c i*(2*p) = 0 := by
        linear_combination (norm := skip) k11 + 2*k12 + 2*k21 + k22
        ring_nf
        reduce_mod_char
      have g01 : 2*a i*r*s + b i*s + c i*r = 0 := by
        linear_combination (norm := skip) m11 + 2*m12 + 2*m21 + m22
        ring_nf
        reduce_mod_char
      have g11 : 2*a i*(p+r)*(q+s) + b i*(q+s) + c i*(p+r) = 0 := by
        linear_combination (norm := skip) n11 + 2*n12 + 2*n21 + n22
        ring_nf
        reduce_mod_char
      have x01 : a i*r^2 + b i*r = 0 := by
        linear_combination (norm := skip) 2*x0 + 2*m11 + 2*x2
        ring_nf
        reduce_mod_char
      exact zmod3_core p q r s (a i) (b i) (c i) g10 g20 g01 g11 x01 hs
    have e1 := h 1 0 1 0 (by decide) (by decide) i
    have e2 := h 2 0 1 0 (by decide) (by decide) i
    linear_combination (norm := skip) 2*e1 + 2*e2 - key
    ring_nf
    reduce_mod_char

end F3Probe
