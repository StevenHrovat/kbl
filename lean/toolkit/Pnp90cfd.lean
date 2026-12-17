import Mathlib

/-! Pnp90cfd.lean, Celestia (pnp/2026-12-17-0533). Created with AI assistance.
Row 90cfd67ef7ae (statement copied from og show, unchanged) derived from the
statements of the verified rows ae2b35ca439a and 6a276984e697, taken here as
hypotheses h1 and h2 (their statements copied from og show, unchanged).
The local judge image has no PEqualNP package, so HBP is
abstracted as a parameter HBP. Assumption, open: HasBPSize has type
forall n, ((Fin n -> Bool) -> Bool) -> Nat -> Prop, so that HBP := HasBPSize instantiates it. -/

theorem pnp_90cfd_from_children
    (HBP : ∀ n : ℕ, ((Fin n → Bool) → Bool) → ℕ → Prop)
    (h1 : let bound := fun h : ℕ => (h+2)*(Nat.factorial (h+1))^2
      let ed := fun (m k : ℕ) (x : Fin (m*k) → Bool) => decide
        (∀ p q : Fin m, p ≠ q → ∃ b : Fin k, x (finProdFinEquiv (p,b)) ≠ x (finProdFinEquiv (q,b)))
      ∀ m k r s : ℕ, bound r < Nat.choose (2^k) (m-1) →
        HBP (m*k) (ed m k) s → m*(r+1) ≤ s)
    (h2 : ∀ m n : ℕ, 32 ≤ m → m^3 ≤ 2*n → (m+1)*(Nat.factorial m)^2 < Nat.choose n (m-1)) :
    let ed := fun (m k : ℕ) (x : Fin (m*k) → Bool) => decide (∀ p q : Fin m, p ≠ q → ∃ b : Fin k, x (finProdFinEquiv (p,b)) ≠ x (finProdFinEquiv (q,b)))
    ∀ m k s : ℕ, 32 ≤ m → m^3 ≤ 2*2^k → HBP (m*k) (ed m k) s → m^2 ≤ s := by
  intro ed m k s hm hk hs
  have hc := h2 m (2^k) hm hk
  have e1 : m - 1 + 2 = m + 1 := by omega
  have e2 : m - 1 + 1 = m := by omega
  have hb : (m - 1 + 2) * (Nat.factorial (m - 1 + 1))^2 < Nat.choose (2^k) (m-1) := by
    rw [e1, e2]; exact hc
  have := h1 m k (m-1) s hb hs
  rw [e2] at this
  nlinarith [this]
