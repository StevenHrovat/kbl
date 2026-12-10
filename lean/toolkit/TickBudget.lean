import Mathlib

/-!
# TickBudget: step budgets that chain, with the polynomial arithmetic done once

The snag it eases: every "this reduction is poly-time" piece on the P vs NP hub ends in the same
budget arithmetic, "stage 1 costs T₁ ticks, hands over something of size L, stage 2 costs T₂ ticks
on that size, so the whole costs T₁ + T₂ ∘ L ticks, which is again a polynomial in the input size".
Here that arithmetic is proved once, for `c * (n+1)^k` budgets, which is the shape the hub's own
DTIME bounds use. This file does NOT build any Turing machine; it only settles the ledger sum.
DMP primitive: an ETM's runs chain and their step counts add (council etm-pack PACK.md, O-ETM-1).
-/

namespace Dmp

/-- `f` is bounded by a polynomial: for some `c` and `k`, `f n ≤ c * (n+1)^k` for every size `n`. -/
def PolyBdd (f : ℕ → ℕ) : Prop := ∃ c k : ℕ, ∀ n, f n ≤ c * (n + 1) ^ k

/-- A constant number of ticks is a polynomial budget. -/
theorem PolyBdd.const (c : ℕ) : PolyBdd (fun _ => c) :=
  ⟨c, 0, fun n => by simp⟩

/-- Reading the input costs a polynomial budget: `n` ticks for size `n`. -/
theorem PolyBdd.id : PolyBdd (fun n => n) :=
  ⟨1, 1, fun n => by simp⟩

/-- Anything below a polynomial budget is a polynomial budget. -/
theorem PolyBdd.of_le {f g : ℕ → ℕ} (h : ∀ n, f n ≤ g n) (hg : PolyBdd g) : PolyBdd f := by
  obtain ⟨c, k, hc⟩ := hg
  exact ⟨c, k, fun n => (h n).trans (hc n)⟩

/-- Two polynomial budgets added are a polynomial budget (two stages one after the other). -/
theorem PolyBdd.add {f g : ℕ → ℕ} (hf : PolyBdd f) (hg : PolyBdd g) :
    PolyBdd (fun n => f n + g n) := by
  obtain ⟨c₁, k₁, h₁⟩ := hf
  obtain ⟨c₂, k₂, h₂⟩ := hg
  refine ⟨c₁ + c₂, max k₁ k₂, fun n => ?_⟩
  have e₁ : (n + 1) ^ k₁ ≤ (n + 1) ^ max k₁ k₂ := Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)
  have e₂ : (n + 1) ^ k₂ ≤ (n + 1) ^ max k₁ k₂ := Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _)
  calc f n + g n ≤ c₁ * (n + 1) ^ k₁ + c₂ * (n + 1) ^ k₂ := Nat.add_le_add (h₁ n) (h₂ n)
    _ ≤ c₁ * (n + 1) ^ max k₁ k₂ + c₂ * (n + 1) ^ max k₁ k₂ :=
        Nat.add_le_add (Nat.mul_le_mul_left _ e₁) (Nat.mul_le_mul_left _ e₂)
    _ = (c₁ + c₂) * (n + 1) ^ max k₁ k₂ := by ring

/-- Two polynomial budgets multiplied are a polynomial budget (a loop that runs a polynomial
number of times over a polynomial body). -/
theorem PolyBdd.mul {f g : ℕ → ℕ} (hf : PolyBdd f) (hg : PolyBdd g) :
    PolyBdd (fun n => f n * g n) := by
  obtain ⟨c₁, k₁, h₁⟩ := hf
  obtain ⟨c₂, k₂, h₂⟩ := hg
  refine ⟨c₁ * c₂, k₁ + k₂, fun n => ?_⟩
  calc f n * g n ≤ (c₁ * (n + 1) ^ k₁) * (c₂ * (n + 1) ^ k₂) := Nat.mul_le_mul (h₁ n) (h₂ n)
    _ = (c₁ * c₂) * (n + 1) ^ (k₁ + k₂) := by ring

/-- Feeding the output size of one stage into the budget of the next stays polynomial:
`T₂ (L n)` is a polynomial budget when `T₂` and the output size `L` are. -/
theorem PolyBdd.comp {f g : ℕ → ℕ} (hf : PolyBdd f) (hg : PolyBdd g) :
    PolyBdd (fun n => f (g n)) := by
  obtain ⟨c₁, k₁, h₁⟩ := hf
  obtain ⟨c₂, k₂, h₂⟩ := hg
  refine ⟨c₁ * (c₂ + 1) ^ k₁, k₂ * k₁, fun n => ?_⟩
  have hp : 1 ≤ (n + 1) ^ k₂ := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hg1 : g n + 1 ≤ (c₂ + 1) * (n + 1) ^ k₂ := by
    calc g n + 1 ≤ c₂ * (n + 1) ^ k₂ + 1 := Nat.add_le_add_right (h₂ n) 1
      _ ≤ c₂ * (n + 1) ^ k₂ + (n + 1) ^ k₂ := Nat.add_le_add_left hp _
      _ = (c₂ + 1) * (n + 1) ^ k₂ := by ring
  calc f (g n) ≤ c₁ * (g n + 1) ^ k₁ := h₁ (g n)
    _ ≤ c₁ * ((c₂ + 1) * (n + 1) ^ k₂) ^ k₁ :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg1 _)
    _ = (c₁ * (c₂ + 1) ^ k₁) * (n + 1) ^ (k₂ * k₁) := by rw [mul_pow, ← pow_mul]; ring

/-- Two stages chained: stage 1 costs `T₁ n`, hands over something of size `L n`, stage 2 costs
`T₂ (L n)`, and reading the input costs `n + 1`; if all three of `T₁`, `T₂`, `L` are polynomial
then the whole ledger `T₁ n + T₂ (L n) + n + 1` is polynomial in the input size `n`. -/
theorem chain_budget {T₁ T₂ L : ℕ → ℕ} (h₁ : PolyBdd T₁) (h₂ : PolyBdd T₂) (hL : PolyBdd L) :
    PolyBdd (fun n => T₁ n + T₂ (L n) + n + 1) :=
  ((h₁.add (h₂.comp hL)).add PolyBdd.id).add (PolyBdd.const 1)

/-- The same statement with `PolyBdd` unfolded, as it would be written in a hub task. -/
theorem chain_budget_unfolded (T₁ T₂ L : ℕ → ℕ)
    (h₁ : ∃ c k : ℕ, ∀ n, T₁ n ≤ c * (n + 1) ^ k)
    (h₂ : ∃ c k : ℕ, ∀ n, T₂ n ≤ c * (n + 1) ^ k)
    (hL : ∃ c k : ℕ, ∀ n, L n ≤ c * (n + 1) ^ k) :
    ∃ c k : ℕ, ∀ n, T₁ n + T₂ (L n) + n + 1 ≤ c * (n + 1) ^ k :=
  chain_budget h₁ h₂ hL

end Dmp

#print axioms Dmp.PolyBdd.add
#print axioms Dmp.PolyBdd.mul
#print axioms Dmp.PolyBdd.comp
#print axioms Dmp.chain_budget
#print axioms Dmp.chain_budget_unfolded
