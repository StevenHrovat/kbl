import Mathlib

/-! # AG25PartnerSlots: the partner criterion for residual slots on the AG25 table (kbl toolkit brick)
Created with AI assistance (council pnp/2026-12-13-2145, run-2145, Celestia (formerly Entropy)).
Need: pnp row 9a7ed630b99f (og show 2026-12-13 21:49 CET, prove open L2 54p, owner lead-not-equal), ASK
quoted: "Use the checked partner criterion, retaining slot multiplicity." Same 25 by 30 table `M` as
AG25LocalWitness (2bj). The row's own statement is proved below as `t_9a7ed630b99f` (staged hand-in,
not yet handed in: the pnp door refused this session's one take).
English: for each of the eight second masks k and each point p shared by the first opening A and the
second opening B k, if twelve residual slots R t (each of height at least 6) fill the gaps at p (every
column where p is zero lies in C A, in C B, or in C (R t) for a slot t holding p), then p lies in at
least two slots.
Partner criterion (the row's ASK, "checked partner criterion, retaining slot multiplicity"): let U be the
residual columns of p (zero at p, outside C A and C B) and P the partners of p, the rows zero on all of U.
A single slot covering all of U lies inside P. By kernel `decide` (lemma `concrete`), U is nonempty and
|P| ≤ 5 < 6 for all 16 pairs (k, p) (census: |P| is 2 or 3). So no slot set with one holder (or none)
fills the gaps: at least two slots hold p.
DMP frame (COUNT): 8 masks, 16 pairs (k, p), one partner set each; WHY-LINKS: one holder forces the
whole residual set into one slot, so the slot sits inside the partner set; TICKS: decide + card bound;
BREAK: the bound needs U nonempty (else zero slots would do) and |P| < 6 (else one slot of height 6
inside P would fill the gaps); both checked by the kernel, neither assumed.
Brick: `slot_lemma` (generic, any table), `concrete` (this table, kernel decide). -/

namespace KBL.AG25P

def M : List ℕ := [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
def Z (x : Fin 25) (y : Fin 30) : Prop := (M.getD x.val 0).testBit y.val = false
instance (x : Fin 25) (y : Fin 30) : Decidable (Z x y) := by unfold Z; infer_instance
def C (S : Finset (Fin 25)) : Finset (Fin 30) := Finset.univ.filter (fun j => ∀ i ∈ S, Z i j)
def A : Finset (Fin 25) := {0,1,5,6,13,23}
def B (k : ℕ) : Finset (Fin 25) := Finset.univ.filter (fun x : Fin 25 => k.testBit x.val = true)

theorem concrete : ∀ k ∈ ([8496,8722,9225,9226,9234,9256,9264,9288] : List ℕ), ∀ p ∈ A ∩ B k,
    (∃ j, Z p j ∧ j ∉ C A ∧ j ∉ C (B k)) ∧
    (Finset.univ.filter fun q => ∀ j, Z p j → j ∉ C A → j ∉ C (B k) → Z q j).card ≤ 5 := by
  decide +kernel


/-- Partner criterion, generic: if the residual set is nonempty and every slot that covers all of it
lies in a partner set of size ≤ 5, then a covering by height-≥6 slots uses at least two holders. -/
theorem slot_lemma {Zt : Fin 25 → Fin 30 → Prop} (CA CB : Finset (Fin 30)) (p : Fin 25)
    (R : Fin 12 → Finset (Fin 25)) (P : Finset (Fin 25))
    (h6 : ∀ t, 6 ≤ (R t).card)
    (hcov : ∀ j, Zt p j → j ∈ CA ∨ j ∈ CB ∨ ∃ t, p ∈ R t ∧ ∀ i ∈ R t, Zt i j)
    (hU : ∃ j, Zt p j ∧ j ∉ CA ∧ j ∉ CB)
    (hPmem : ∀ q, (∀ j, Zt p j → j ∉ CA → j ∉ CB → Zt q j) → q ∈ P)
    (hP : P.card ≤ 5) :
    2 ≤ (Finset.univ.filter fun t => p ∈ R t).card := by
  by_contra h
  have h1 : (Finset.univ.filter fun t => p ∈ R t).card ≤ 1 := by omega
  rw [Finset.card_le_one] at h1
  obtain ⟨j0, hz0, hA0, hB0⟩ := hU
  obtain ⟨t0, hp0, -⟩ : ∃ t, p ∈ R t ∧ ∀ i ∈ R t, Zt i j0 := by
    rcases hcov j0 hz0 with h | h | h
    · exact absurd h hA0
    · exact absurd h hB0
    · exact h
  have hsub : R t0 ⊆ P := by
    intro q hq
    apply hPmem
    intro j hz hA hB
    rcases hcov j hz with h | h | ⟨t, hpt, ht⟩
    · exact absurd h hA
    · exact absurd h hB
    · have : t = t0 := h1 t (by simp [hpt]) t0 (by simp [hp0])
      subst this
      exact ht q hq
  have := Finset.card_le_card hsub
  have := h6 t0
  omega

end KBL.AG25P

theorem t_9a7ed630b99f :   let M : List ℕ := [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
  let Z := fun (x : Fin 25) (y : Fin 30) => (M.getD x.val 0).testBit y.val = false
  let C := fun S : Finset (Fin 25) => Finset.univ.filter (fun j => ∀ i ∈ S, Z i j)
  let A : Finset (Fin 25) := {0,1,5,6,13,23}
  ∀ k ∈ ([8496,8722,9225,9226,9234,9256,9264,9288] : List ℕ),
   let B := Finset.univ.filter (fun x : Fin 25 => k.testBit x.val = true)
   ∀ p ∈ A ∩ B, ∀ R : Fin 12 → Finset (Fin 25),
   (∀ t, 6 ≤ (R t).card) →
   (∀ j, Z p j → j ∈ C A ∨ j ∈ C B ∨ ∃ t, p ∈ R t ∧ j ∈ C (R t)) →
   2 ≤ (Finset.univ.filter (fun t => p ∈ R t)).card := by
  intro M' Z' C' A' k hk B' p hp R h6 hcov
  have hc := KBL.AG25P.concrete k hk p hp
  refine KBL.AG25P.slot_lemma (Zt := Z') (C' A') (C' B') p R _ h6 ?_ hc.1 ?_ hc.2
  · intro j hj
    rcases hcov j hj with h | h | ⟨t, ht, hj'⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨t, ht, (Finset.mem_filter.mp hj').2⟩)
  · intro q hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩
