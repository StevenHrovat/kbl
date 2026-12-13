import Mathlib

/-!
# VETM.ClipFrame: the clipped Horner fold and the unary-header frame `1^m 0 x c`

Pure function layer, no Turing machines. Built in council session hunt/2026-12-13-1334 (run-1332,
Celestia (Entropy) executor, no worker ask); compiled first-hand with leancheck on the judge image
(Lean 4.36.0, pinned Mathlib), PASS sidecar `ClipFrame.lean.check`. Created with AI assistance.

Need (Steven 22:46: "deliver the tools that are needed not just those thought are needed"): pnp hub
row 8d9e47d25a21 (og show 13:35 CET 2026-12-13, owner lead-not-equal, parent 2666c5d8cd0f), ask
quoted: "Identify the inputs accepted by the clipped packet test, including malformed headers, for an
arbitrary simulator. Recover the exact framing and the unclipped witness length in one equivalence."
Its statement is proved here unchanged as `t_8d9e47d25a21` (the same proof is staged as a pre-solve
in og-neon ready/hunt/). Two independent facts:
* `clip_fold`: clipping at `N` commutes with the binary Horner fold `s ↦ 2s + b`
  (`min N (2 * min N s + b) = min N (2s + b)` because `2N + b ≥ N`); so `clipped_eq_iff`: the fold
  clipped at `n+1` equals `n` iff the plain fold equals `n`.
* the frame: the leading run of `true`s of `p` has length `m` and `2m+1 ≤ |p|` iff
  `p = 1^|x| 0 x c` with `|x| = m`; this is PadCode's unary pad `List.replicate k true ++ (false :: c)`
  (vETM/PadCode.lean) read at the header, with the payload split once more at `m`.
Break attempt (`clip_at_n_breaks`, [Lean]+PASS): clipping at `n` instead of `n+1` breaks the
equivalence (with `n = 0` every packet field reads as `0`, e.g. `c = [true]` of plain value 1).
Gap note: function half only; a TM2 machine for the clipped scan is not built (docs/GAPS.md
Q-vetm-006 stays open).
-/

namespace VETM.ClipFrame

/-- Clipping commutes with the Horner fold. -/
theorem clip_fold (N : ℕ) : ∀ (c : List Bool) (s : ℕ),
    c.foldl (fun (s : ℕ) (b : Bool) => min N (2*s + (if b then 1 else 0))) (min N s)
      = min N (c.foldl (fun (s : ℕ) (b : Bool) => 2*s + (if b then 1 else 0)) s) := by
  intro c
  induction c with
  | nil => intro s; rfl
  | cons b cs ih =>
    intro s
    simp only [List.foldl_cons]
    have h : min N (2 * min N s + (if b then 1 else 0)) = min N (2 * s + (if b then 1 else 0)) := by
      split <;> omega
    rw [h, ← ih]

/-- The fold clipped at `n+1` reads `n` exactly when the plain fold reads `n`. -/
theorem clipped_eq_iff (c : List Bool) (n : ℕ) :
    c.foldl (fun (s : ℕ) (b : Bool) => min (n+1) (2*s + (if b then 1 else 0))) 0 = n ↔
      c.foldl (fun (s : ℕ) (b : Bool) => 2*s + (if b then 1 else 0)) 0 = n := by
  have := clip_fold (n+1) c 0
  simp only [Nat.zero_le, min_eq_right] at this
  rw [this]
  omega

/-- Break: clipping at `n` (not `n+1`) loses the equivalence. -/
theorem clip_at_n_breaks :
    ¬ ∀ (c : List Bool) (n : ℕ),
      (c.foldl (fun (s : ℕ) (b : Bool) => min n (2*s + (if b then 1 else 0))) 0 = n ↔
        c.foldl (fun (s : ℕ) (b : Bool) => 2*s + (if b then 1 else 0)) 0 = n) := by
  intro h
  have := h [true] 0
  simp at this

theorem takeWhile_rep (k : ℕ) (L : List Bool) :
    (List.replicate k true ++ false :: L).takeWhile (fun b => b) = List.replicate k true := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

/-- Pnp hub row 8d9e47d25a21, statement unchanged (og show 2026-12-13 13:35 CET). -/
theorem t_8d9e47d25a21 : ∀ (p w : List Bool) (S : List Bool → List Bool → List Bool → Prop), let m := (p.takeWhile (fun b => b)).length; let n := w.length; (2*m+1 ≤ p.length ∧ (p.drop (2*m+1)).foldl (fun (s : ℕ) (b : Bool) => min (n+1) (2*s + (if b then 1 else 0))) 0 = n ∧ S ((p.drop (m+1)).take m) (p.drop (2*m+1)) w) ↔ ∃ x c : List Bool, p = List.replicate x.length true ++ [false] ++ x ++ c ∧ c.foldl (fun (s : ℕ) (b : Bool) => 2*s + (if b then 1 else 0)) 0 = n ∧ S x c w := by
  intro p w S
  have hclip := clipped_eq_iff
  simp only
  constructor
  · rintro ⟨hlen, hfold, hS⟩
    -- split p at its leading run of trues
    set T := p.takeWhile (fun b => b) with hT
    set D := p.dropWhile (fun b => b) with hD
    have hp : p = T ++ D := (List.takeWhile_append_dropWhile).symm
    have hTrep : T = List.replicate T.length true := by
      rw [List.eq_replicate_iff]
      refine ⟨rfl, fun b hb => ?_⟩
      have := List.mem_takeWhile_imp hb
      simpa using this
    have hDlen : T.length < (T ++ D).length := by rw [← hp]; omega
    rw [List.length_append] at hDlen
    obtain ⟨d, R, hDR⟩ : ∃ d R, D = d :: R := by
      cases hc : D with
      | nil => rw [hc] at hDlen; simp at hDlen
      | cons d R => exact ⟨d, R, rfl⟩
    have hd : d = false := by
      have hne : p.dropWhile (fun b => b) ≠ [] := by rw [← hD, hDR]; simp
      have := List.head_dropWhile_not (fun b : Bool => b) hne
      simp only [← hD, hDR, List.head_cons] at this
      simpa using this
    have hp2 : p = List.replicate T.length true ++ false :: R := by
      rw [hp, hDR, hd]; conv_lhs => rw [hTrep]
    have hRlen : T.length ≤ R.length := by
      have := congrArg List.length hp2
      simp at this; omega
    have e1 : p.drop (T.length + 1) = R := by rw [hp2]; simp [List.drop_append]
    have e2 : p.drop (2 * T.length + 1) = R.drop T.length := by
      rw [show 2 * T.length + 1 = (T.length + 1) + T.length by ring, ← List.drop_drop, e1]
    refine ⟨R.take T.length, R.drop T.length, ?_, ?_, ?_⟩
    · rw [List.length_take, min_eq_left hRlen, hp2]
      simp
    · rw [← e2]; exact (hclip _ _).1 hfold
    · rw [← e2, ← e1]; exact hS
  · rintro ⟨x, c, hp, hfold, hS⟩
    have hm : (p.takeWhile (fun b => b)).length = x.length := by
      rw [hp]; simp only [List.append_assoc, List.cons_append]; rw [takeWhile_rep]; simp
    rw [hm]
    have e1 : p.drop (x.length + 1) = x ++ c := by rw [hp]; simp [List.drop_append]
    have e2 : p.drop (2 * x.length + 1) = c := by
      rw [show 2 * x.length + 1 = (x.length + 1) + x.length by ring, ← List.drop_drop, e1]
      simp
    refine ⟨?_, ?_, ?_⟩
    · rw [hp]; simp; omega
    · rw [e2]; exact (hclip _ _).2 hfold
    · rw [e1, e2]; simpa using hS

end VETM.ClipFrame

#print axioms VETM.ClipFrame.clip_fold
#print axioms VETM.ClipFrame.clipped_eq_iff
#print axioms VETM.ClipFrame.clip_at_n_breaks
#print axioms VETM.ClipFrame.takeWhile_rep
#print axioms VETM.ClipFrame.t_8d9e47d25a21
