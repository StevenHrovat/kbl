import Mathlib

/-!
Pre-solve for og pnp row 599755d7e2d5 (parent 371c0711e921). Created with AI assistance
(hunt/2026-12-17-0417, council run-0417-1217, Celestia). Statement copied verbatim from og show.
Proof idea: v := pad p ++ a :: q.drop (2*j) is itself a legal word containing a, of the same
phase as w := p ++ a :: q and strictly shorter (p has at least two letters, pad p at most one),
so the minimality clause of `least` kills it. T, st and the scores play no role.
-/

theorem hunt_599755_key {α : Type} (e : α) (g1 g2 : α → Bool) (he1 : g1 e = false)
    (he2 : g2 e = false) (p q : List α) (a : α) (j : ℕ) (hp : 2 ≤ p.length)
    (hj : 2 * j ≤ q.length) (hN : ((p ++ a :: q).filter g1).length ≤ 1)
    (hF : (p ++ a :: q).length ≤ 3 ∨ ((p ++ a :: q).filter g2).length ≤ 2) :
    ((((List.replicate (p.length % 2) e ++ a :: q.drop (2*j)).filter g1).length ≤ 1 ∧
      ((List.replicate (p.length % 2) e ++ a :: q.drop (2*j)).length ≤ 3 ∨
        ((List.replicate (p.length % 2) e ++ a :: q.drop (2*j)).filter g2).length ≤ 2)) ∧
    a ∈ (List.replicate (p.length % 2) e ++ a :: q.drop (2*j)) ∧
    ((List.replicate (p.length % 2) e ++ a :: q.drop (2*j)).length % 2 = 1 ↔
      (p ++ a :: q).length % 2 = 1) ∧
    (List.replicate (p.length % 2) e ++ a :: q.drop (2*j)).length + 1 ≤ (p ++ a :: q).length) := by
  have fl : ∀ g : α → Bool, ∀ X Y : List α, ((X ++ a :: Y).filter g).length
      = (X.filter g).length + (if g a then 1 else 0) + (Y.filter g).length := by
    intro g X Y
    by_cases h : g a <;> simp [List.filter_append, List.filter_cons, h] <;> omega
  have rep : ∀ g : α → Bool, g e = false → ((List.replicate (p.length % 2) e).filter g).length = 0 := by
    intro g h
    simp [List.filter_replicate, h]
  have sub : ∀ g : α → Bool, ((q.drop (2*j)).filter g).length ≤ (q.filter g).length :=
    fun g => ((List.drop_sublist _ _).filter g).length_le
  have len1 : (List.replicate (p.length % 2) e ++ a :: q.drop (2*j)).length
      = p.length % 2 + 1 + (q.length - 2*j) := by
    simp [List.length_append, List.length_replicate, List.length_drop]; omega
  have len2 : (p ++ a :: q).length = p.length + 1 + q.length := by simp; omega
  rw [fl, rep g1 he1] at *
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have := sub g1; omega
  · rcases hF with hF | hF
    · left; rw [len1]; rw [len2] at hF; omega
    · right
      rw [fl, rep g2 he2]
      have := sub g2; omega
  · simp
  · rw [len1, len2]; omega
  · rw [len1, len2]; omega

theorem hunt_599755d7e2d5 :
    let I := Fin 3
    let L := Option I × Bool
    let W := List L
    let V := Fin 9 → ℚ
    let F := V →ₗ[ℚ] ℚ
    let R := Bool → L → V →ₗ[ℚ] V
    let S := Bool → I → F
    let phase := fun (w : W) ↦ decide (w.length % 2 = 1)
    let go := fun (T : R) (b : Bool) (u : V) (w : W) ↦ w.foldl (fun z e ↦ (!z.1, T z.1 e z.2)) (b,u)
    let st := fun (T : R) (x : V) (w : W) ↦ (go T false x w).2
    let legal := fun (w : W) ↦ (w.filter fun a ↦ a.1.isNone).length ≤ 1 ∧ (w.length ≤ 3 ∨ (w.filter fun a ↦ !a.2).length ≤ 2)
    let clean := fun (d : I) (w : W) ↦ ∀ e ∈ w, e.2 = true ∨ e.1 = some d
    let passN := fun (T : R) (x : V) (C : S) (n : ℕ) ↦ ∀ w : W, legal w → w.length ≤ n → ∀ d, (C (phase w) d (st T x w) ≠ 0 ↔ clean d w)
    let mark := fun (p : W) (a : L) (q : W) ↦ p ++ (a :: q)
    let least := fun (T : R) (x : V) (f : F) (p : W) (a : L) (q : W) ↦
      let w := mark p a q
      legal w ∧ f (st T x w) ≠ 0 ∧ ∀ v : W, legal v → a ∈ v → phase v = phase w → v.length + 1 ≤ w.length → f (st T x v) = 0
    let pad := fun (p : W) ↦ List.replicate (p.length % 2) ((some (0 : I),true) : L)
    let seg := fun (p : W) (a : L) (q : W) (i : ℕ) ↦ mark p a (q.take (2*i))
    let H := fun (C : S) (b : Bool) (a : L) ↦ ⨅ i : {i : I // a.1 ≠ some i}, LinearMap.ker (C b i.val);
    
    ∀ (T : R) (x : V) (f : F) (p : W) (a : L) (q : W), least T x f p a q → 2 ≤ p.length → ∀ j : ℕ, 2*j ≤ q.length → f (st T x (mark (pad p) a (q.drop (2*j)))) = 0 := by
  intro I L W V F R S phase go st legal clean passN mark least pad seg H T x f p a q hl hp j hj
  obtain ⟨⟨hN, hF⟩, -, hmin⟩ := hl
  have k := hunt_599755_key (α := Option (Fin 3) × Bool) ((some (0 : Fin 3)), true)
    (fun a => a.1.isNone) (fun a => !a.2) rfl rfl p q a j hp hj hN hF
  exact hmin _ k.1 k.2.1 (decide_eq_decide.mpr k.2.2.1) k.2.2.2
