import Mathlib

/-! pnp/2026-12-16-1724 (council run-1722-1216, Celestia). Created with AI assistance.
English: row 3d94ac37d357 (six sites, shift c with 9 ∣ c and c = 0, at least 23 words) is the hub's accepted
rest c0290fcdbbaa (unshifted case, `rep F w 0 → 23 ≤ F.card`, verdict proved, recorded 2026-12-15 10:25Z)
specialised at c = 0. Here the rest is a hypothesis `REST` (its statement copied byte for byte from og show),
so this file proves the reduction only; it is not a hand-in (Lesson 75: the rest module may be missing from
the task's closure).
DMP frame: COUNT one rest, one cast (c = 0 ⇒ (c : ℚ) = 0); WHY-LINKS the row's R 6 and the rest's rep are the
same let-body at n = 6; TICKS intro, subst, cast, apply; BREAK the hypothesis `9 ∣ c` is unused (c = 0 already). -/

theorem red_3d94ac37d357
    (REST : open Finset Classical in
      let W := Fin 6 → Fin 3
      let slope := fun u : Fin 3 => (u.val : ℚ) - 1
      let rep := fun (F : Finset W) (w : W → ℚ) (d : ℚ) =>
        ∀ S : Finset (Fin 6), (∑ x ∈ F, w x * ∏ i ∈ S, slope (x i)) =
          (if S = univ then 1 else 0) + (if S = ∅ then d else 0)
      ∀ F w, rep F w 0 → 23 ≤ F.card) :
    open Finset Classical in
    let W := fun n : ℕ => Fin n → Fin 3
    let slope := fun u : Fin 3 => (u.val : ℚ) - 1
    let R := fun (n : ℕ) (F : Finset (W n)) (w : W n → ℚ) (d : ℚ) =>
      ∀ S : Finset (Fin n), (∑ x ∈ F, w x * ∏ i ∈ S, slope (x i)) =
        (if S = univ then 1 else 0) + (if S = ∅ then d else 0)
    ∀ (c : ℤ), 9 ∣ c → c = 0 → ∀ F w, R 6 F w (c : ℚ) → 23 ≤ F.card := by
  intro W slope R c _ hc F w hR
  subst hc
  apply REST F w
  intro S
  have h := hR S
  simpa using h

#print axioms red_3d94ac37d357
