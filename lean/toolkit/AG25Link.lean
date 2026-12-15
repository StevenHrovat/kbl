-- run-1042-1215 (pnp/2026-12-15-1044, Celestia): AG25 rows e68c66da621d and 293bdf6b8921. Created with AI assistance.
-- Both statements are copied byte for byte from og show (10:4x CET 2026-12-15), only indented.
-- Finding: e68c66da621d is 293bdf6b8921 with one extra hypothesis `((8 : Fin 30) ∈ t)`, so any proof of
-- 293bdf6b8921 proves e68c66da621d in one line. Neither row is proved here.
import Mathlib

namespace AG25Link

/-- The formal statement of pnp row 293bdf6b8921, byte for byte. -/
def S293bdf : Prop :=
  let m : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
  let ok := fun (i : Fin 25) (j : Fin 30) => (m.getD i.val 0).testBit j.val = false
  let cols := fun (u : Finset (Fin 25)) => Finset.univ.filter fun j => ∀ i ∈ u, ok i j
  let rect := fun (u : Finset (Fin 25)) => u.product (cols u)
  let fixed := ({0,1,5,6,13,23} : Finset (Fin 25)).product ({2,4,7,8,12,19,23,24,28} : Finset (Fin 30))
  let rem := (Finset.univ.filter fun e : Fin 25 × Fin 30 => ok e.1 e.2 ∧ e.1 ≠ 10) \ (fixed ∪ rect {3,10} ∪ rect {9,10,16,22})
  ∀ t : Finset (Fin 30), t.card = 6 →
    let u := Finset.univ.filter fun i => ∀ j ∈ t, ok i j
    u.card = 8 → cols u = t → (rect u \ rem).card ≤ 0 →
    t = {1, 8, 9, 17, 20, 25} →
    ∃ (d : ℕ) (w : Fin 25 × Fin 30 → ℕ), 0 < d ∧ (∀ e, w e ≤ 33*d) ∧
      5044*d ≤ (∑ e ∈ rem \ rect u, w e) ∧
      ∀ v : Finset (Fin 25), (∀ i, (∀ j ∈ cols v, ok i j) → i ∈ v) →
        16 ≤ ((rem \ rect u) ∩ rect v).card →
        (∑ e ∈ (rem \ rect u) ∩ rect v, w e) ≤ 500*d

/-- The formal statement of pnp row e68c66da621d, byte for byte. -/
def Se68c66 : Prop :=
  let m : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
  let ok := fun (i : Fin 25) (j : Fin 30) => (m.getD i.val 0).testBit j.val = false
  let cols := fun (u : Finset (Fin 25)) => Finset.univ.filter fun j => ∀ i ∈ u, ok i j
  let rect := fun (u : Finset (Fin 25)) => u.product (cols u)
  let fixed := ({0,1,5,6,13,23} : Finset (Fin 25)).product ({2,4,7,8,12,19,23,24,28} : Finset (Fin 30))
  let rem := (Finset.univ.filter fun e : Fin 25 × Fin 30 => ok e.1 e.2 ∧ e.1 ≠ 10) \ (fixed ∪ rect {3,10} ∪ rect {9,10,16,22})
  ∀ t : Finset (Fin 30), t.card = 6 →
    let u := Finset.univ.filter fun i => ∀ j ∈ t, ok i j
    u.card = 8 → cols u = t → (rect u \ rem).card ≤ 0 →
    t = {1, 8, 9, 17, 20, 25} →
    ((8 : Fin 30) ∈ t) →
    ∃ (d : ℕ) (w : Fin 25 × Fin 30 → ℕ), 0 < d ∧ (∀ e, w e ≤ 33*d) ∧
      5044*d ≤ (∑ e ∈ rem \ rect u, w e) ∧
      ∀ v : Finset (Fin 25), (∀ i, (∀ j ∈ cols v, ok i j) → i ∈ v) →
        16 ≤ ((rem \ rect u) ∩ rect v).card →
        (∑ e ∈ (rem \ rect u) ∩ rect v, w e) ≤ 500*d

/-- e68c66da621d follows from 293bdf6b8921: the extra hypothesis `8 ∈ t` is simply not used. -/
theorem e68c66_of_293bdf (h : S293bdf) : Se68c66 := by
  unfold S293bdf at h
  unfold Se68c66
  intro m ok cols rect fixed rem t h1 u h2 h3 h4 h5 _h8
  exact h t h1 h2 h3 h4 h5

end AG25Link
