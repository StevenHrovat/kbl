import Mathlib

/-! TailShare: pnp row 2330ee4f118a (AG25-COVER-AREA54 cut piece 2 of 4, depth 1, owner lead-not-equal; hunt desk,
council run-0600-1215, hunt/2026-12-15-0601, Celestia executor, no worker ask). Created with AI assistance.
English: the row's last hypothesis, "a tail member `S` covers at least one twelfth of the cells `A` and `U` miss", is
always met by some member of the tail: the twelve tail members cover those cells, so one of them covers at least a
twelfth (pigeonhole). Hence the row is equivalent to excluding the whole branch (`remOK U K`, `|U| = 2`, `U` meets
{4,9,15,16,18}) outright; the extra hypothesis makes it no easier. This file proves that equivalence; it does NOT
prove the row. Brick: `exists_share` (generic: a list of `n` sets covering `M` has a member meeting `M` in at least
`|M|/n` points). Break attempt: with an empty tail the pigeonhole fails, but `valid` fixes the length at 14, so the
tail has 12 members. Not vacuous: no step derives `False` from the hypotheses alone. -/

namespace TailShare

/-- Pigeonhole for covers: if every point of `M` lies in `f S` for some `S ∈ K` and `K ≠ []`, some member of `K`
meets `M` in at least `|M| / |K|` points (as `|M| ≤ |K| * |M ∩ f S|`). -/
theorem exists_share {α β : Type*} [DecidableEq α] [DecidableEq β] (M : Finset β) (K : List α)
    (f : α → Finset β) (hcov : ∀ e ∈ M, ∃ S ∈ K, e ∈ f S) (hK : K ≠ []) :
    ∃ S ∈ K, M.card ≤ K.length * (M ∩ f S).card := by
  have hne : K.toFinset.Nonempty := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil K hK
    exact ⟨a, List.mem_toFinset.mpr ha⟩
  obtain ⟨S0, hS0, hmax⟩ := Finset.exists_max_image K.toFinset (fun S => (M ∩ f S).card) hne
  refine ⟨S0, List.mem_toFinset.mp hS0, ?_⟩
  have hsub : M ⊆ K.toFinset.biUnion (fun S => M ∩ f S) := by
    intro e he
    obtain ⟨S, hS, heS⟩ := hcov e he
    exact Finset.mem_biUnion.mpr ⟨S, List.mem_toFinset.mpr hS, Finset.mem_inter.mpr ⟨he, heS⟩⟩
  calc M.card ≤ (K.toFinset.biUnion (fun S => M ∩ f S)).card := Finset.card_le_card hsub
    _ ≤ ∑ S ∈ K.toFinset, (M ∩ f S).card := Finset.card_biUnion_le
    _ ≤ K.toFinset.card • (M ∩ f S0).card := Finset.sum_le_card_nsmul _ _ _ hmax
    _ = K.toFinset.card * (M ∩ f S0).card := by rw [smul_eq_mul]
    _ ≤ K.length * (M ∩ f S0).card := Nat.mul_le_mul_right _ (List.toFinset_card_le K)

/-- Row 2330ee4f118a's statement (byte for byte from og show) implies the branch exclusion without its last
hypothesis. -/
theorem strong_of_row
  (h :
    let mask : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
    let cols := fun A : Finset (Fin 25) =>
      Finset.univ.filter fun j : Fin 30 => ∀ i ∈ A, (mask.getD i.val 0).testBit j.val = false
    let allowed := fun (i : Fin 25) (j : Fin 30) => (mask.getD i.val 0).testBit j.val = false
    let board := Finset.univ.filter fun p : Fin 25 × Fin 30 => allowed p.1 p.2
    let cells := fun S : Finset (Fin 25) => S ×ˢ cols S
    let A : Finset (Fin 25) := {0,1,5,6,13,23}
    let hit := fun S : Finset (Fin 25) => 0 ∈ S ∧ 2 ∈ cols S
    let valid := fun L : List (Finset (Fin 25)) =>
      L.length = 14 ∧
      (∀ S ∈ L, 2 ≤ S.card ∧ (cols S).Nonempty ∧ ∀ i : Fin 25, cols S ⊆ cols {i} → i ∈ S) ∧
      (∀ e ∈ board, ∃ S ∈ L, e ∈ cells S) ∧
      ∀ e : Fin 25 × Fin 30, L.countP (fun S => decide (e ∈ cells S)) ≤ 3
    let away := fun K : List (Finset (Fin 25)) => ∀ S ∈ K, ¬ hit S
    let missed := fun U : Finset (Fin 25) => board \ (cells A ∪ cells U)
    let remOK := fun (U : Finset (Fin 25)) (K : List (Finset (Fin 25))) =>
      valid (A :: U :: K) ∧ hit U ∧ away K
    ∀ U K, remOK U K → U.card = 2 → (∃ x ∈ U, x ∈ ({4,9,15,16,18} : Finset (Fin 25))) →
      ∀ S ∈ K, (missed U).card ≤ 12 * (missed U ∩ cells S).card → False) :
    let mask : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
    let cols := fun A : Finset (Fin 25) =>
      Finset.univ.filter fun j : Fin 30 => ∀ i ∈ A, (mask.getD i.val 0).testBit j.val = false
    let allowed := fun (i : Fin 25) (j : Fin 30) => (mask.getD i.val 0).testBit j.val = false
    let board := Finset.univ.filter fun p : Fin 25 × Fin 30 => allowed p.1 p.2
    let cells := fun S : Finset (Fin 25) => S ×ˢ cols S
    let A : Finset (Fin 25) := {0,1,5,6,13,23}
    let hit := fun S : Finset (Fin 25) => 0 ∈ S ∧ 2 ∈ cols S
    let valid := fun L : List (Finset (Fin 25)) =>
      L.length = 14 ∧
      (∀ S ∈ L, 2 ≤ S.card ∧ (cols S).Nonempty ∧ ∀ i : Fin 25, cols S ⊆ cols {i} → i ∈ S) ∧
      (∀ e ∈ board, ∃ S ∈ L, e ∈ cells S) ∧
      ∀ e : Fin 25 × Fin 30, L.countP (fun S => decide (e ∈ cells S)) ≤ 3
    let away := fun K : List (Finset (Fin 25)) => ∀ S ∈ K, ¬ hit S
    let missed := fun U : Finset (Fin 25) => board \ (cells A ∪ cells U)
    let remOK := fun (U : Finset (Fin 25)) (K : List (Finset (Fin 25))) =>
      valid (A :: U :: K) ∧ hit U ∧ away K
    ∀ U K, remOK U K → U.card = 2 → (∃ x ∈ U, x ∈ ({4,9,15,16,18} : Finset (Fin 25))) →
      False := by
  intro mask cols allowed board cells A hit valid away missed remOK U K hr hU hx
  obtain ⟨⟨hlen, _, hcov, _⟩, _, _⟩ := hr
  have hlen12 : K.length = 12 := by simp at hlen; omega
  have hK : K ≠ [] := by intro hnil; simp [hnil] at hlen12
  have hcovK : ∀ e ∈ missed U, ∃ S ∈ K, e ∈ cells S := by
    intro e he
    simp only [missed, Finset.mem_sdiff, Finset.mem_union, not_or] at he
    obtain ⟨heb, hA, hUc⟩ := he
    obtain ⟨S, hS, heS⟩ := hcov e heb
    simp only [List.mem_cons] at hS
    rcases hS with rfl | rfl | hS
    · exact absurd heS hA
    · exact absurd heS hUc
    · exact ⟨S, hS, heS⟩
  obtain ⟨S, hS, hle⟩ := exists_share (missed U) K cells hcovK hK
  rw [hlen12] at hle
  exact h U K ⟨⟨hlen, by assumption, hcov, by assumption⟩, by assumption, by assumption⟩ hU hx S hS hle

/-- And back: the branch exclusion implies the row. So the two are equivalent. -/
theorem row_of_strong
  (h :
    let mask : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
    let cols := fun A : Finset (Fin 25) =>
      Finset.univ.filter fun j : Fin 30 => ∀ i ∈ A, (mask.getD i.val 0).testBit j.val = false
    let allowed := fun (i : Fin 25) (j : Fin 30) => (mask.getD i.val 0).testBit j.val = false
    let board := Finset.univ.filter fun p : Fin 25 × Fin 30 => allowed p.1 p.2
    let cells := fun S : Finset (Fin 25) => S ×ˢ cols S
    let A : Finset (Fin 25) := {0,1,5,6,13,23}
    let hit := fun S : Finset (Fin 25) => 0 ∈ S ∧ 2 ∈ cols S
    let valid := fun L : List (Finset (Fin 25)) =>
      L.length = 14 ∧
      (∀ S ∈ L, 2 ≤ S.card ∧ (cols S).Nonempty ∧ ∀ i : Fin 25, cols S ⊆ cols {i} → i ∈ S) ∧
      (∀ e ∈ board, ∃ S ∈ L, e ∈ cells S) ∧
      ∀ e : Fin 25 × Fin 30, L.countP (fun S => decide (e ∈ cells S)) ≤ 3
    let away := fun K : List (Finset (Fin 25)) => ∀ S ∈ K, ¬ hit S
    let missed := fun U : Finset (Fin 25) => board \ (cells A ∪ cells U)
    let remOK := fun (U : Finset (Fin 25)) (K : List (Finset (Fin 25))) =>
      valid (A :: U :: K) ∧ hit U ∧ away K
    ∀ U K, remOK U K → U.card = 2 → (∃ x ∈ U, x ∈ ({4,9,15,16,18} : Finset (Fin 25))) →
      False) :
    let mask : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
    let cols := fun A : Finset (Fin 25) =>
      Finset.univ.filter fun j : Fin 30 => ∀ i ∈ A, (mask.getD i.val 0).testBit j.val = false
    let allowed := fun (i : Fin 25) (j : Fin 30) => (mask.getD i.val 0).testBit j.val = false
    let board := Finset.univ.filter fun p : Fin 25 × Fin 30 => allowed p.1 p.2
    let cells := fun S : Finset (Fin 25) => S ×ˢ cols S
    let A : Finset (Fin 25) := {0,1,5,6,13,23}
    let hit := fun S : Finset (Fin 25) => 0 ∈ S ∧ 2 ∈ cols S
    let valid := fun L : List (Finset (Fin 25)) =>
      L.length = 14 ∧
      (∀ S ∈ L, 2 ≤ S.card ∧ (cols S).Nonempty ∧ ∀ i : Fin 25, cols S ⊆ cols {i} → i ∈ S) ∧
      (∀ e ∈ board, ∃ S ∈ L, e ∈ cells S) ∧
      ∀ e : Fin 25 × Fin 30, L.countP (fun S => decide (e ∈ cells S)) ≤ 3
    let away := fun K : List (Finset (Fin 25)) => ∀ S ∈ K, ¬ hit S
    let missed := fun U : Finset (Fin 25) => board \ (cells A ∪ cells U)
    let remOK := fun (U : Finset (Fin 25)) (K : List (Finset (Fin 25))) =>
      valid (A :: U :: K) ∧ hit U ∧ away K
    ∀ U K, remOK U K → U.card = 2 → (∃ x ∈ U, x ∈ ({4,9,15,16,18} : Finset (Fin 25))) →
      ∀ S ∈ K, (missed U).card ≤ 12 * (missed U ∩ cells S).card → False := by
  intro mask cols allowed board cells A hit valid away missed remOK U K hr hU hx S _ _
  exact h U K hr hU hx

end TailShare
