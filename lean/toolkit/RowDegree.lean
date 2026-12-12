import Mathlib

/-!
# RowDegree: double counting row degrees against column sizes (KBL toolkit)

Read from the live pnp rows f6b6bbdafcbc and 6b639e7f7b36 (60p each, owner lead-not-equal, feed "Count
vulnerable ordered opposite-sign pairs at five rows via row degrees"; og show 12:10 CET, council
pnp/2026-12-12-1209, run-1207). Both rows define `deg row = #{idx | row ∈ cols idx}` over five columns of
size two. Need: the degree sum equals the column-size sum (here 5 * 2 = 10), the handshake step both rows
start from. Neither row statement is proved here. Created with AI assistance.
-/

namespace KBL.RowDegree

/-- Double counting: summing row degrees counts every (row, column) incidence once, so it equals the sum
of the column sizes. -/
theorem sum_deg_eq_sum_card {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α]
    (cols : ι → Finset α) :
    ∑ row : α, (Finset.univ.filter fun idx : ι => row ∈ cols idx).card = ∑ idx : ι, (cols idx).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [← Finset.sum_filter]
  congr 1
  ext row
  simp

/-- The five-row, size-two case used by f6b6bbdafcbc and 6b639e7f7b36: the degrees sum to 10. -/
theorem sum_deg_five_two (cols : Fin 5 → Finset (Fin 5)) (h : ∀ idx, (cols idx).card = 2) :
    ∑ row : Fin 5, (Finset.univ.filter fun idx : Fin 5 => row ∈ cols idx).card = 10 := by
  rw [sum_deg_eq_sum_card]
  simp [h]

end KBL.RowDegree
