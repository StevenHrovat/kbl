import Mathlib

/-!
# PacketParse: the parse arithmetic of row 5db8e7f93298 (lean/toolkit/README 2gb)

Created with AI assistance (pnp/2026-12-17-0325, council run-0325-1217, Celestia).

Row 5db8e7f93298 (piece 1 of 2 of a certified cut, parent 7bbcdbec2f19) asks for a checker G
with a time bound t and the spec
  G (x,w) = true ↔ w.length = V x.length ∧ ∃ n z i, 0 < n ∧ z.length = width n ∧
                   x = packet n z i ∧ H (q n z i, w) = true.
The lets copied word for word from the row:
  width n = c*n^2+n+4,  D = B+8*v^2,  V l = 2^(a*(l/D)),
  packet n z i = z ++ List.replicate (D*n^2-(z.length+1)) false ++ [i].
This file proves only the parse half that any such G has to rely on: under the row's own
hypothesis c+6 ≤ B (so c+6 ≤ D for every v), a packet has length exactly D*n^2, the packet
determines (n, z, i) (unique parse), and V of a packet's length is 2^(a*n^2).
It does NOT build G, the machine, the time bound t, or the spec; those stay open.
A tool, not a proof of the row.
-/

namespace PacketParse

/-- The row's `width`. -/
def width (c n : ℕ) : ℕ := c*n^2+n+4

/-- The row's `packet`, with `D` as a parameter. -/
def packet (D n : ℕ) (z : List Bool) (i : Bool) : List Bool :=
  z ++ List.replicate (D*n^2-(z.length+1)) false ++ [i]

/-- The row's `V`, with `D` as a parameter. -/
def V (a D l : ℕ) : ℕ := 2^(a*(l/D))

/-- The row's hypothesis `c+6 ≤ B` gives `c+6 ≤ D` for `D = B+8*v^2`, whatever `v` is. -/
theorem le_D (c B v : ℕ) (h : c+6 ≤ B) : c+6 ≤ B+8*v^2 := le_trans h (Nat.le_add_right _ _)

/-- The payload always fits: `width n + 1 ≤ D*n^2` once `c+6 ≤ D` and `0 < n`. -/
theorem width_fits (c D n : ℕ) (hD : c+6 ≤ D) (hn : 0 < n) : width c n + 1 ≤ D*n^2 := by
  unfold width
  have h1 : n ≤ n^2 := by nlinarith
  have h2 : (c+6)*n^2 ≤ D*n^2 := Nat.mul_le_mul_right _ hD
  nlinarith

/-- A packet with a full-width payload has length exactly `D*n^2`. -/
theorem packet_length (c D n : ℕ) (z : List Bool) (i : Bool) (hD : c+6 ≤ D) (hn : 0 < n)
    (hz : z.length = width c n) : (packet D n z i).length = D*n^2 := by
  have := width_fits c D n hD hn
  unfold packet
  simp only [List.length_append, List.length_replicate, List.length_singleton]
  omega

/-- The packet length fixes `n`. -/
theorem n_of_length (c D n n' : ℕ) (hD : c+6 ≤ D) (h : D*n^2 = D*n'^2) : n = n' := by
  have hD0 : 0 < D := by omega
  have h2 : n^2 = n'^2 := Nat.eq_of_mul_eq_mul_left hD0 h
  exact Nat.pow_left_injective (by norm_num) h2

/-- Unique parse: a packet determines `n`, the payload `z` and the bit `i`. -/
theorem packet_inj (c D n n' : ℕ) (z z' : List Bool) (i i' : Bool) (hD : c+6 ≤ D)
    (hn : 0 < n) (hn' : 0 < n') (hz : z.length = width c n) (hz' : z'.length = width c n')
    (h : packet D n z i = packet D n' z' i') : n = n' ∧ z = z' ∧ i = i' := by
  have hl := congrArg List.length h
  rw [packet_length c D n z i hD hn hz, packet_length c D n' z' i' hD hn' hz'] at hl
  have hnn : n = n' := n_of_length c D n n' hD hl
  subst hnn
  have hzl : z.length = z'.length := by rw [hz, hz']
  unfold packet at h
  obtain ⟨h1, h2⟩ := List.append_inj' h rfl
  obtain ⟨h3, _⟩ := List.append_inj h1 hzl
  refine ⟨rfl, h3, ?_⟩
  simpa using h2

/-- `V` of a packet's length: the witness length the spec asks for is `2^(a*n^2)`. -/
theorem V_packet (c a D n : ℕ) (z : List Bool) (i : Bool) (hD : c+6 ≤ D) (hn : 0 < n)
    (hz : z.length = width c n) : V a D (packet D n z i).length = 2^(a*n^2) := by
  rw [packet_length c D n z i hD hn hz]
  unfold V
  have hD0 : 0 < D := by omega
  rw [Nat.mul_div_cancel_left _ hD0]

/-- Inverse read-off: from a packet, `n^2 = length / D`, the payload is the first
`width c n` bits, and the bit is the last entry. -/
theorem packet_read (c D n : ℕ) (z : List Bool) (i : Bool) (hD : c+6 ≤ D) (hn : 0 < n)
    (hz : z.length = width c n) :
    (packet D n z i).length / D = n^2 ∧ (packet D n z i).take (width c n) = z ∧
    (packet D n z i).getLast? = some i := by
  have hD0 : 0 < D := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [packet_length c D n z i hD hn hz, Nat.mul_div_cancel_left _ hD0]
  · unfold packet
    rw [List.append_assoc, List.take_append_of_le_length (by omega), ← hz, List.take_length]
  · unfold packet
    simp

end PacketParse
