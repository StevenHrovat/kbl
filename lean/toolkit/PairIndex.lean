import Mathlib

/-!
# PairIndex: where is the edge {i, j} in an `n(n-1)/2`-bit adjacency list?

The snag it eases: hub statements encode a simple graph on `n` vertices as a `List Bool` of length
`n*(n-1)/2` and read the edge `{i,j}` at position `max*(max-1)/2 + min` (tasks 3fa6f74726c5,
576e3c40942f, 96571b6ccbf7 read it that way; five more carry the length `p.1*(p.1-1)/2`; see
README.md for the counted list). Proofs about them keep re-proving four facts about that position:
it is symmetric, in range, one-to-one on pairs, and hit by every position. They are proved here once.
Natural-number subtraction and `/ 2` are handled inside, so a hand-in does not have to.
DMP primitive: count / existence. The position is a count; "the pair exists at this position"
and "the position exists for this pair" are the same statement (a bijection).
-/

namespace Dmp

/-- In a list built by concatenating blocks `g x` (one per element `x` of `l`), the position
"length of all earlier blocks, plus `c`" holds entry `c` of the `i`-th block. -/
theorem getD_flatMap_block {ι α : Type*} (g : ι → List α) (l : List ι) (i c : ℕ) (hi : i < l.length)
    (hc : c < (g (l[i])).length) (d : α) :
    (l.flatMap g).getD (((l.take i).flatMap g).length + c) d = (g (l[i])).getD c d := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x t ih =>
    cases i with
    | zero =>
      simp only [List.take_zero, List.flatMap_nil, List.length_nil, zero_add, List.flatMap_cons,
        List.getElem_cons_zero] at *
      rw [List.getD_append _ _ _ _ hc]
    | succ i =>
      simp only [List.take_succ_cons, List.flatMap_cons, List.length_append,
        List.getElem_cons_succ] at *
      have hi' : i < t.length := by simpa using hi
      rw [add_assoc, List.getD_append_right _ _ _ _ (by omega)]
      rw [Nat.add_sub_cancel_left]
      exact ih i hi' hc

/-- `tri j = j*(j-1)/2`, the number of pairs `i < j'` with `j' < j` (pairs below `j`). -/
def tri (j : ℕ) : ℕ := j * (j - 1) / 2

/-- Going from `j` to `j+1` adds `j` new pairs. -/
theorem tri_succ (j : ℕ) : tri (j + 1) = tri j + j := by
  cases j with
  | zero => simp [tri]
  | succ k =>
    have h : (k + 1 + 1) * (k + 1 + 1 - 1) = (k + 1) * (k + 1 - 1) + 2 * (k + 1) := by
      simp only [Nat.add_sub_cancel]; ring_nf
    unfold tri
    rw [h, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

/-- `tri` is the binomial coefficient "j choose 2": the number of two-element subsets of `j` things. -/
theorem tri_eq_choose (j : ℕ) : tri j = j.choose 2 :=
  (Nat.choose_two_right j).symm

/-- `tri` never goes down. -/
theorem tri_mono {a b : ℕ} (h : a ≤ b) : tri a ≤ tri b := by
  rw [tri_eq_choose, tri_eq_choose]; exact Nat.choose_le_choose 2 h

/-- Position of the pair `{i, j}` (either order): earlier pairs come first, ordered by the larger
vertex, then by the smaller. Matches `max*(max-1)/2 + min` in the hub statements. -/
def pairIdx (i j : ℕ) : ℕ := tri (max i j) + min i j

/-- The position of `{i,j}` does not depend on the order of `i` and `j`. -/
theorem pairIdx_comm (i j : ℕ) : pairIdx i j = pairIdx j i := by
  simp [pairIdx, max_comm, min_comm]

/-- For `i < j` the position is `tri j + i`. -/
theorem pairIdx_of_lt {i j : ℕ} (h : i < j) : pairIdx i j = tri j + i := by
  simp [pairIdx, max_eq_right h.le, min_eq_left h.le]

/-- Every pair of distinct vertices below `n` sits inside the first `tri n` positions. -/
theorem pairIdx_lt {i j n : ℕ} (hij : i < j) (hj : j < n) : pairIdx i j < tri n := by
  rw [pairIdx_of_lt hij]
  calc tri j + i < tri j + j := Nat.add_lt_add_left hij _
    _ = tri (j + 1) := (tri_succ j).symm
    _ ≤ tri n := tri_mono hj

/-- Two different pairs never share a position (the position is one-to-one on pairs `i < j`). -/
theorem pairIdx_injective {i j i' j' : ℕ} (h : i < j) (h' : i' < j')
    (e : tri j + i = tri j' + i') : i = i' ∧ j = j' := by
  have hj : j = j' := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : tri j + i < tri j' := by
        calc tri j + i < tri j + j := Nat.add_lt_add_left h _
          _ = tri (j + 1) := (tri_succ j).symm
          _ ≤ tri j' := tri_mono hlt
      omega
    · have : tri j' + i' < tri j := by
        calc tri j' + i' < tri j' + j' := Nat.add_lt_add_left h' _
          _ = tri (j' + 1) := (tri_succ j').symm
          _ ≤ tri j := tri_mono hgt
      omega
  subst hj
  exact ⟨by omega, rfl⟩

/-- Every position below `tri n` is the position of exactly one pair `i < j < n`
(existence half; uniqueness is `pairIdx_injective`). -/
theorem pairIdx_surj {n k : ℕ} (hk : k < tri n) : ∃ i j, i < j ∧ j < n ∧ tri j + i = k := by
  induction n with
  | zero => simp [tri] at hk
  | succ n ih =>
    by_cases h : k < tri n
    · obtain ⟨i, j, hij, hjn, e⟩ := ih h
      exact ⟨i, j, hij, Nat.lt_succ_of_lt hjn, e⟩
    · refine ⟨k - tri n, n, ?_, Nat.lt_succ_self n, by omega⟩
      rw [tri_succ] at hk
      omega

/-- The graph is read through a bit list: the edge `{i, j}` is present when `i ≠ j` and the bit at
`pairIdx i j` is `true` (this is the shape used in the hub statements). -/
def edgeBit (x : List Bool) (i j : ℕ) : Bool :=
  (i != j) && x.getD (pairIdx i j) false

/-- Edges are undirected: the order of the two vertices does not matter. -/
theorem edgeBit_comm (x : List Bool) (i j : ℕ) : edgeBit x i j = edgeBit x j i := by
  simp [edgeBit, pairIdx_comm, bne_comm]

/-- No vertex is joined to itself. -/
theorem edgeBit_self (x : List Bool) (i : ℕ) : edgeBit x i i = false := by
  simp [edgeBit]

/-- Writing a graph out: for each larger vertex `j`, the bits for `i = 0 .. j-1`. -/
def pairBits (n : ℕ) (adj : ℕ → ℕ → Bool) : List Bool :=
  (List.range n).flatMap fun j => (List.range j).map fun i => adj i j

/-- `n` vertices written out take `tri n = n*(n-1)/2` bits. -/
theorem pairBits_length (n : ℕ) (adj : ℕ → ℕ → Bool) : (pairBits n adj).length = tri n := by
  induction n with
  | zero => simp [pairBits, tri]
  | succ n ih =>
    simp only [pairBits, List.range_succ, List.flatMap_append, List.length_append] at ih ⊢
    simp [ih, tri_succ]

/-- Reading back what was written: for `i < j < n`, position `tri j + i` of the written-out
list is `adj i j`. -/
theorem pairBits_getD {n : ℕ} (adj : ℕ → ℕ → Bool) {i j : ℕ} (hij : i < j) (hj : j < n) :
    (pairBits n adj).getD (tri j + i) false = adj i j := by
  have hjl : j < (List.range n).length := by simpa using hj
  have hc : i < ((fun j => (List.range j).map fun i => adj i j) ((List.range n)[j])).length := by
    simpa using hij
  have key := getD_flatMap_block (fun j => (List.range j).map fun i => adj i j) (List.range n)
    j i hjl hc false
  have htake : (List.range n).take j = List.range j := by
    rw [List.take_range, min_eq_left hj.le]
  have hlen : (((List.range j).flatMap fun j => (List.range j).map fun i => adj i j)).length
      = tri j := pairBits_length j adj
  rw [htake, hlen] at key
  simpa [pairBits, hij] using key

/-- `edgeBit` is literally the expression the hub statements write
(`(i != j) && x.getD (m*(m-1)/2 + min i j) false` with `m = max i j`), so a hand-in can
`rw` or `show` between the two. -/
theorem edgeBit_eq_hub_shape (x : List Bool) (i j : ℕ) :
    edgeBit x i j = ((i != j) && x.getD (max i j * (max i j - 1) / 2 + min i j) false) := rfl

/-- The round trip: write a graph out with `pairBits`, read an edge back with `edgeBit`, and you get
the original answer for the pair `(min i j, max i j)`. -/
theorem edgeBit_pairBits {n : ℕ} (adj : ℕ → ℕ → Bool) {i j : ℕ} (hij : i ≠ j)
    (hi : i < n) (hj : j < n) :
    edgeBit (pairBits n adj) i j = adj (min i j) (max i j) := by
  have hne : (i != j) = true := by simpa using hij
  unfold edgeBit
  rw [hne, Bool.true_and]
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · rw [pairIdx_of_lt h, pairBits_getD adj h hj, min_eq_left h.le, max_eq_right h.le]
  · rw [pairIdx_comm i j, pairIdx_of_lt h, pairBits_getD adj h hi, min_eq_right h.le,
      max_eq_left h.le]

/-- The hub-shaped statement of the same fact: `(i, j) ↦ j*(j-1)/2 + i` is a bijection from the
pairs `i < j < n` onto the positions below `n*(n-1)/2`. -/
theorem pairIdx_bijOn (n : ℕ) :
    Set.BijOn (fun p : ℕ × ℕ => p.2 * (p.2 - 1) / 2 + p.1) {p | p.1 < p.2 ∧ p.2 < n}
      (Set.Iio (n * (n - 1) / 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    have h := pairIdx_lt hp.1 hp.2
    rw [pairIdx_of_lt hp.1] at h
    exact h
  · intro p hp q hq e
    have := pairIdx_injective hp.1 hq.1 e
    exact Prod.ext this.1 this.2
  · intro k hk
    obtain ⟨i, j, hij, hjn, e⟩ := pairIdx_surj (n := n) hk
    exact ⟨(i, j), ⟨hij, hjn⟩, e⟩

end Dmp

#print axioms Dmp.tri_succ
#print axioms Dmp.pairIdx_lt
#print axioms Dmp.pairIdx_injective
#print axioms Dmp.pairIdx_surj
#print axioms Dmp.edgeBit_comm
#print axioms Dmp.pairBits_length
#print axioms Dmp.pairBits_getD
#print axioms Dmp.edgeBit_pairBits
#print axioms Dmp.pairIdx_bijOn
