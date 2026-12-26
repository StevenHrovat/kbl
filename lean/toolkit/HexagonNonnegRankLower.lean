import Mathlib

/-!
# Brick 2mj: Regular hexagon slack matrix, nonnegative-rank lower bound and exact algebraic ranks

Continues brick 2mh (`HexagonNonnegRank.lean`) on the nonnegative-rank family under parent
`08925d510c7a`. 2mh proved the upper bounds `rank+(S) ≤ 5`, `rank+(S ⊗ S) ≤ 25` and `rank(S) ≤ 3`.
This brick proves the matching lower bound and the exact algebraic ranks:
- `248693ea7bb8` (prove drafted L2 t0 r1 180p): lower bound `rank+(S) ≥ 5`, i.e. no nonnegative
  factorization of the hexagon slack matrix through 4.
- `62dfa4f3e1e0` (prove drafted L2 t0 r1 30p): `S.rank = 3`.
- `0f30f0aec4ae` (prove drafted L2 t0 r1 30p): `(S ⊗ S).rank = 9`.

Statement of `248693ea7bb8` (quoted as data; proved unchanged as `hex_no_nonneg_factor_through_four`):
    let S : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of fun i j => (![0, 0, 1, 2, 2, 1] : Fin 6 → ℚ) (j - i);
    ¬ ∃ U : Matrix (Fin 6) (Fin 4) ℚ, ∃ V : Matrix (Fin 4) (Fin 6) ℚ, (∀ i k, 0 ≤ U i k) ∧ (∀ k j, 0 ≤ V k j) ∧ U * V = S

Proof idea: a nonnegative factorization `U * V = S` through `Fin a` writes `S` as a sum of `a`
nonnegative rank-one terms, whose supports are combinatorial rectangles of positive entries
(Yannakakis). `S` has 24 positive entries and every rectangle of positive entries has at most 6
cells (kernel `decide` over all row/column sets). With `a = 4` the four rectangles must therefore
each have exactly 6 cells, be pairwise disjoint, and cover the support. Every 6-cell rectangle is
one of 12 explicit ones (kernel `decide`), and no four of those 12 are pairwise disjoint (kernel
`decide` on a Boolean check over 12^4 index quadruples). Break test: a fooling set of size 4 on the
support shows the fooling-set bound alone stops at 4, so the disjoint 6-cell obstruction is what
closes the gap to 5; and the explicit size-5 nonnegative factorization of brick 2mh shows the bound
5 is tight.

Mathlib only; no hub imports. Created with AI assistance.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace KBL.HexagonNonnegRankLower

open scoped BigOperators

/-- The 6×6 slack matrix of the regular hexagon, as in brick 2mh. -/
def hexSlack : Matrix (Fin 6) (Fin 6) ℚ :=
  Matrix.of fun i j => (![0, 0, 1, 2, 2, 1] : Fin 6 → ℚ) (j - i)

/-- Positive-entry test, as a Boolean. -/
def posB (i j : Fin 6) : Bool := decide (0 < hexSlack i j)

/-- `R × C` is a combinatorial rectangle of positive entries. -/
def isRect (R C : Finset (Fin 6)) : Bool := ∀ i ∈ R, ∀ j ∈ C, posB i j

/-- Every combinatorial rectangle of positive entries of `hexSlack` has at most 6 cells. -/
theorem rect_card_le_six :
    ∀ R C : Finset (Fin 6), isRect R C = true → R.card * C.card ≤ 6 := by
  decide

/-- `hexSlack` has exactly 24 positive entries. -/
theorem card_pos_entries :
    ((Finset.univ : Finset (Fin 6 × Fin 6)).filter fun p => posB p.1 p.2).card = 24 := by
  decide

/-- The twelve 6-cell rectangles of positive entries. -/
def sixList : List (Finset (Fin 6) × Finset (Fin 6)) :=
  [({0, 1}, {3, 4, 5}), ({1, 2}, {0, 4, 5}), ({0, 1, 2}, {4, 5}),
   ({2, 3}, {0, 1, 5}), ({1, 2, 3}, {0, 5}), ({3, 4}, {0, 1, 2}),
   ({2, 3, 4}, {0, 1}), ({0, 5}, {2, 3, 4}), ({0, 1, 5}, {3, 4}),
   ({4, 5}, {1, 2, 3}), ({0, 4, 5}, {2, 3}), ({3, 4, 5}, {1, 2})]

/-- Every 6-cell rectangle of positive entries is one of the twelve listed ones. -/
theorem six_mem_list :
    ∀ R C : Finset (Fin 6), isRect R C = true → R.card * C.card = 6 → (R, C) ∈ sixList := by
  decide

/-- Cell set of a listed rectangle. -/
def cellsOf (p : Finset (Fin 6) × Finset (Fin 6)) : Finset (Fin 6 × Fin 6) := p.1 ×ˢ p.2

/-- Boolean disjointness test on listed rectangles. -/
def dj (p q : Finset (Fin 6) × Finset (Fin 6)) : Bool := decide (Disjoint (cellsOf p) (cellsOf q))

/-- Boolean check: any four listed rectangles that are pairwise disjoint have a repeated index. -/
def fourOK : Bool :=
  let idx := List.range sixList.length
  idx.all fun a => idx.all fun b => idx.all fun c => idx.all fun d =>
    let pa := sixList.getD a ({}, {})
    let pb := sixList.getD b ({}, {})
    let pc := sixList.getD c ({}, {})
    let pd := sixList.getD d ({}, {})
    !(dj pa pb && dj pa pc && dj pa pd && dj pb pc && dj pb pd && dj pc pd) ||
      (a == b || a == c || a == d || b == c || b == d || c == d)

theorem fourOK_true : fourOK = true := by decide

/-- No four of the twelve listed rectangles are pairwise disjoint (as a decidable proposition). -/
theorem no_four_listed_disjoint :
    ∀ a b c d : Fin sixList.length,
      dj sixList[a] sixList[b] = true →
      dj sixList[a] sixList[c] = true →
      dj sixList[a] sixList[d] = true →
      dj sixList[b] sixList[c] = true →
      dj sixList[b] sixList[d] = true →
      dj sixList[c] sixList[d] = true →
      a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d := by
  decide

/-- The rows of factor column `k` that are positive. -/
def rowSupp {a : ℕ} (U : Matrix (Fin 6) (Fin a) ℚ) (k : Fin a) : Finset (Fin 6) :=
  Finset.univ.filter fun i => 0 < U i k

/-- The columns of factor row `k` that are positive. -/
def colSupp {a : ℕ} (V : Matrix (Fin a) (Fin 6) ℚ) (k : Fin a) : Finset (Fin 6) :=
  Finset.univ.filter fun j => 0 < V k j

theorem mem_rowSupp {a : ℕ} (U : Matrix (Fin 6) (Fin a) ℚ) (k : Fin a) (i : Fin 6) :
    i ∈ rowSupp U k ↔ 0 < U i k := by
  simp [rowSupp]

theorem mem_colSupp {a : ℕ} (V : Matrix (Fin a) (Fin 6) ℚ) (k : Fin a) (j : Fin 6) :
    j ∈ colSupp V k ↔ 0 < V k j := by
  simp [colSupp]

/-- The support rectangle of an inner index is a rectangle of positive entries. -/
theorem supp_isRect {a : ℕ} {U : Matrix (Fin 6) (Fin a) ℚ} {V : Matrix (Fin a) (Fin 6) ℚ}
    (hU : ∀ i k, 0 ≤ U i k) (hV : ∀ k j, 0 ≤ V k j) (hUV : U * V = hexSlack) (k : Fin a) :
    isRect (rowSupp U k) (colSupp V k) = true := by
  rw [isRect, decide_eq_true_eq]
  intro i hi j hj
  rw [posB, decide_eq_true_eq]
  rw [mem_rowSupp] at hi
  rw [mem_colSupp] at hj
  have hle : U i k * V k j ≤ hexSlack i j := by
    rw [← hUV, Matrix.mul_apply]
    exact Finset.single_le_sum (fun t _ => mul_nonneg (hU i t) (hV t j)) (Finset.mem_univ k)
  exact lt_of_lt_of_le (mul_pos hi hj) hle

/-- Every positive entry of `S` lies in the support rectangle of some inner index. -/
theorem exists_supp_of_pos {a : ℕ} {U : Matrix (Fin 6) (Fin a) ℚ} {V : Matrix (Fin a) (Fin 6) ℚ}
    (hU : ∀ i k, 0 ≤ U i k) (hV : ∀ k j, 0 ≤ V k j) (hUV : U * V = hexSlack)
    {i j : Fin 6} (h : 0 < hexSlack i j) :
    ∃ k, i ∈ rowSupp U k ∧ j ∈ colSupp V k := by
  by_contra hcon
  push Not at hcon
  have hz : hexSlack i j = 0 := by
    rw [← hUV, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk := hcon k
    by_cases hi : 0 < U i k
    · have hj : ¬ 0 < V k j := fun hj => hk ((mem_rowSupp U k i).2 hi) ((mem_colSupp V k j).2 hj)
      have h0 : V k j = 0 := le_antisymm (not_lt.1 hj) (hV k j)
      rw [h0, mul_zero]
    · have h0 : U i k = 0 := le_antisymm (not_lt.1 hi) (hU i k)
      rw [h0, zero_mul]
  rw [hz] at h
  exact lt_irrefl 0 h

/-- Rectangle-cover counting: the support rectangles cover the 24 positive entries. -/
theorem cover_count {a : ℕ} {U : Matrix (Fin 6) (Fin a) ℚ} {V : Matrix (Fin a) (Fin 6) ℚ}
    (hU : ∀ i k, 0 ≤ U i k) (hV : ∀ k j, 0 ≤ V k j) (hUV : U * V = hexSlack) :
    24 ≤ ∑ k, (rowSupp U k).card * (colSupp V k).card := by
  classical
  set P := (Finset.univ : Finset (Fin 6 × Fin 6)).filter fun p => posB p.1 p.2 with hP
  have hsub : P ⊆ Finset.univ.biUnion fun k => rowSupp U k ×ˢ colSupp V k := by
    intro p hp
    rw [hP, Finset.mem_filter] at hp
    have hpos : 0 < hexSlack p.1 p.2 := by simpa [posB] using hp.2
    obtain ⟨k, hk1, hk2⟩ := exists_supp_of_pos hU hV hUV hpos
    exact Finset.mem_biUnion.2 ⟨k, Finset.mem_univ k, Finset.mem_product.2 ⟨hk1, hk2⟩⟩
  calc 24 = P.card := card_pos_entries.symm
    _ ≤ (Finset.univ.biUnion fun k => rowSupp U k ×ˢ colSupp V k).card := Finset.card_le_card hsub
    _ ≤ ∑ k, (rowSupp U k ×ˢ colSupp V k).card := Finset.card_biUnion_le
    _ = ∑ k, (rowSupp U k).card * (colSupp V k).card := by
        simp [Finset.card_product]

/-- If two members of a finite family of finsets meet, the union is strictly smaller than the
sum of the cardinalities. -/
theorem card_biUnion_lt_sum_of_not_disjoint {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (f : ι → Finset α) {k l : ι} (hk : k ∈ s) (hl : l ∈ s) (hkl : k ≠ l)
    (hmeet : ¬ Disjoint (f k) (f l)) :
    (s.biUnion f).card < ∑ i ∈ s, (f i).card := by
  classical
  obtain ⟨x, hxk, hxl⟩ := Finset.not_disjoint_iff.1 hmeet
  set s' := s.erase k with hs'
  have hunion : s.biUnion f = f k ∪ s'.biUnion f := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_union]
    constructor
    · rintro ⟨i, hi, hy⟩
      by_cases hik : i = k
      · exact Or.inl (hik ▸ hy)
      · exact Or.inr ⟨i, Finset.mem_erase.2 ⟨hik, hi⟩, hy⟩
    · rintro (hy | ⟨i, hi, hy⟩)
      · exact ⟨k, hk, hy⟩
      · exact ⟨i, (Finset.mem_erase.1 hi).2, hy⟩
  have hl' : l ∈ s' := Finset.mem_erase.2 ⟨Ne.symm hkl, hl⟩
  have hxB : x ∈ s'.biUnion f := Finset.mem_biUnion.2 ⟨l, hl', hxl⟩
  have hinter : 1 ≤ (f k ∩ s'.biUnion f).card :=
    Finset.card_pos.2 ⟨x, Finset.mem_inter.2 ⟨hxk, hxB⟩⟩
  have hcard := Finset.card_union_add_card_inter (f k) (s'.biUnion f)
  have hB : (s'.biUnion f).card ≤ ∑ i ∈ s', (f i).card := Finset.card_biUnion_le
  have hsum : ∑ i ∈ s, (f i).card = (f k).card + ∑ i ∈ s', (f i).card := by
    rw [hs', Finset.add_sum_erase s (fun i => (f i).card) hk]
  rw [hunion, hsum]
  omega

/-- Target `248693ea7bb8` (180p): no nonnegative factorization of the hexagon slack matrix
through 4, i.e. `rank+(S) ≥ 5`. -/
theorem hex_no_nonneg_factor_through_four :
    let S : Matrix (Fin 6) (Fin 6) ℚ :=
      Matrix.of fun i j => (![0, 0, 1, 2, 2, 1] : Fin 6 → ℚ) (j - i)
    ¬ ∃ U : Matrix (Fin 6) (Fin 4) ℚ, ∃ V : Matrix (Fin 4) (Fin 6) ℚ,
      (∀ i k, 0 ≤ U i k) ∧ (∀ k j, 0 ≤ V k j) ∧ U * V = S := by
  intro S h
  obtain ⟨U, V, hU, hV, hUV⟩ := h
  have hUV' : U * V = hexSlack := hUV
  classical
  set R := rowSupp U with hR
  set C := colSupp V with hC
  let rect : Fin 4 → Finset (Fin 6 × Fin 6) := fun k => R k ×ˢ C k
  have hcount := cover_count hU hV hUV'
  have hle : ∀ k, (R k).card * (C k).card ≤ 6 := fun k =>
    rect_card_le_six _ _ (supp_isRect hU hV hUV' k)
  have hsum_le : ∑ k, (R k).card * (C k).card ≤ 24 := by
    calc ∑ k, (R k).card * (C k).card ≤ ∑ _k : Fin 4, 6 := Finset.sum_le_sum fun k _ => hle k
      _ = 24 := by simp
  have hsix : ∀ k, (R k).card * (C k).card = 6 := by
    intro k
    by_contra hne
    have hlt : (R k).card * (C k).card < 6 := lt_of_le_of_ne (hle k) hne
    have hstrict : ∑ k, (R k).card * (C k).card < ∑ _k : Fin 4, 6 :=
      Finset.sum_lt_sum (fun k _ => hle k) ⟨k, Finset.mem_univ k, hlt⟩
    simp at hstrict
    have hcount' : 24 ≤ ∑ k, (R k).card * (C k).card := by rw [hR, hC]; exact hcount
    omega
  have hsum24 : ∑ k, (rect k).card = 24 := by
    simp only [rect, Finset.card_product]
    rw [Finset.sum_congr rfl fun k _ => hsix k]
    simp
  -- pairwise disjoint
  have hdisj : ∀ k l : Fin 4, k ≠ l → Disjoint (rect k) (rect l) := by
    intro k l hkl
    by_contra hmeet
    have hlt := card_biUnion_lt_sum_of_not_disjoint (Finset.univ : Finset (Fin 4)) rect
      (Finset.mem_univ k) (Finset.mem_univ l) hkl hmeet
    have hP : 24 ≤ ((Finset.univ : Finset (Fin 4)).biUnion rect).card := by
      set P := (Finset.univ : Finset (Fin 6 × Fin 6)).filter fun p => posB p.1 p.2
      have hsub : P ⊆ (Finset.univ : Finset (Fin 4)).biUnion rect := by
        intro p hp
        rw [Finset.mem_filter] at hp
        have hpos : 0 < hexSlack p.1 p.2 := by simpa [posB] using hp.2
        obtain ⟨t, ht1, ht2⟩ := exists_supp_of_pos hU hV hUV hpos
        exact Finset.mem_biUnion.2 ⟨t, Finset.mem_univ t, Finset.mem_product.2 ⟨ht1, ht2⟩⟩
      calc 24 = P.card := card_pos_entries.symm
        _ ≤ _ := Finset.card_le_card hsub
    have hsum' : ∑ i ∈ (Finset.univ : Finset (Fin 4)), (rect i).card = 24 := hsum24
    omega
  -- each rectangle is listed
  have hmem : ∀ k, (R k, C k) ∈ sixList := fun k =>
    six_mem_list _ _ (supp_isRect hU hV hUV' k) (hsix k)
  have hidx : ∀ k, ∃ n : ℕ, n < sixList.length ∧ sixList.getD n ({}, {}) = (R k, C k) := by
    intro k
    obtain ⟨n, hn, heq⟩ := List.mem_iff_getElem.1 (hmem k)
    refine ⟨n, hn, ?_⟩
    rw [List.getD_eq_getElem _ _ hn, heq]
  choose idx hidx_lt hidx_eq using hidx
  -- index each support rectangle in the list of twelve
  have hmem : ∀ k, (R k, C k) ∈ sixList := fun k =>
    six_mem_list _ _ (supp_isRect hU hV hUV' k) (hsix k)
  have hidx : ∀ k, ∃ n : Fin sixList.length, sixList[n] = (R k, C k) := by
    intro k
    obtain ⟨n, hn, heq⟩ := List.mem_iff_getElem.1 (hmem k)
    exact ⟨⟨n, hn⟩, heq⟩
  choose idx hidx_eq using hidx
  have hdj : ∀ k l : Fin 4, k ≠ l → dj sixList[idx k] sixList[idx l] = true := by
    intro k l hkl
    rw [hidx_eq k, hidx_eq l]
    have hd := hdisj k l hkl
    simp only [rect] at hd
    simp only [dj, cellsOf]
    exact decide_eq_true hd
  have hrep := no_four_listed_disjoint (idx 0) (idx 1) (idx 2) (idx 3)
    (hdj 0 1 (by decide)) (hdj 0 2 (by decide)) (hdj 0 3 (by decide))
    (hdj 1 2 (by decide)) (hdj 1 3 (by decide)) (hdj 2 3 (by decide))
  -- a repeated index gives two equal nonempty rectangles, contradicting disjointness
  have hne_empty : ∀ k, rect k ≠ ∅ := by
    intro k hk
    have hc : (rect k).card = 6 := by simp [rect, Finset.card_product, hsix k]
    rw [hk] at hc
    simp at hc
  have collide : ∀ k l : Fin 4, idx k = idx l → k ≠ l → False := by
    intro k l heq hkl
    have hpair : (R k, C k) = (R l, C l) := by rw [← hidx_eq k, ← hidx_eq l, heq]
    have hcells : rect k = rect l := by
      obtain ⟨h1, h2⟩ := Prod.mk.inj hpair
      simp only [rect, h1, h2]
    have hd := hdisj k l hkl
    rw [hcells] at hd
    exact hne_empty l (disjoint_self.1 hd)
  rcases hrep with h | h | h | h | h | h
  · exact collide 0 1 h (by decide)
  · exact collide 0 2 h (by decide)
  · exact collide 0 3 h (by decide)
  · exact collide 1 2 h (by decide)
  · exact collide 1 3 h (by decide)
  · exact collide 2 3 h (by decide)

/-! ### Exact algebraic ranks -/

/-- Signed 6×3 left factor of `hexSlack`, as in brick 2mh. -/
def U3_signed : Matrix (Fin 6) (Fin 3) ℚ :=
  !![1, -1,  0;
     1,  0, -1;
     1,  1, -1;
     1,  1,  0;
     1,  0,  1;
     1, -1,  1]

/-- Signed 3×6 right factor of `hexSlack`, as in brick 2mh. -/
def V3_signed : Matrix (Fin 3) (Fin 6) ℚ :=
  !![1, 1, 1,  1,  1,  1;
     1, 1, 0, -1, -1,  0;
     0, 1, 1,  0, -1, -1]

theorem U3_mul_V3 : U3_signed * V3_signed = hexSlack := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [U3_signed, V3_signed, hexSlack, Matrix.mul_apply, Fin.sum_univ_three] <;>
    norm_num

theorem rank_le_of_mul_eq {m n a : ℕ} {A : Matrix (Fin m) (Fin n) ℚ}
    {U : Matrix (Fin m) (Fin a) ℚ} {V : Matrix (Fin a) (Fin n) ℚ}
    (hUV : U * V = A) : A.rank ≤ a := by
  rw [← hUV]
  exact (Matrix.rank_mul_le_left U V).trans (by simpa using Matrix.rank_le_width U)

/-- The leading 3×3 minor of `hexSlack`. -/
def minor3 : Matrix (Fin 3) (Fin 3) ℚ :=
  hexSlack.submatrix ![0, 1, 2] ![0, 1, 2]

theorem minor3_det : minor3.det = 1 := by
  rw [Matrix.det_fin_three]
  simp [minor3, hexSlack]

theorem three_le_rank : 3 ≤ hexSlack.rank := by
  have hdet : minor3.det ≠ 0 := by rw [minor3_det]; norm_num
  have hr : minor3.rank = 3 := by
    simpa using Matrix.rank_of_det_ne_zero hdet
  have hle : minor3.rank ≤ hexSlack.rank := Matrix.rank_submatrix_le hexSlack _ _
  omega

/-- Target `62dfa4f3e1e0` (30p): the hexagon slack matrix has rational rank 3. -/
theorem hex_rank_eq_three :
    let S : Matrix (Fin 6) (Fin 6) ℚ :=
      Matrix.of fun i j => (![0, 0, 1, 2, 2, 1] : Fin 6 → ℚ) (j - i)
    S.rank = 3 := by
  have hle : hexSlack.rank ≤ 3 := rank_le_of_mul_eq U3_mul_V3
  have hge : 3 ≤ hexSlack.rank := three_le_rank
  exact le_antisymm hle hge

/-- Kronecker square of the signed factors. -/
theorem kron_factor :
    Matrix.kroneckerMap (fun x y => x * y) U3_signed U3_signed *
      Matrix.kroneckerMap (fun x y => x * y) V3_signed V3_signed =
      Matrix.kroneckerMap (fun x y => x * y) hexSlack hexSlack := by
  rw [← Matrix.mul_kronecker_mul, U3_mul_V3]

/-- `(S ⊗ S).rank ≤ 9`: the Kronecker square of the signed rank-3 factors has width 9. -/
theorem kron_rank_le_nine :
    (Matrix.kroneckerMap (fun x y => x * y) hexSlack hexSlack).rank ≤ 9 := by
  rw [← kron_factor]
  refine (Matrix.rank_mul_le_left _ _).trans (le_trans (Matrix.rank_le_card_width _) ?_)
  simp

/-- The 3×3 minor of `S` on rows and columns `{0, 1, 2}`, tensored with itself, is a 9×9 minor
of `S ⊗ S`. -/
def minor9 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℚ :=
  Matrix.kroneckerMap (fun x y => x * y) minor3 minor3

theorem minor9_det : minor9.det = 1 := by
  rw [minor9, Matrix.det_kronecker, minor3_det]
  simp

theorem nine_le_kron_rank :
    9 ≤ (Matrix.kroneckerMap (fun x y => x * y) hexSlack hexSlack).rank := by
  have hdet : minor9.det ≠ 0 := by rw [minor9_det]; norm_num
  have hr : minor9.rank = 9 := by
    have := Matrix.rank_of_det_ne_zero hdet
    simpa using this
  have hsub : minor9 =
      (Matrix.kroneckerMap (fun x y => x * y) hexSlack hexSlack).submatrix
        (Prod.map ![0, 1, 2] ![0, 1, 2]) (Prod.map ![0, 1, 2] ![0, 1, 2]) := by
    rw [minor9, minor3, Matrix.kroneckerMap_submatrix_submatrix]
  have hle : minor9.rank ≤ (Matrix.kroneckerMap (fun x y => x * y) hexSlack hexSlack).rank := by
    rw [hsub]
    exact Matrix.rank_submatrix_le _ _ _
  omega

/-- Target `0f30f0aec4ae` (30p): the Kronecker square of the hexagon slack matrix has rational
rank 9. -/
theorem hex_kron_rank_eq_nine :
    let S : Matrix (Fin 6) (Fin 6) ℚ :=
      Matrix.of fun i j => (![0, 0, 1, 2, 2, 1] : Fin 6 → ℚ) (j - i)
    (Matrix.kroneckerMap (fun x y => x * y) S S).rank = 9 :=
  le_antisymm kron_rank_le_nine nine_le_kron_rank

/-! ### Break test: fooling set of size 4 -/

/-- A fooling set on the support of `hexSlack`: positive entries such that for any two distinct
members, one of the two cross entries is zero. No combinatorial rectangle contains two of them. -/
def IsFooling (F : Finset (Fin 6 × Fin 6)) : Prop :=
  (∀ p ∈ F, 0 < hexSlack p.1 p.2) ∧
    ∀ p ∈ F, ∀ q ∈ F, p ≠ q → hexSlack p.1 q.2 = 0 ∨ hexSlack q.1 p.2 = 0

/-- The four support cells `(0,2)`, `(1,3)`, `(2,0)`, `(5,1)`. -/
def fool4 : Finset (Fin 6 × Fin 6) := {(0, 2), (1, 3), (2, 0), (5, 1)}

theorem fool4_card : fool4.card = 4 := by decide

theorem fool4_isFooling : IsFooling fool4 := by
  constructor
  · decide
  · decide

/-- Break test: the support of `S` carries a fooling set of size 4, so the fooling-set bound alone
stops at 4; the rectangle-cover obstruction `hex_no_nonneg_factor_through_four` is what reaches 5.
(The explicit size-5 nonnegative factorization of brick 2mh shows that 5 is tight.) -/
theorem break_fooling_set_four :
    ∃ F : Finset (Fin 6 × Fin 6), F.card = 4 ∧ IsFooling F :=
  ⟨fool4, fool4_card, fool4_isFooling⟩

/-- The lower bound restated: `rank+(S) > 4`. -/
theorem hex_nonneg_rank_gt_four :
    let S : Matrix (Fin 6) (Fin 6) ℚ :=
      Matrix.of fun i j => (![0, 0, 1, 2, 2, 1] : Fin 6 → ℚ) (j - i)
    ¬ ∃ U : Matrix (Fin 6) (Fin 4) ℚ, ∃ V : Matrix (Fin 4) (Fin 6) ℚ,
      (∀ i k, 0 ≤ U i k) ∧ (∀ k j, 0 ≤ V k j) ∧ U * V = S :=
  hex_no_nonneg_factor_through_four

end KBL.HexagonNonnegRankLower
