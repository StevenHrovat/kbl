import Mathlib

/-! AG25PrunedWalk (kbl lean/toolkit, README 2bm): a pruned powerset walk for antitone row-set maps, and pnp row
52eca25ef6a9 proved with it (hunt desk, council run-2320, hunt/2026-12-13-2323, Celestia executor, no worker ask).
Created with AI assistance.
English: in the AG25 cover family's mask 108 case (row 1 of the 25 x 30 table), for every subset T of the fifteen
listed columns, if at least six rows are zero on all of T and at least six rows are zero on all of the other
listed columns, then both sets have exactly six rows and their sorted bit masks are one of the nine listed pairs.
DMP frame. COUNT: 2^15 = 32768 subsets T; a pruned walk visits 5367 nodes and reaches 24 leaves (census by
script, all 24 meet the claim). WHY-LINKS: "zero on all of T" is antitone in T, so once fewer than six rows are
zero on the columns already put in T (or already put outside T), no completion can meet the hypothesis and the
whole subtree is closed at once. TICKS: one generic soundness lemma (`chk_sound`, any antitone row-set map),
one bitmask bridge (`land_eq_zero_iff`: r &&& m = 0 iff r is zero on every column of m), one kernel `decide`
on the walk. BREAK first: the walk is only sound if the mask test counts the same rows as the Finset filter
(`inv` ties each mask bit to one column of the Finset) and if the two branches really split T (needs the column
list without repeats, `List.Nodup`); a direct kernel `decide` over the whole powerset ran out of memory
(stopped by us at 3 min with 12.4 GB of its 12 GB container limit in use), which is why the pruning brick exists.
Brick: `KBL.AG25W.chk` / `chk_sound` (pruned powerset walk for antitone row-set maps). -/

namespace KBL.AG25W

/-- `inv m I`: the set bits of the mask `m` are exactly the columns of `I`. -/
def inv (m : ℕ) (I : Finset (Fin 30)) : Prop := ∀ j : ℕ, m.testBit j = true ↔ ∃ x ∈ I, (x : ℕ) = j

theorem inv_empty : inv 0 ∅ := by
  intro j; simp [Nat.zero_testBit]

theorem inv_insert {m : ℕ} {I : Finset (Fin 30)} (h : inv m I) (a : Fin 30) :
    inv (m ||| 2 ^ (a : ℕ)) (insert a I) := by
  intro j
  rw [Nat.testBit_lor, Nat.testBit_two_pow, Bool.or_eq_true, h j]
  simp only [Finset.mem_insert, decide_eq_true_eq]
  constructor
  · rintro (⟨x, hx, rfl⟩ | rfl)
    · exact ⟨x, Or.inr hx, rfl⟩
    · exact ⟨a, Or.inl rfl, rfl⟩
  · rintro ⟨x, hx | hx, rfl⟩
    · exact Or.inr (by rw [hx])
    · exact Or.inl ⟨x, hx, rfl⟩

/-- Bitmask bridge: `r &&& m = 0` iff `r` has a zero bit at every column of `I`. -/
theorem land_eq_zero_iff {m : ℕ} {I : Finset (Fin 30)} (h : inv m I) (r : ℕ) :
    (r &&& m = 0) ↔ ∀ x ∈ I, r.testBit (x : ℕ) = false := by
  constructor
  · intro hr x hx
    have hm : m.testBit (x : ℕ) = true := (h x).2 ⟨x, hx, rfl⟩
    have := congrArg (fun n => n.testBit (x : ℕ)) hr
    simp only [Nat.testBit_land, Nat.zero_testBit, hm, Bool.and_true] at this
    exact this
  · intro hr
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_land, Nat.zero_testBit]
    cases hm : m.testBit i
    · simp
    · obtain ⟨x, hx, rfl⟩ := (h i).1 hm
      simp [hr x hx]

/-- The pruned walk over the subsets of the column list `D`. `I` holds the columns put in `T` so far,
`E` those put outside `T`; `mI`, `mE` are their masks. A node closes when the mask count `cnt` of
either side is below six; a leaf asks `leaf I E`. -/
def chk (cnt : ℕ → ℕ) (leaf : Finset (Fin 30) → Finset (Fin 30) → Bool) :
    List (Fin 30) → ℕ → ℕ → Finset (Fin 30) → Finset (Fin 30) → Bool
  | [], mI, mE, I, E => decide (cnt mI < 6) || decide (cnt mE < 6) || leaf I E
  | a :: D, mI, mE, I, E => decide (cnt mI < 6) || decide (cnt mE < 6) ||
      (chk cnt leaf D (mI ||| 2 ^ (a : ℕ)) mE (insert a I) E &&
        chk cnt leaf D mI (mE ||| 2 ^ (a : ℕ)) I (insert a E))

/-- Soundness of the walk, for any antitone row-set map `Aset` whose size the mask count bounds. -/
theorem chk_sound (cnt : ℕ → ℕ) (leaf : Finset (Fin 30) → Finset (Fin 30) → Bool)
    (Aset : Finset (Fin 30) → Finset (Fin 25)) (Q : Finset (Fin 30) → Finset (Fin 30) → Prop)
    (anti : ∀ I J, I ⊆ J → Aset J ⊆ Aset I)
    (hcnt : ∀ m I, inv m I → (Aset I).card ≤ cnt m)
    (hleaf : ∀ I E, leaf I E = true → 6 ≤ (Aset I).card → 6 ≤ (Aset E).card → Q I E) :
    ∀ (D : List (Fin 30)) (mI mE : ℕ) (I E : Finset (Fin 30)), D.Nodup → inv mI I → inv mE E →
      chk cnt leaf D mI mE I E = true → ∀ T ⊆ D.toFinset,
      6 ≤ (Aset (I ∪ T)).card → 6 ≤ (Aset (E ∪ (D.toFinset \ T))).card →
      Q (I ∪ T) (E ∪ (D.toFinset \ T)) := by
  intro D
  induction D with
  | nil =>
    intro mI mE I E _ hI hE hc T hT h1 h2
    have hT0 : T = ∅ := by simpa using hT
    subst hT0
    simp only [List.toFinset_nil, Finset.union_empty, Finset.sdiff_self] at h1 h2 ⊢
    simp only [chk, Bool.or_eq_true, decide_eq_true_eq] at hc
    rcases hc with (hc | hc) | hc
    · exact absurd (lt_of_le_of_lt (hcnt _ _ hI) hc) (by omega)
    · exact absurd (lt_of_le_of_lt (hcnt _ _ hE) hc) (by omega)
    · exact hleaf I E hc h1 h2
  | cons a D ih =>
    intro mI mE I E hnd hI hE hc T hT h1 h2
    have ha : a ∉ D := (List.nodup_cons.mp hnd).1
    have hnd' : D.Nodup := (List.nodup_cons.mp hnd).2
    simp only [chk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with (hc | hc) | ⟨hin, hout⟩
    · have := (anti I (I ∪ T) Finset.subset_union_left)
      have := Finset.card_le_card this
      have := hcnt _ _ hI
      omega
    · have := (anti E (E ∪ ((a :: D).toFinset \ T)) Finset.subset_union_left)
      have := Finset.card_le_card this
      have := hcnt _ _ hE
      omega
    · have haD : a ∉ D.toFinset := by simpa using ha
      by_cases haT : a ∈ T
      · have hT' : T.erase a ⊆ D.toFinset := by
          intro x hx
          have hx' := Finset.mem_erase.mp hx
          have := hT hx'.2
          simp only [List.toFinset_cons, Finset.mem_insert] at this
          rcases this with h | h
          · exact absurd h hx'.1
          · exact h
        have e1 : I ∪ T = insert a I ∪ T.erase a := by
          ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (h | h)
            · exact Or.inl (Or.inr h)
            · by_cases hxa : x = a
              · exact Or.inl (Or.inl hxa)
              · exact Or.inr ⟨hxa, h⟩
          · rintro ((h | h) | ⟨_, h⟩)
            · exact Or.inr (h ▸ haT)
            · exact Or.inl h
            · exact Or.inr h
        have e2 : (a :: D).toFinset \ T = D.toFinset \ T.erase a := by
          ext x; simp only [List.toFinset_cons, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨h | h, hxT⟩
            · exact absurd (h ▸ haT) hxT
            · exact ⟨h, fun h' => hxT h'.2⟩
          · rintro ⟨h, hxT⟩
            refine ⟨Or.inr h, fun h' => hxT ⟨?_, h'⟩⟩
            rintro rfl; exact haD h
        rw [e1] at h1 ⊢
        rw [e2] at h2 ⊢
        exact ih _ _ _ _ hnd' (inv_insert hI a) hE hin _ hT' h1 h2
      · have hT' : T ⊆ D.toFinset := by
          intro x hx
          have := hT hx
          simp only [List.toFinset_cons, Finset.mem_insert] at this
          rcases this with h | h
          · exact absurd (h ▸ hx) haT
          · exact h
        have e2 : E ∪ (a :: D).toFinset \ T = insert a E ∪ D.toFinset \ T := by
          ext x; simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro (h | ⟨h | h, hxT⟩)
            · exact Or.inl (Or.inr h)
            · exact Or.inl (Or.inl h)
            · exact Or.inr ⟨h, hxT⟩
          · rintro ((h | h) | ⟨h, hxT⟩)
            · exact Or.inr ⟨Or.inl h, h ▸ haT⟩
            · exact Or.inl h
            · exact Or.inr ⟨Or.inr h, hxT⟩
        rw [e2] at h2 ⊢
        exact ih _ _ _ _ hnd' hI (inv_insert hE a) hout _ hT' h1 h2

/-- The table's rows (copied from the row's statement). -/
def rowsL : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]

/-- Rows zero on every column of `T`. -/
def AsetL (T : Finset (Fin 30)) : Finset (Fin 25) :=
  Finset.univ.filter (fun p => ∀ j ∈ T, (rowsL.getD p.val 0).testBit j.val = false)

/-- The same count read off a mask. -/
def cntL (m : ℕ) : ℕ := (Finset.univ.filter (fun p : Fin 25 => rowsL.getD p.val 0 &&& m = 0)).card

def maskL (P : Finset (Fin 25)) : ℕ := ∑ p ∈ P, (2:ℕ)^p.val

def cand1 : List (ℕ × ℕ) :=
  [(35862,2359946),(99350,2360074),(164498,17567750),(328070,3309586),(328326,5277714),(328330,4230162),(331910,5406738),(560146,17105538),(856070,1212946)]

/-- The leaf claim, as the row states it. -/
def QL (I E : Finset (Fin 30)) : Prop :=
  (AsetL I).card ≤ 6 ∧ (AsetL E).card ≤ 6 ∧
    (min (maskL (AsetL I)) (maskL (AsetL E)), max (maskL (AsetL I)) (maskL (AsetL E))) ∈ cand1

instance (I E : Finset (Fin 30)) : Decidable (QL I E) := by unfold QL; infer_instance

def leafL (I E : Finset (Fin 30)) : Bool := decide (QL I E)

/-- The fifteen opening columns, as a list without repeats. -/
def colsL : List (Fin 30) := [0,3,5,9,10,13,14,15,17,18,20,22,26,27,29]

theorem anti_L : ∀ I J, I ⊆ J → AsetL J ⊆ AsetL I := by
  intro I J hIJ p hp
  simp only [AsetL, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact fun j hj => hp j (hIJ hj)

theorem hcnt_L : ∀ m I, inv m I → (AsetL I).card ≤ cntL m := by
  intro m I h
  have e : AsetL I = Finset.univ.filter (fun p : Fin 25 => rowsL.getD p.val 0 &&& m = 0) :=
    Finset.filter_congr (fun p _ => (land_eq_zero_iff h _).symm)
  exact le_of_eq (congrArg Finset.card e)

/-- The kernel walk: 5367 nodes, 24 leaves. -/
theorem walk_ok : chk cntL leafL colsL 0 0 ∅ ∅ = true := by
  decide +kernel

theorem colsL_nodup : colsL.Nodup := by decide

theorem colsL_toFinset :
    colsL.toFinset = ({0,3,5,9,10,13,14,15,17,18,20,22,26,27,29} : Finset (Fin 30)) := by decide

theorem walk_claim (T : Finset (Fin 30))
    (hT : T ⊆ ({0,3,5,9,10,13,14,15,17,18,20,22,26,27,29} : Finset (Fin 30))) :
    6 ≤ (AsetL T).card →
    6 ≤ (AsetL (({0,3,5,9,10,13,14,15,17,18,20,22,26,27,29} : Finset (Fin 30)) \ T)).card →
    QL T (({0,3,5,9,10,13,14,15,17,18,20,22,26,27,29} : Finset (Fin 30)) \ T) := by
  intro h1 h2
  have hT' : T ⊆ colsL.toFinset := by rw [colsL_toFinset]; exact hT
  have key := chk_sound cntL leafL AsetL QL anti_L hcnt_L
    (fun I E hl _ _ => of_decide_eq_true hl) colsL 0 0 ∅ ∅ colsL_nodup inv_empty inv_empty walk_ok T hT'
  rw [colsL_toFinset] at key
  simp only [Finset.empty_union] at key
  exact key h1 h2

end KBL.AG25W

open KBL.AG25W in
theorem t_52eca25ef6a9 :
let rows : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
let zero := fun (p : Fin 25) (j : Fin 30) => (rows.getD p.val 0).testBit j.val = false
let mask := fun (P : Finset (Fin 25)) => ∑ p ∈ P, (2:ℕ)^p.val
let candidates : ℕ → List (ℕ × ℕ) := fun r =>
  if r = 0 then [(68629,1311369),(100373,1311113),(199685,4489857),(295561,16845829),(295569,18940933),(295697,3735557),(311825,19464197),(442385,2687109),(590469,4603921)]
  else if r = 1 then [(35862,2359946),(99350,2360074),(164498,17567750),(328070,3309586),(328326,5277714),(328330,4230162),(331910,5406738),(560146,17105538),(856070,1212946)]
  else if r = 13 then [(42516,6643712),(75924,18132992),(140316,4530816),(173076,6627456),(320128,2631700),(340608,1188884),(369280,663580),(534556,17080960),(600084,18129408)]
  else [(8699924,11010944),(8700944,11076224),(8720404,9569152),(8722436,9601664),(8749076,9044864),(9470608,25499648),(9569920,12910612),(10551940,12895232),(11012736,25460756)]
∀ T ∈ ({0,3,5,9,10,13,14,15,17,18,20,22,26,27,29} : Finset (Fin 30)).powerset,
  let A := Finset.univ.filter (fun p => ∀ j ∈ T, zero p j)
  let B := Finset.univ.filter (fun p => ∀ j ∈ ({0,3,5,9,10,13,14,15,17,18,20,22,26,27,29} : Finset (Fin 30)) \ T, zero p j)
  6 ≤ A.card → 6 ≤ B.card → A.card ≤ 6 ∧ B.card ≤ 6 ∧ (min (mask A) (mask B), max (mask A) (mask B)) ∈ candidates 1 := by
  intro rows zero mask candidates T hT A B hA hB
  exact KBL.AG25W.walk_claim T (Finset.mem_powerset.mp hT) hA hB

#print axioms t_52eca25ef6a9
