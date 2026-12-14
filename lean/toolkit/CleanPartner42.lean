import Mathlib

/-! kbl lean/toolkit/CleanPartner42.lean (README 2cz): the proof of pnp row 909ebd8779ae (lead-minted, owner lead-equal, parent 7d061fc0dd56; hunt desk,
council run-2250-1214, hunt/2026-12-14-2252, Celestia executor, no worker ask). Created with AI assistance.
English: for the row's layout-42 test words (length at most 3, at most one blank) the hypothesis says the pairing
of the left run and the right run of the reversed word is nonzero exactly when every letter is a deletion or red.
Take any deleted colour c and deletion position k. The clean word (d, red, red in position order) passes, so its
pairing is nonzero. Each single-blank replacement fails the test (blank is neither a deletion nor red), so its
own pairing is zero; and since the right side reads blank exactly as red (B red = B blank), its own right
partner is the clean row's partner v. So one common right partner v gives nonzero, zero, zero.
DMP frame. COUNT: 3 words per (c, k), 9 contexts in all (3 colours x 3 positions), one right partner per (c, k).
WHY-LINKS: hypothesis at w = clean word (mpr), at w = each blank word (mp, contrapositive); B red = B blank makes the
three reversed right runs equal (`hrun`). TICKS: `hlen` (length 3 in every position), `hrun` (common partner),
three instantiations. BREAK first: without B red = B blank the blank words' right partners differ from v and the
zero claims are about the wrong pairing; with two blanks the filter bound (at most one blank) would exclude the
word from the hypothesis. Neither happens: each word has exactly 0 or 1 blank. Statement unchanged (pasted from
og show 22:53 CET, byte-compared by script). -/

namespace CleanPartner42

/-- Row 909ebd8779ae, statement unchanged: one common right partner gives nonzero, zero, zero
for the clean row and its two single-blank replacements. -/
theorem clean_partner_909ebd8779ae :
    let I := Fin 3
    let V := I → ℤ
    let M := Matrix I I ℤ
    let cross := fun (u v : V) => (![u 1*v 2-u 2*v 1, u 2*v 0-u 0*v 2, u 0*v 1-u 1*v 0] : V)
    let dot := fun (u v : V) => ∑ i, u i * v i
    let pair := fun (D : M) (u v : V) => ∑ i, ∑ j, D i j * u i * v j
    let col := fun (D : M) (v : V) (i : I) => ∑ j, D i j * v j
    let L := Option I × Bool
    let red : L := (some 0,false)
    let blank : L := (none,false)
    let run := fun (A : L → M) (x : V) (w : List L) => w.foldl (fun t e i => ∑ j, A e i j * t j) x
    let t := fun (d : L) (k : I) (r s : L) =>
      if k = 0 then [d,r,s] else if k = 1 then [r,d,s] else [r,s,d]
    ∀ (A B : L → M) (x y : V) (D : M),
      B red = B blank →
      (∀ w : List L, w.length ≤ 3 → (w.filter fun e => e.1.isNone).length ≤ 1 →
        (pair D (run A x w) (run B y w.reverse) ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some 0)) →
      ∀ c k : I, let d : L := (some c,true)
        let v := run B y (t d k red red).reverse
        pair D (run A x (t d k red red)) v ≠ 0 ∧
        pair D (run A x (t d k blank red)) v = 0 ∧
        pair D (run A x (t d k red blank)) v = 0 := by
  intro I V M cross dot pair col L red blank run t A B x y D hB h c k d v
  -- every word t d k r s with r, s ∈ {red, blank} has length 3
  have hlen : ∀ r s : L, (t d k r s).length = 3 := by
    intro r s; simp only [t]; split_ifs <;> rfl
  -- the B side reads blank exactly as red (hB), so all three right partners equal v
  have hrun : ∀ (r s : L), (r = red ∨ r = blank) → (s = red ∨ s = blank) →
      run B y (t d k r s).reverse = v := by
    intro r s hr hs
    have e1 : B r = B red := by rcases hr with rfl | rfl; rfl; exact hB.symm
    have e2 : B s = B red := by rcases hs with rfl | rfl; rfl; exact hB.symm
    simp only [v, run, t]
    split_ifs <;> simp [List.foldl, e1, e2]
  have hd1 : d.1 = some c := rfl
  have hd2 : d.2 = true := rfl
  refine ⟨?_, ?_, ?_⟩
  · -- clean word: every letter is the deletion d (flag true) or red (colour 0)
    have hw := h (t d k red red) (by rw [hlen]) (by
      simp only [t, red, d]; split_ifs <;> simp)
    exact hw.mpr (by
      intro e he
      simp only [t] at he
      split_ifs at he <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he <;>
        rcases he with h1 | h1 | h1 <;> rw [h1] <;>
        first | exact Or.inl rfl | exact Or.inr rfl)
  · have hw := h (t d k blank red) (by rw [hlen]) (by
      simp only [t, red, blank, d]; split_ifs <;> simp)
    rw [← hrun blank red (Or.inr rfl) (Or.inl rfl)]
    by_contra hne
    have := (hw.mp hne) blank (by simp only [t]; split_ifs <;> simp)
    simp [blank] at this
  · have hw := h (t d k red blank) (by rw [hlen]) (by
      simp only [t, red, blank, d]; split_ifs <;> simp)
    rw [← hrun red blank (Or.inl rfl) (Or.inr rfl)]
    by_contra hne
    have := (hw.mp hne) blank (by simp only [t]; split_ifs <;> simp)
    simp [blank] at this
end CleanPartner42

#print axioms CleanPartner42.clean_partner_909ebd8779ae
