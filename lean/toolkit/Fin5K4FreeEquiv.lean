import Mathlib

namespace KBL.Fin5K4FreeEquiv

abbrev V := Fin 5
abbrev E := {p : V × V // p.1 < p.2}

def Is3ColorableEdges (x : E → Bool) : Prop :=
  ∃ c : V → Fin 3, ∀ e : E, x e = true → c e.1.1 ≠ c e.1.2

def adj (x : E → Bool) (u v : V) : Bool :=
  if h : u < v then x ⟨(u, v), h⟩
  else if h : v < u then x ⟨(v, u), h⟩
  else false

def HasK4 (x : E → Bool) : Prop :=
  ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    adj x a b = true ∧ adj x a c = true ∧ adj x a d = true ∧
    adj x b c = true ∧ adj x b d = true ∧ adj x c d = true

theorem adj_symm (x : E → Bool) (u v : V) : adj x u v = adj x v u := by
  unfold adj
  rcases lt_trichotomy u v with h | h | h
  · have h' : ¬ v < u := not_lt_of_gt h
    simp [h, h']
  · subst h; simp
  · have h' : ¬ u < v := not_lt_of_gt h
    simp [h, h']

theorem adj_irrefl (x : E → Bool) (u : V) : adj x u u = false := by
  simp [adj]

theorem adj_of_lt (x : E → Bool) {u v : V} (h : u < v) : adj x u v = x ⟨(u, v), h⟩ := by
  simp [adj, h]

theorem colorable_iff_adj (x : E → Bool) :
    Is3ColorableEdges x ↔ ∃ c : V → Fin 3, ∀ u v : V, adj x u v = true → c u ≠ c v := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun u v huv => ?_⟩
    rcases lt_trichotomy u v with h | h | h
    · have : x ⟨(u, v), h⟩ = true := by rw [← adj_of_lt x h]; exact huv
      exact hc _ this
    · subst h; simp [adj_irrefl] at huv
    · have hv : v < u := h
      have : x ⟨(v, u), hv⟩ = true := by
        rw [← adj_of_lt x hv, ← adj_symm]; exact huv
      exact (hc _ this).symm
  · rintro ⟨c, hc⟩
    refine ⟨c, fun e he => ?_⟩
    apply hc
    rw [adj_of_lt x e.2]; exact he

theorem four_into_three_collide (c0 c1 c2 c3 : Fin 3) :
    c0 = c1 ∨ c0 = c2 ∨ c0 = c3 ∨ c1 = c2 ∨ c1 = c3 ∨ c2 = c3 := by
  fin_cases c0 <;> fin_cases c1 <;> fin_cases c2 <;> fin_cases c3 <;> decide

theorem colorable_not_hasK4 (x : E → Bool) (h : Is3ColorableEdges x) : ¬ HasK4 x := by
  rintro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, eab, eac, ead, ebc, ebd, ecd⟩
  rw [colorable_iff_adj] at h
  obtain ⟨col, hc⟩ := h
  have coll := four_into_three_collide (col a) (col b) (col c) (col d)
  rcases coll with k | k | k | k | k | k
  · exact hc a b eab k
  · exact hc a c eac k
  · exact hc a d ead k
  · exact hc b c ebc k
  · exact hc b d ebd k
  · exact hc c d ecd k

/-! ### Triangle case -/

theorem two_outside (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ u v : V, u ≠ v ∧ u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ v ≠ a ∧ v ≠ b ∧ v ≠ c ∧
      ∀ w : V, w = a ∨ w = b ∨ w = c ∨ w = u ∨ w = v := by
  revert hab hac hbc
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- Is colour `k` available for `w` against the triangle `a b c`? -/
def avail (x : E → Bool) (a b c w : V) (k : Fin 3) : Bool :=
  if k = 0 then !adj x w a else if k = 1 then !adj x w b else !adj x w c

/-- First available colour (0 if none is). -/
def firstAvail (x : E → Bool) (a b c w : V) : Fin 3 :=
  if avail x a b c w 0 then 0 else if avail x a b c w 1 then 1 else 2

/-- First available colour different from `k` (falls back to `k`). -/
def altAvail (x : E → Bool) (a b c w : V) (k : Fin 3) : Fin 3 :=
  if avail x a b c w 0 && k != 0 then 0
  else if avail x a b c w 1 && k != 1 then 1
  else if avail x a b c w 2 && k != 2 then 2
  else k

theorem firstAvail_ok (x : E → Bool) (a b c w : V)
    (hmiss : ¬ (adj x w a = true ∧ adj x w b = true ∧ adj x w c = true)) :
    (adj x w a = true → firstAvail x a b c w ≠ 0) ∧
    (adj x w b = true → firstAvail x a b c w ≠ 1) ∧
    (adj x w c = true → firstAvail x a b c w ≠ 2) ∧
    (firstAvail x a b c w = 0 ∨ firstAvail x a b c w = 1 ∨ firstAvail x a b c w = 2) := by
  unfold firstAvail avail
  revert hmiss
  cases h1 : adj x w a <;> cases h2 : adj x w b <;> cases h3 : adj x w c <;> simp

theorem altAvail_spec (x : E → Bool) (a b c w : V) (k : Fin 3)
    (hmiss : ¬ (adj x w a = true ∧ adj x w b = true ∧ adj x w c = true)) :
    (altAvail x a b c w k ≠ k →
      altAvail x a b c w k ≠ k ∧
      (adj x w a = true → altAvail x a b c w k ≠ 0) ∧
      (adj x w b = true → altAvail x a b c w k ≠ 1) ∧
      (adj x w c = true → altAvail x a b c w k ≠ 2)) ∧
    (altAvail x a b c w k = k →
      (k ≠ 0 → adj x w a = true) ∧ (k ≠ 1 → adj x w b = true) ∧ (k ≠ 2 → adj x w c = true)) := by
  unfold altAvail avail
  revert hmiss
  cases h1 : adj x w a <;> cases h2 : adj x w b <;> cases h3 : adj x w c <;>
    fin_cases k <;> simp


/-- The colour of a triangle vertex: `a ↦ 0`, `b ↦ 1`, `c ↦ 2`. -/
def triCol (a b : V) (w : V) : Fin 3 := if w = a then 0 else if w = b then 1 else 2

theorem triangle_case (x : E → Bool) (hK : ¬ HasK4 x)
    (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (eab : adj x a b = true) (eac : adj x a c = true) (ebc : adj x b c = true) :
    Is3ColorableEdges x := by
  obtain ⟨u, v, huv, hua, hub, huc, hva, hvb, hvc, hcover⟩ := two_outside a b c hab hac hbc
  have hmiss : ∀ w : V, w ≠ a → w ≠ b → w ≠ c →
      ¬ (adj x w a = true ∧ adj x w b = true ∧ adj x w c = true) := by
    rintro w hwa hwb hwc ⟨h1, h2, h3⟩
    apply hK
    refine ⟨a, b, c, w, hab, hac, Ne.symm hwa, hbc, Ne.symm hwb, Ne.symm hwc, eab, eac, ?_, ebc, ?_, ?_⟩
    · rw [adj_symm]; exact h1
    · rw [adj_symm]; exact h2
    · rw [adj_symm]; exact h3
  have hmu := hmiss u hua hub huc
  have hmv := hmiss v hva hvb hvc
  let fu := firstAvail x a b c u
  let fv := firstAvail x a b c v
  -- chosen colours for u and v
  let cu : Fin 3 := if adj x u v = true ∧ fu = fv ∧ altAvail x a b c u fu ≠ fu
      then altAvail x a b c u fu else fu
  let cv : Fin 3 := if adj x u v = true ∧ fu = fv ∧ ¬ (altAvail x a b c u fu ≠ fu)
      then altAvail x a b c v fv else fv
  let col : V → Fin 3 := fun w =>
    if w = a then 0 else if w = b then 1 else if w = c then 2 else if w = u then cu else cv
  have hca : col a = 0 := by simp [col]
  have hcb : col b = 1 := by simp [col, Ne.symm hab]
  have hcc : col c = 2 := by simp [col, Ne.symm hac, Ne.symm hbc]
  have hcu : col u = cu := by simp [col, hua, hub, huc]
  have hcv : col v = cv := by simp [col, hva, hvb, hvc, Ne.symm huv]
  -- properties of cu and cv
  have hfu := firstAvail_ok x a b c u hmu
  have hfv := firstAvail_ok x a b c v hmv
  have hau := altAvail_spec x a b c u fu hmu
  have hav := altAvail_spec x a b c v fv hmv
  -- cu is valid for u
  have cu_ok : (adj x u a = true → cu ≠ 0) ∧ (adj x u b = true → cu ≠ 1) ∧
      (adj x u c = true → cu ≠ 2) := by
    by_cases hs : adj x u v = true ∧ fu = fv ∧ altAvail x a b c u fu ≠ fu
    · have hcu' : cu = altAvail x a b c u fu := ite_eq_left hs
      have := (hau.1 hs.2.2).2
      rw [hcu']; exact this
    · have hcu' : cu = fu := ite_eq_right hs
      rw [hcu']; exact ⟨hfu.1, hfu.2.1, hfu.2.2.1⟩
  have cv_ok : (adj x v a = true → cv ≠ 0) ∧ (adj x v b = true → cv ≠ 1) ∧
      (adj x v c = true → cv ≠ 2) := by
    by_cases hs : adj x u v = true ∧ fu = fv ∧ ¬ (altAvail x a b c u fu ≠ fu)
    · have hcv' : cv = altAvail x a b c v fv := ite_eq_left hs
      -- the alternative for v must exist, otherwise K4
      have halt : altAvail x a b c v fv ≠ fv := by
        by_contra hno
        have hu_sing := hau.2 (not_not.mp hs.2.2)
        have hv_sing := hav.2 hno
        -- fu = fv = k; both u and v are joined to the two triangle vertices not of colour k
        have hk : fu = fv := hs.2.1
        apply hK
        -- build K4 from u, v and the two triangle vertices not missed
        rcases hfu.2.2.2 with k0 | k1 | k2
        · -- missed colour 0: u, v joined to b and c; K4 = {u, v, b, c}
          have hub' : adj x u b = true := hu_sing.2.1 (by have h := k0; change fu = 0 at h; rw [h]; decide)
          have huc' : adj x u c = true := hu_sing.2.2 (by have h := k0; change fu = 0 at h; rw [h]; decide)
          have hvb' : adj x v b = true := hv_sing.2.1 (by have h := k0; change fu = 0 at h; have h' : fv = 0 := hk ▸ h; rw [h']; decide)
          have hvc' : adj x v c = true := hv_sing.2.2 (by have h := k0; change fu = 0 at h; have h' : fv = 0 := hk ▸ h; rw [h']; decide)
          refine ⟨u, v, b, c, huv, hub, huc, hvb, hvc, hbc,
            hs.1, hub', huc', hvb', hvc', ebc⟩
        · have hua' : adj x u a = true := hu_sing.1 (by have h := k1; change fu = 1 at h; rw [h]; decide)
          have huc' : adj x u c = true := hu_sing.2.2 (by have h := k1; change fu = 1 at h; rw [h]; decide)
          have hva' : adj x v a = true := hv_sing.1 (by have h := k1; change fu = 1 at h; have h' : fv = 1 := hk ▸ h; rw [h']; decide)
          have hvc' : adj x v c = true := hv_sing.2.2 (by have h := k1; change fu = 1 at h; have h' : fv = 1 := hk ▸ h; rw [h']; decide)
          refine ⟨u, v, a, c, huv, hua, huc, hva, hvc, hac,
            hs.1, hua', huc', hva', hvc', eac⟩
        · have hua' : adj x u a = true := hu_sing.1 (by have h := k2; change fu = 2 at h; rw [h]; decide)
          have hub' : adj x u b = true := hu_sing.2.1 (by have h := k2; change fu = 2 at h; rw [h]; decide)
          have hva' : adj x v a = true := hv_sing.1 (by have h := k2; change fu = 2 at h; have h' : fv = 2 := hk ▸ h; rw [h']; decide)
          have hvb' : adj x v b = true := hv_sing.2.1 (by have h := k2; change fu = 2 at h; have h' : fv = 2 := hk ▸ h; rw [h']; decide)
          refine ⟨u, v, a, b, huv, hua, hub, hva, hvb, hab,
            hs.1, hua', hub', hva', hvb', eab⟩
      have := (hav.1 halt).2
      rw [hcv']; exact this
    · have hcv' : cv = fv := ite_eq_right hs
      rw [hcv']; exact ⟨hfv.1, hfv.2.1, hfv.2.2.1⟩
  -- u and v get different colours when adjacent
  have huv_col : adj x u v = true → cu ≠ cv := by
    intro huv_adj
    by_cases hsame : fu = fv
    · by_cases halt : altAvail x a b c u fu ≠ fu
      · have hcu' : cu = altAvail x a b c u fu := ite_eq_left ⟨huv_adj, hsame, halt⟩
        have hcv' : cv = fv := by
          unfold cv; apply ite_eq_right; rintro ⟨-, -, hn⟩; exact hn halt
        rw [hcu', hcv', ← hsame]; exact halt
      · have hcu' : cu = fu := ite_eq_right (fun h => halt h.2.2)
        have hcv' : cv = altAvail x a b c v fv := ite_eq_left ⟨huv_adj, hsame, halt⟩
        -- alternative of v exists
        have haltv : altAvail x a b c v fv ≠ fv := by
          by_contra hno
          have hu_sing := hau.2 (not_not.mp halt)
          have hv_sing := hav.2 hno
          apply hK
          rcases hfu.2.2.2 with k0 | k1 | k2
          · have hub' : adj x u b = true := hu_sing.2.1 (by have h := k0; change fu = 0 at h; rw [h]; decide)
            have huc' : adj x u c = true := hu_sing.2.2 (by have h := k0; change fu = 0 at h; rw [h]; decide)
            have hvb' : adj x v b = true := hv_sing.2.1 (by have h := k0; change fu = 0 at h; have h' : fv = 0 := hsame ▸ h; rw [h']; decide)
            have hvc' : adj x v c = true := hv_sing.2.2 (by have h := k0; change fu = 0 at h; have h' : fv = 0 := hsame ▸ h; rw [h']; decide)
            refine ⟨u, v, b, c, huv, hub, huc, hvb, hvc, hbc,
              huv_adj, hub', huc', hvb', hvc', ebc⟩
          · have hua' : adj x u a = true := hu_sing.1 (by have h := k1; change fu = 1 at h; rw [h]; decide)
            have huc' : adj x u c = true := hu_sing.2.2 (by have h := k1; change fu = 1 at h; rw [h]; decide)
            have hva' : adj x v a = true := hv_sing.1 (by have h := k1; change fu = 1 at h; have h' : fv = 1 := hsame ▸ h; rw [h']; decide)
            have hvc' : adj x v c = true := hv_sing.2.2 (by have h := k1; change fu = 1 at h; have h' : fv = 1 := hsame ▸ h; rw [h']; decide)
            refine ⟨u, v, a, c, huv, hua, huc, hva, hvc, hac,
              huv_adj, hua', huc', hva', hvc', eac⟩
          · have hua' : adj x u a = true := hu_sing.1 (by have h := k2; change fu = 2 at h; rw [h]; decide)
            have hub' : adj x u b = true := hu_sing.2.1 (by have h := k2; change fu = 2 at h; rw [h]; decide)
            have hva' : adj x v a = true := hv_sing.1 (by have h := k2; change fu = 2 at h; have h' : fv = 2 := hsame ▸ h; rw [h']; decide)
            have hvb' : adj x v b = true := hv_sing.2.1 (by have h := k2; change fu = 2 at h; have h' : fv = 2 := hsame ▸ h; rw [h']; decide)
            refine ⟨u, v, a, b, huv, hua, hub, hva, hvb, hab,
              huv_adj, hua', hub', hva', hvb', eab⟩
        rw [hcu', hcv', hsame]; exact Ne.symm haltv
    · have hcu' : cu = fu := ite_eq_right (fun h => hsame h.2.1)
      have hcv' : cv = fv := ite_eq_right (fun h => hsame h.2.1)
      rw [hcu', hcv']; exact hsame
  rw [colorable_iff_adj]
  refine ⟨col, fun p q hpq => ?_⟩
  -- classify p and q
  have key : ∀ p q : V, adj x p q = true → col p ≠ col q := by
    intro p q hpq
    have hclass : ∀ w : V, (w = a ∧ col w = 0) ∨ (w = b ∧ col w = 1) ∨ (w = c ∧ col w = 2) ∨
        (w = u ∧ col w = cu) ∨ (w = v ∧ col w = cv) := by
      intro w
      rcases hcover w with h | h | h | h | h
      · exact Or.inl ⟨h, by rw [h]; exact hca⟩
      · exact Or.inr (Or.inl ⟨h, by rw [h]; exact hcb⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h, by rw [h]; exact hcc⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, by rw [h]; exact hcu⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h, by rw [h]; exact hcv⟩)))
    -- helper: an outside vertex's colour avoids the triangle colours it is joined to
    have out_vs_tri : ∀ w : V, ∀ cw : Fin 3,
        ((w = u ∧ cw = cu) ∨ (w = v ∧ cw = cv)) →
        ∀ t : V, ∀ ct : Fin 3, ((t = a ∧ ct = 0) ∨ (t = b ∧ ct = 1) ∨ (t = c ∧ ct = 2)) →
        adj x w t = true → cw ≠ ct := by
      rintro w cw (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) t ct (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) hadj
      · exact cu_ok.1 hadj
      · exact cu_ok.2.1 hadj
      · exact cu_ok.2.2 hadj
      · exact cv_ok.1 hadj
      · exact cv_ok.2.1 hadj
      · exact cv_ok.2.2 hadj
    rcases hclass p with ⟨rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩ <;>
    rcases hclass q with ⟨rfl, hq⟩ | ⟨rfl, hq⟩ | ⟨rfl, hq⟩ | ⟨rfl, hq⟩ | ⟨rfl, hq⟩
    · rw [adj_irrefl] at hpq; cases hpq
    · rw [hp, hq]; decide
    · rw [hp, hq]; decide
    · rw [hp, hq]; exact Ne.symm (out_vs_tri q cu (Or.inl ⟨rfl, rfl⟩) p 0 (Or.inl ⟨rfl, rfl⟩) (by rw [adj_symm]; exact hpq))
    · rw [hp, hq]; exact Ne.symm (out_vs_tri q cv (Or.inr ⟨rfl, rfl⟩) p 0 (Or.inl ⟨rfl, rfl⟩) (by rw [adj_symm]; exact hpq))
    · rw [hp, hq]; decide
    · rw [adj_irrefl] at hpq; cases hpq
    · rw [hp, hq]; decide
    · rw [hp, hq]; exact Ne.symm (out_vs_tri q cu (Or.inl ⟨rfl, rfl⟩) p 1 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (by rw [adj_symm]; exact hpq))
    · rw [hp, hq]; exact Ne.symm (out_vs_tri q cv (Or.inr ⟨rfl, rfl⟩) p 1 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (by rw [adj_symm]; exact hpq))
    · rw [hp, hq]; decide
    · rw [hp, hq]; decide
    · rw [adj_irrefl] at hpq; cases hpq
    · rw [hp, hq]; exact Ne.symm (out_vs_tri q cu (Or.inl ⟨rfl, rfl⟩) p 2 (Or.inr (Or.inr ⟨rfl, rfl⟩)) (by rw [adj_symm]; exact hpq))
    · rw [hp, hq]; exact Ne.symm (out_vs_tri q cv (Or.inr ⟨rfl, rfl⟩) p 2 (Or.inr (Or.inr ⟨rfl, rfl⟩)) (by rw [adj_symm]; exact hpq))
    · rw [hp, hq]; exact out_vs_tri p cu (Or.inl ⟨rfl, rfl⟩) q 0 (Or.inl ⟨rfl, rfl⟩) hpq
    · rw [hp, hq]; exact out_vs_tri p cu (Or.inl ⟨rfl, rfl⟩) q 1 (Or.inr (Or.inl ⟨rfl, rfl⟩)) hpq
    · rw [hp, hq]; exact out_vs_tri p cu (Or.inl ⟨rfl, rfl⟩) q 2 (Or.inr (Or.inr ⟨rfl, rfl⟩)) hpq
    · rw [adj_irrefl] at hpq; cases hpq
    · rw [hp, hq]; exact huv_col hpq
    · rw [hp, hq]; exact out_vs_tri p cv (Or.inr ⟨rfl, rfl⟩) q 0 (Or.inl ⟨rfl, rfl⟩) hpq
    · rw [hp, hq]; exact out_vs_tri p cv (Or.inr ⟨rfl, rfl⟩) q 1 (Or.inr (Or.inl ⟨rfl, rfl⟩)) hpq
    · rw [hp, hq]; exact out_vs_tri p cv (Or.inr ⟨rfl, rfl⟩) q 2 (Or.inr (Or.inr ⟨rfl, rfl⟩)) hpq
    · rw [hp, hq]; exact Ne.symm (huv_col (by rw [adj_symm]; exact hpq))
    · rw [adj_irrefl] at hpq; cases hpq
  exact key p q hpq


/-! ### Triangle-free case -/

def TriangleFree (x : E → Bool) : Prop :=
  ∀ a b c : V, a ≠ b → a ≠ c → b ≠ c →
    ¬ (adj x a b = true ∧ adj x a c = true ∧ adj x b c = true)

def deg (x : E → Bool) (v : V) : Nat :=
  ((Finset.univ : Finset V).filter fun w => adj x v w = true).card

theorem triangle_free_high_degree (x : E → Bool) (hTF : TriangleFree x)
    (v : V) (hv : 3 ≤ deg x v) : Is3ColorableEdges x := by
  have hind : ∀ p q : V, adj x v p = true → adj x v q = true → p ≠ q → adj x p q = false := by
    intro p q hvp hvq hpq
    by_contra h
    have h' : adj x p q = true := by simpa using h
    have hpv : p ≠ v := by rintro rfl; rw [adj_irrefl] at hvp; cases hvp
    have hqv : q ≠ v := by rintro rfl; rw [adj_irrefl] at hvq; cases hvq
    exact hTF v p q (Ne.symm hpv) (Ne.symm hqv) hpq ⟨hvp, hvq, h'⟩
  let col : V → Fin 3 := fun w => if w = v then 1 else if adj x v w = true then 0 else 2
  have hcount : ∀ p q : V, p ≠ v → q ≠ v → adj x v p = false → adj x v q = false → p = q := by
    intro p q hpv hqv hp hq
    by_contra hpq
    let N := (Finset.univ : Finset V).filter fun w => adj x v w = true
    have hvN : v ∉ N := by simp [N, adj_irrefl]
    have hpN : p ∉ N := by simp [N, hp]
    have hqN : q ∉ N := by simp [N, hq]
    have hdisj : Disjoint N {v, p, q} := by
      rw [Finset.disjoint_left]
      intro w hw hw2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw2
      rcases hw2 with rfl | rfl | rfl
      · exact hvN hw
      · exact hpN hw
      · exact hqN hw
    have hcard3 : ({v, p, q} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hpq]
      · simp [Ne.symm hpv, Ne.symm hqv]
    have hcard := Finset.card_union_of_disjoint hdisj
    have hle : (N ∪ {v, p, q}).card ≤ 5 := by
      calc (N ∪ ({v, p, q} : Finset V)).card ≤ (Finset.univ : Finset V).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = 5 := by simp
    have hN : N.card = deg x v := rfl
    omega
  have hcol_v : col v = 1 := by simp [col]
  have hcol_n : ∀ w, w ≠ v → adj x v w = true → col w = 0 := by
    intro w hw ha; simp [col, hw, ha]
  have hcol_o : ∀ w, w ≠ v → adj x v w = false → col w = 2 := by
    intro w hw ha; simp [col, hw, ha]
  rw [colorable_iff_adj]
  refine ⟨col, fun p q hpq => ?_⟩
  have hpq_ne : p ≠ q := by rintro rfl; rw [adj_irrefl] at hpq; cases hpq
  by_cases hpv : p = v
  · subst hpv
    rw [hcol_v, hcol_n q (fun h => hpq_ne h.symm) hpq]
    decide
  · by_cases hqv : q = v
    · subst hqv
      rw [hcol_v, hcol_n p hpv (by rw [adj_symm]; exact hpq)]
      decide
    · by_cases hnp : adj x v p = true
      · by_cases hnq : adj x v q = true
        · have := hind p q hnp hnq hpq_ne
          rw [this] at hpq; cases hpq
        · have hnq' : adj x v q = false := by simpa using hnq
          rw [hcol_n p hpv hnp, hcol_o q hqv hnq']
          decide
      · have hnp' : adj x v p = false := by simpa using hnp
        by_cases hnq : adj x v q = true
        · rw [hcol_o p hpv hnp', hcol_n q hqv hnq]
          decide
        · have hnq' : adj x v q = false := by simpa using hnq
          exact absurd (hcount p q hpv hqv hnp' hnq') hpq_ne



/-! ### Low degree: greedy colouring in vertex order -/

def usedBy (x : E → Bool) (g : V → Fin 3) (v : V) (k : Fin 3) : Bool :=
  decide (∃ u : V, u < v ∧ adj x v u = true ∧ g u = k)

def pick (x : E → Bool) (g : V → Fin 3) (v : V) : Fin 3 :=
  if usedBy x g v 0 = false then 0 else if usedBy x g v 1 = false then 1 else 2

def greedy (x : E → Bool) (v : V) : Fin 3 :=
  pick x (fun u => if u < v then greedy x u else 0) v
termination_by v.val
decreasing_by exact ‹u < v›

theorem greedy_eq (x : E → Bool) (v : V) : greedy x v = pick x (greedy x) v := by
  rw [greedy]
  unfold pick usedBy
  have key : ∀ k : Fin 3,
      decide (∃ u : V, u < v ∧ adj x v u = true ∧ (if u < v then greedy x u else 0) = k) =
      decide (∃ u : V, u < v ∧ adj x v u = true ∧ greedy x u = k) := by
    intro k
    congr 1
    apply propext
    constructor
    · rintro ⟨u, hu, ha, hg⟩; exact ⟨u, hu, ha, by rwa [ite_eq_left hu] at hg⟩
    · rintro ⟨u, hu, ha, hg⟩; exact ⟨u, hu, ha, by rwa [ite_eq_left hu]⟩
  rw [key 0, key 1]

theorem pick_ok (x : E → Bool) (g : V → Fin 3) (v : V)
    (h : ¬ (usedBy x g v 0 = true ∧ usedBy x g v 1 = true ∧ usedBy x g v 2 = true)) :
    usedBy x g v (pick x g v) = false := by
  unfold pick
  by_cases h0 : usedBy x g v 0 = false
  · rw [ite_eq_left h0]; exact h0
  · rw [ite_eq_right h0]
    by_cases h1 : usedBy x g v 1 = false
    · rw [ite_eq_left h1]; exact h1
    · rw [ite_eq_right h1]
      by_contra h2
      have h2' : usedBy x g v 2 = true := by simpa using h2
      exact h ⟨by simpa using h0, by simpa using h1, h2'⟩

theorem used_of (x : E → Bool) (g : V → Fin 3) (v u : V) (hu : u < v)
    (ha : adj x v u = true) : usedBy x g v (g u) = true := by
  unfold usedBy
  simp only [decide_eq_true_eq]
  exact ⟨u, hu, ha, rfl⟩

theorem low_degree_three_colorable (x : E → Bool) (hd : ∀ v : V, deg x v ≤ 2) :
    Is3ColorableEdges x := by
  rw [colorable_iff_adj]
  refine ⟨greedy x, fun p q hpq => ?_⟩
  have step : ∀ a b : V, a < b → adj x b a = true → greedy x b ≠ greedy x a := by
    intro a b hab ha
    have hnot : ¬ (usedBy x (greedy x) b 0 = true ∧ usedBy x (greedy x) b 1 = true ∧
        usedBy x (greedy x) b 2 = true) := by
      rintro ⟨u0, u1, u2⟩
      simp only [usedBy, decide_eq_true_eq] at u0 u1 u2
      obtain ⟨w0, hw0, ha0, hg0⟩ := u0
      obtain ⟨w1, hw1, ha1, hg1⟩ := u1
      obtain ⟨w2, hw2, ha2, hg2⟩ := u2
      have d01 : w0 ≠ w1 := by rintro rfl; rw [hg0] at hg1; exact absurd hg1 (by decide)
      have d02 : w0 ≠ w2 := by rintro rfl; rw [hg0] at hg2; exact absurd hg2 (by decide)
      have d12 : w1 ≠ w2 := by rintro rfl; rw [hg1] at hg2; exact absurd hg2 (by decide)
      have hsub : ({w0, w1, w2} : Finset V) ⊆ (Finset.univ : Finset V).filter (fun w => adj x b w = true) := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hw with rfl | rfl | rfl
        · exact ha0
        · exact ha1
        · exact ha2
      have hcard3 : ({w0, w1, w2} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [d12]
        · simp [d01, d02]
      have hc := Finset.card_le_card hsub
      have hdb := hd b
      unfold deg at hdb
      omega
    have hp := pick_ok x (greedy x) b hnot
    rw [← greedy_eq] at hp
    intro heq
    have hu := used_of x (greedy x) b a hab ha
    rw [← heq] at hu
    rw [hp] at hu
    cases hu
  rcases lt_trichotomy p q with h | h | h
  · exact Ne.symm (step p q h (by rw [adj_symm]; exact hpq))
  · subst h; rw [adj_irrefl] at hpq; cases hpq
  · exact step q p h hpq


/-! ### The equivalence -/

theorem k4free_three_colorable (x : E → Bool) (hK : ¬ HasK4 x) : Is3ColorableEdges x := by
  by_cases hTF : TriangleFree x
  · by_cases hd : ∀ v : V, deg x v ≤ 2
    · exact low_degree_three_colorable x hd
    · push Not at hd
      obtain ⟨v, hv⟩ := hd
      exact triangle_free_high_degree x hTF v (by omega)
  · unfold TriangleFree at hTF
    push Not at hTF
    obtain ⟨a, b, c, hab, hac, hbc, eab, eac, ebc⟩ := hTF
    exact triangle_case x hK a b c hab hac hbc eab eac ebc

/-- On five vertices, an edge set is 3-colourable exactly when it contains no K4. -/
theorem three_colorable_iff_not_hasK4 (x : E → Bool) : Is3ColorableEdges x ↔ ¬ HasK4 x :=
  ⟨colorable_not_hasK4 x, k4free_three_colorable x⟩

/-- Break test: the empty edge set is 3-colourable and K4-free. -/
theorem break_empty : Is3ColorableEdges (fun _ => false) ∧ ¬ HasK4 (fun _ => false) := by
  have h : Is3ColorableEdges (fun _ => false) := ⟨fun _ => 0, fun e he => by simp at he⟩
  exact ⟨h, colorable_not_hasK4 _ h⟩

/-- Break test: the K4 on vertices 0, 1, 2, 3 is not 3-colourable. -/
theorem break_k4_0123 : HasK4 (fun e => decide (e.1.1.val < 4 ∧ e.1.2.val < 4)) ∧
    ¬ Is3ColorableEdges (fun e => decide (e.1.1.val < 4 ∧ e.1.2.val < 4)) := by
  have hk : HasK4 (fun e => decide (e.1.1.val < 4 ∧ e.1.2.val < 4)) := by
    refine ⟨0, 1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      decide
  exact ⟨hk, fun h => colorable_not_hasK4 _ h hk⟩

end KBL.Fin5K4FreeEquiv
