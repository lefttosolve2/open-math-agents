import OMAStatements.S_mo_198162

namespace OMA.Aux198162
open OMA.S_mo_198162 OMA.S_mo_198162.Tree Finset

theorem fits_iff_below : ∀ a b : Tree, fits a b = true ↔ below a b
  | leaf, b => by
      simp only [fits, true_iff]
      intro w
      cases w with
      | nil => simp [leavesAt, nodes]
      | cons x w => simp [leavesAt]
  | fork a b, leaf => by
      simp only [fits, Bool.false_eq_true, false_iff]
      intro h
      have := h []
      simp [leavesAt, nodes] at this
  | fork a b, fork c d => by
      simp only [fits, Bool.and_eq_true, fits_iff_below a c, fits_iff_below b d]
      constructor
      · rintro ⟨h1, h2⟩ w
        cases w with
        | nil =>
            have e1 := h1 []
            have e2 := h2 []
            simp only [leavesAt, nodes] at e1 e2 ⊢
            omega
        | cons x w =>
            cases x
            · simpa [leavesAt] using h1 w
            · simpa [leavesAt] using h2 w
      · intro h
        exact ⟨fun w => by simpa [leavesAt] using h (false :: w),
          fun w => by simpa [leavesAt] using h (true :: w)⟩

theorem belowL (l r : Tree) (hl : monotoneTree l) :
    below l (fork l r) ↔ (match (generalizing := false) l with | leaf => true | fork _ b => fits b r) = true := by
  cases l with
  | leaf => simp only [iff_true]; exact (fits_iff_below leaf _).1 rfl
  | fork a b =>
      simp only [fits_iff_below]
      obtain ⟨_, _, ha, _⟩ := hl
      constructor
      · intro h w; simpa [leavesAt] using h (true :: w)
      · intro hb w
        cases w with
        | nil => simp only [leavesAt, nodes]; omega
        | cons x w =>
            cases x
            · simpa [leavesAt] using ha w
            · simpa [leavesAt] using hb w

theorem belowR (l r : Tree) (hr : monotoneTree r) :
    below r (fork l r) ↔ (match (generalizing := false) r with | leaf => true | fork c _ => fits c l) = true := by
  cases r with
  | leaf => simp only [iff_true]; exact (fits_iff_below leaf _).1 rfl
  | fork c d =>
      simp only [fits_iff_below]
      obtain ⟨_, _, _, hd⟩ := hr
      constructor
      · intro h w; simpa [leavesAt] using h (false :: w)
      · intro hc w
        cases w with
        | nil => simp only [leavesAt, nodes]; omega
        | cons x w =>
            cases x
            · simpa [leavesAt] using hc w
            · simpa [leavesAt] using hd w

theorem mono_fork (l r : Tree) :
    monotoneTree (fork l r) ↔ monotoneTree l ∧ monotoneTree r ∧ compatible l r = true := by
  constructor
  · rintro ⟨hl, hr, h1, h2⟩
    refine ⟨hl, hr, ?_⟩
    unfold compatible
    rw [Bool.and_eq_true]
    exact ⟨(belowL l r hl).1 h1, (belowR l r hr).1 h2⟩
  · rintro ⟨hl, hr, hc⟩
    unfold compatible at hc
    rw [Bool.and_eq_true] at hc
    exact ⟨hl, hr, (belowL l r hl).2 hc.1, (belowR l r hr).2 hc.2⟩

theorem mem_level : ∀ (k : ℕ) (t : Tree), t ∈ level k ↔ nodes t = k ∧ monotoneTree t := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro t
    cases k with
    | zero =>
        rw [level]
        cases t with
        | leaf => simp [nodes, monotoneTree]
        | fork l r => simp [nodes]
    | succ k =>
        rw [level]
        simp only [mem_biUnion, mem_image, mem_filter, mem_product, mem_univ, true_and]
        constructor
        · rintro ⟨i, ⟨l, r⟩, ⟨⟨hl, hr⟩, hc⟩, rfl⟩
          have hi := i.isLt
          obtain ⟨nl, ml⟩ := (ih i.val (by omega) l).1 hl
          obtain ⟨nr, mr⟩ := (ih (k - i.val) (by omega) r).1 hr
          refine ⟨?_, (mono_fork l r).2 ⟨ml, mr, hc⟩⟩
          simp only [nodes]; omega
        · rintro ⟨hn, hm⟩
          cases t with
          | leaf => simp [nodes] at hn
          | fork l r =>
              simp only [nodes] at hn
              obtain ⟨ml, mr, hc⟩ := (mono_fork l r).1 hm
              refine ⟨⟨nodes l, by omega⟩, (l, r), ⟨⟨?_, ?_⟩, hc⟩, rfl⟩
              · exact (ih (nodes l) (by omega) l).2 ⟨rfl, ml⟩
              · exact (ih (k - nodes l) (by omega) r).2 ⟨by omega, mr⟩

end OMA.Aux198162

open OMA.S_mo_198162 OMA.Aux198162 in
theorem OMA.solution : type_of% @OMA.S_mo_198162.main := by
  intro n hn
  have h : ∀ t : Tree, (nodes t + 1 = n ∧ monotoneTree t) ↔ t ∈ level (n - 1) := by
    intro t
    rw [mem_level]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight h)]
  exact Nat.card_eq_fintype_card.trans (Fintype.card_coe _)
