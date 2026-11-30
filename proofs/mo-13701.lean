import OMAStatements.S_mo_13701

open OMA.S_mo_13701

private theorem win_subset {α : Type} [DecidableEq α] (v : α → ℕ → ℤ)
    (n q : ℕ) {s t : Finset α} (hst : s ⊆ t) (ht : CanWin v q t n) : CanWin v q s n := by
  induction n generalizing q s t with
  | zero =>
    exact Finset.subset_empty.mp (by simpa [CanWin] using hst.trans (show t ⊆ ∅ from
      Finset.subset_empty.mpr ht))
  | succ n ih =>
    rcases ht with ht | ⟨g, h₁, h₂⟩
    · exact Or.inl (Finset.subset_empty.mp (ht ▸ hst))
    · exact Or.inr ⟨g, ih _ (Finset.filter_subset_filter _ hst) h₁,
        ih _ (Finset.filter_subset_filter _ hst) h₂⟩

private theorem round_guess (t : Finset ℤ) (ht : t.Nonempty) (g : ℤ) :
    ∃ g' ∈ t, ∀ x ∈ t, (x < g' → x < g) ∧ (g' < x → g < x) := by
  let upper := t.filter (g ≤ ·)
  by_cases h : upper.Nonempty
  · let g' := upper.min' h
    have hg' := Finset.mem_filter.mp (upper.min'_mem h)
    refine ⟨g', hg'.1, ?_⟩
    intro x hx
    refine ⟨fun hl => ?_, fun hr => hg'.2.trans_lt hr⟩
    by_contra! hg
    exact (not_lt_of_ge (upper.min'_le x (Finset.mem_filter.mpr ⟨hx, hg⟩))) hl
  · let g' := t.max' ht
    refine ⟨g', t.max'_mem ht, ?_⟩
    intro x hx
    have hlt : x < g := by
      by_contra! hge
      exact h ⟨x, Finset.mem_filter.mpr ⟨hx, hge⟩⟩
    exact ⟨fun _ => hlt, fun hg => ((not_lt_of_ge (t.le_max' x hx)) hg).elim⟩

private theorem search_correct {α : Type} [DecidableEq α] (v : α → ℕ → ℤ)
    (n q : ℕ) (t : Finset α) : searchWin v q t n = true ↔ CanWin v q t n := by
  induction n generalizing q t with
  | zero => simp [searchWin, CanWin]
  | succ n ih =>
    by_cases he : t = ∅
    · simp [searchWin, CanWin, he]
    simp only [searchWin, CanWin, he, if_false, false_or, List.any_eq_true,
      Finset.mem_sort, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨g, _, h₁, h₂⟩
      exact ⟨g, h₁, h₂⟩
    · rintro ⟨g, h₁, h₂⟩
      have hn := Finset.nonempty_iff_ne_empty.mpr he
      obtain ⟨g', hg', hh⟩ := round_guess (t.image (fun p => v p q)) (hn.image _) g
      refine ⟨g', hg', win_subset v n _ ?_ h₁, win_subset v n _ ?_ h₂⟩
      · intro p hp
        obtain ⟨hp, hl⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨hp, (hh _ (Finset.mem_image_of_mem _ hp)).1 hl⟩
      · intro p hp
        obtain ⟨hp, hr⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨hp, (hh _ (Finset.mem_image_of_mem _ hp)).2 hr⟩

private theorem card_guesses {α : Type} [DecidableEq α] (v : α → ℕ → ℤ)
    (n q : ℕ) (s : Finset α) (hcard : s.card ≤ n) : CanWin v q s n := by
  induction n generalizing q s with
  | zero => exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
  | succ n ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨p, hp⟩ := hs
      refine Or.inr ⟨v p q, ih _ _ ?_, ih _ _ ?_⟩
      all_goals
        apply Nat.le_of_lt_succ
        apply lt_of_lt_of_le _ hcard
        apply Finset.card_lt_card
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
        have hh : p ∈ _ := h.symm ▸ hp
        simpa using (Finset.mem_filter.mp hh).2
    · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hs)

theorem OMA.solution : type_of% @OMA.S_mo_13701.main := by
  intro d q n s v
  exact ⟨search_correct v n q s, (search_correct v s.card q s).2 (card_guesses v _ _ _ le_rfl)⟩
