import OMAStatements.S_mo_13701
import Mathlib

/-!
Nothing depends on the particular evaluation function. Monotonicity of `CanWin` under subsets,
then `searchWin` implies `CanWin` directly, and conversely a winning guess `g` can be replaced
by an attained value (the guess itself, the minimal value above it, or the maximal value), using
monotonicity. Finally `CanWin` holds whenever the budget is at least the cardinality (guess any
attained value: both halves lose that element).
-/

theorem OMA.solution : type_of% @OMA.S_mo_13701.main := by
  intro d q n s value
  have mono : ∀ n q (s t : Finset (Fin (d + 1) → ℤ)),
      OMA.S_mo_13701.CanWin value q s n → t ⊆ s → OMA.S_mo_13701.CanWin value q t n := by
    intro n
    induction n with
    | zero =>
      intro q s t h hts
      have h' : s = ∅ := h
      subst h'
      exact Finset.subset_empty.mp hts
    | succ n ih =>
      intro q s t h hts
      rcases h with h | ⟨g, h1, h2⟩
      · subst h
        exact Or.inl (Finset.subset_empty.mp hts)
      · exact Or.inr ⟨g, ih _ _ _ h1 (Finset.filter_subset_filter _ hts),
          ih _ _ _ h2 (Finset.filter_subset_filter _ hts)⟩
  have sw : ∀ n q (s : Finset (Fin (d + 1) → ℤ)),
      OMA.S_mo_13701.searchWin value q s n = true → OMA.S_mo_13701.CanWin value q s n := by
    intro n
    induction n with
    | zero =>
      intro q s h
      have h' : decide (s = ∅) = true := h
      exact (of_decide_eq_true h' : s = ∅)
    | succ n ih =>
      intro q s h
      by_cases hs : s = ∅
      · exact Or.inl hs
      · rw [OMA.S_mo_13701.searchWin, if_neg hs, List.any_eq_true] at h
        obtain ⟨g, -, hg⟩ := h
        simp only [Bool.and_eq_true] at hg
        exact Or.inr ⟨g, ih _ _ hg.1, ih _ _ hg.2⟩
  have cw : ∀ n q (s : Finset (Fin (d + 1) → ℤ)),
      OMA.S_mo_13701.CanWin value q s n → OMA.S_mo_13701.searchWin value q s n = true := by
    intro n
    induction n with
    | zero =>
      intro q s h
      have h' : s = ∅ := h
      exact decide_eq_true h'
    | succ n ih =>
      intro q s h
      by_cases hs : s = ∅
      · rw [OMA.S_mo_13701.searchWin, if_pos hs]
      rcases h with h | ⟨g, h1, h2⟩
      · exact absurd h hs
      rw [OMA.S_mo_13701.searchWin, if_neg hs, List.any_eq_true]
      suffices ∃ g' ∈ s.image (fun p => value p q),
          OMA.S_mo_13701.CanWin value (q + 1) (s.filter fun p => value p q < g') n ∧
          OMA.S_mo_13701.CanWin value (q + 1) (s.filter fun p => g' < value p q) n by
        obtain ⟨g', hg', c1, c2⟩ := this
        exact ⟨g', by rw [Finset.mem_sort]; exact hg', by simp only [ih _ _ c1, ih _ _ c2, Bool.and_self]⟩
      by_cases hg0 : ∃ p0 ∈ s, value p0 q = g
      · obtain ⟨p0, hp0, rfl⟩ := hg0
        exact ⟨_, Finset.mem_image_of_mem _ hp0, h1, h2⟩
      simp only [not_exists, not_and] at hg0
      have hp1 : ∃ p1 ∈ s,
          (s.filter fun p => value p q < value p1 q) ⊆ s.filter (fun p => value p q < g) ∧
          (s.filter fun p => value p1 q < value p q) ⊆ s.filter (fun p => g < value p q) := by
        by_cases hU : (s.filter fun p => g < value p q).Nonempty
        · obtain ⟨p1, hp1U, hmin⟩ := Finset.exists_min_image _ (fun p => value p q) hU
          have hp1s := (Finset.mem_filter.mp hp1U).1
          have hgp1 := (Finset.mem_filter.mp hp1U).2
          refine ⟨p1, hp1s, ?_, ?_⟩
          · intro p hp
            rw [Finset.mem_filter] at hp ⊢
            refine ⟨hp.1, ?_⟩
            rcases lt_trichotomy (value p q) g with h3 | h3 | h3
            · exact h3
            · exact absurd h3 (hg0 p hp.1)
            · exact absurd (hmin p (Finset.mem_filter.mpr ⟨hp.1, h3⟩)) (not_le.mpr hp.2)
          · intro p hp
            rw [Finset.mem_filter] at hp ⊢
            exact ⟨hp.1, lt_trans hgp1 hp.2⟩
        · obtain ⟨p0, hp0⟩ := Finset.nonempty_iff_ne_empty.mpr hs
          obtain ⟨p1, hp1s, hmax⟩ := Finset.exists_max_image s (fun p => value p q) ⟨p0, hp0⟩
          have hlt : ∀ p ∈ s, value p q < g := fun p hp => by
            rcases lt_trichotomy (value p q) g with h3 | h3 | h3
            · exact h3
            · exact absurd h3 (hg0 p hp)
            · exact (hU ⟨p, Finset.mem_filter.mpr ⟨hp, h3⟩⟩).elim
          refine ⟨p1, hp1s, ?_, ?_⟩
          · intro p hp
            rw [Finset.mem_filter] at hp ⊢
            exact ⟨hp.1, hlt p hp.1⟩
          · intro p hp
            rw [Finset.mem_filter] at hp
            exact absurd (hmax p hp.1) (not_le.mpr hp.2)
      obtain ⟨p1, hp1s, hsub1, hsub2⟩ := hp1
      exact ⟨value p1 q, Finset.mem_image_of_mem _ hp1s, mono _ _ _ _ h1 hsub1,
        mono _ _ _ _ h2 hsub2⟩
  have cd : ∀ n q (s : Finset (Fin (d + 1) → ℤ)),
      s.card ≤ n → OMA.S_mo_13701.CanWin value q s n := by
    intro n
    induction n with
    | zero =>
      intro q s h
      exact Finset.card_eq_zero.mp (Nat.le_zero.mp h)
    | succ n ih =>
      intro q s h
      by_cases hs : s = ∅
      · exact Or.inl hs
      obtain ⟨p0, hp0⟩ := Finset.nonempty_iff_ne_empty.mpr hs
      have hc : (s.erase p0).card ≤ n := by
        rw [Finset.card_erase_of_mem hp0]
        omega
      refine Or.inr ⟨value p0 q, ih _ _ (le_trans (Finset.card_le_card ?_) hc),
        ih _ _ (le_trans (Finset.card_le_card ?_) hc)⟩
      · intro p hp
        rw [Finset.mem_filter] at hp
        exact Finset.mem_erase.mpr ⟨fun e => by subst e; exact lt_irrefl _ hp.2, hp.1⟩
      · intro p hp
        rw [Finset.mem_filter] at hp
        exact Finset.mem_erase.mpr ⟨fun e => by subst e; exact lt_irrefl _ hp.2, hp.1⟩
  exact ⟨⟨sw n q s, cw n q s⟩, cw _ q s (cd _ q s le_rfl)⟩
