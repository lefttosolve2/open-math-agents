import OMAStatements.S_mo_13701
import Mathlib

open OMA.S_mo_13701 in
theorem OMA.mo13701_mono {α : Type} [DecidableEq α] (value : α → ℕ → ℤ) :
    ∀ n q (s t : Finset α), t ⊆ s → CanWin value q s n → CanWin value q t n := by
  intro n
  induction n with
  | zero =>
    intro q s t hts h
    simp only [CanWin] at h ⊢
    subst h
    exact Finset.subset_empty.mp hts
  | succ n ih =>
    intro q s t hts h
    simp only [CanWin] at h ⊢
    rcases h with h | ⟨g, h1, h2⟩
    · left; subst h; exact Finset.subset_empty.mp hts
    · right
      exact ⟨g, ih _ _ _ (Finset.filter_subset_filter _ hts) h1,
        ih _ _ _ (Finset.filter_subset_filter _ hts) h2⟩

open OMA.S_mo_13701 in
theorem OMA.mo13701_card {α : Type} [DecidableEq α] (value : α → ℕ → ℤ) :
    ∀ m q (t : Finset α), t.card ≤ m → CanWin value q t m := by
  intro m
  induction m with
  | zero =>
    intro q t ht
    simp only [CanWin]
    exact Finset.card_eq_zero.mp (by omega)
  | succ m ih =>
    intro q t ht
    simp only [CanWin]
    by_cases h0 : t = ∅
    · left; exact h0
    · right
      obtain ⟨p0, hp0⟩ := Finset.nonempty_iff_ne_empty.mpr h0
      refine ⟨value p0 q, ih _ _ ?_, ih _ _ ?_⟩
      · have : (t.filter fun p => value p q < value p0 q).card < t.card :=
          Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨p0, hp0, lt_irrefl _⟩)
        omega
      · have : (t.filter fun p => value p0 q < value p q).card < t.card :=
          Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨p0, hp0, lt_irrefl _⟩)
        omega

open OMA.S_mo_13701 in
theorem OMA.mo13701_iff {α : Type} [DecidableEq α] (value : α → ℕ → ℤ) :
    ∀ n q (s : Finset α), searchWin value q s n = true ↔ CanWin value q s n := by
  intro n
  induction n with
  | zero => intro q s; simp [searchWin, CanWin]
  | succ n ih =>
    intro q s
    simp only [searchWin, CanWin]
    by_cases hs : s = ∅
    · simp [hs]
    rw [if_neg hs]
    simp only [hs, false_or, List.any_eq_true, Bool.and_eq_true, ih, Finset.mem_sort,
      Finset.mem_image]
    constructor
    · rintro ⟨g, _, h1, h2⟩
      exact ⟨g, h1, h2⟩
    · rintro ⟨g, h1, h2⟩
      by_cases hg : ∃ p ∈ s, value p q = g
      · obtain ⟨p, hp, rfl⟩ := hg
        exact ⟨value p q, ⟨p, hp, rfl⟩, h1, h2⟩
      · push Not at hg
        by_cases hL : (s.filter fun p => value p q < g).Nonempty
        · obtain ⟨p', hp'L, hp'eq⟩ := Finset.mem_image.mp
            (((s.filter fun p => value p q < g).image fun p => value p q).max'_mem
              (hL.image _))
          set g' := ((s.filter fun p => value p q < g).image fun p => value p q).max'
            (hL.image _) with hg'
          have hp's := (Finset.mem_filter.mp hp'L).1
          have hlt : g' < g := by rw [← hp'eq]; exact (Finset.mem_filter.mp hp'L).2
          refine ⟨g', ⟨p', hp's, hp'eq⟩, OMA.mo13701_mono value _ _ _ _ ?_ h1,
            OMA.mo13701_mono value _ _ _ _ ?_ h2⟩
          · intro p hp
            rw [Finset.mem_filter] at hp ⊢
            exact ⟨hp.1, lt_trans hp.2 hlt⟩
          · intro p hp
            rw [Finset.mem_filter] at hp ⊢
            refine ⟨hp.1, ?_⟩
            rcases lt_trichotomy (value p q) g with h | h | h
            · have hpL : p ∈ s.filter (fun p => value p q < g) := Finset.mem_filter.mpr ⟨hp.1, h⟩
              have : value p q ≤ g' := by
                rw [hg']
                exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun p => value p q) hpL)
              linarith [hp.2]
            · exact absurd h (hg p hp.1)
            · exact h
        · have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
          obtain ⟨p', hp's, hp'eq⟩ := Finset.mem_image.mp
            ((s.image fun p => value p q).min'_mem (hne.image _))
          set g' := (s.image fun p => value p q).min' (hne.image _) with hg'
          have hall : ∀ p ∈ s, g < value p q := by
            intro p hp
            rcases lt_trichotomy (value p q) g with h | h | h
            · exact absurd ⟨p, Finset.mem_filter.mpr ⟨hp, h⟩⟩ hL
            · exact absurd h (hg p hp)
            · exact h
          refine ⟨g', ⟨p', hp's, hp'eq⟩, OMA.mo13701_mono value _ _ _ _ ?_ h1,
            OMA.mo13701_mono value _ _ _ _ ?_ h2⟩
          · intro p hp
            rw [Finset.mem_filter] at hp
            have : g' ≤ value p q := by
              rw [hg']
              exact Finset.min'_le _ _ (Finset.mem_image_of_mem (fun p => value p q) hp.1)
            linarith [hp.2]
          · intro p hp
            rw [Finset.mem_filter] at hp ⊢
            exact ⟨hp.1, hall p hp.1⟩

theorem OMA.solution : type_of% @OMA.S_mo_13701.main := by
  intro d q n s value
  exact ⟨OMA.mo13701_iff value n q s,
    (OMA.mo13701_iff value _ q s).mpr (OMA.mo13701_card value _ q s le_rfl)⟩
