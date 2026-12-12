import OMAReductions.R_opg_friendly_partitions_R3

/-!
# A strict size profile from the absence of two disjoint deletion minima

Credit: @tyagishubham177

If S itself cannot descend by deletion, minimize the objective among
subsets of the complement with size at least that of S. A minimizer
must admit an improving deletion, which forces its size to be exact.
-/

open Finset

theorem OMA.solution : OMA.R_opg_friendly_partitions_R3.H1 := by
  intro n f symmF forbid S pos size
  by_cases better : ∃ x ∈ S, f (S.erase x) < f S
  · obtain ⟨x, hx, hx'⟩ := better
    exact ⟨S.erase x, card_erase_add_one hx, hx'⟩
  have stable : ∀ x ∈ S, f S ≤ f (S.erase x) := by
    intro x hx
    exact le_of_not_gt (fun h => better ⟨x, hx, h⟩)
  let pool := (Sᶜ : Finset (Fin n)).powerset.filter fun U => S.card ≤ U.card
  have top : Sᶜ ∈ pool := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (by intro x hx; exact hx), ?_⟩
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨U, hu, best⟩ := exists_min_image pool f ⟨_, top⟩
  obtain ⟨inside, large⟩ := mem_filter.mp hu
  have incl : U ⊆ Sᶜ := mem_powerset.mp inside
  have disj : Disjoint S U := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    exact (mem_compl.mp (incl hy)) hx
  have upos : U.Nonempty := card_pos.mp (lt_of_lt_of_le pos.card_pos large)
  have improve : ∃ x ∈ U, f (U.erase x) < f U := by
    by_contra h
    apply forbid
    refine ⟨S, U, pos, upos, disj, stable, ?_⟩
    intro x hx
    exact le_of_not_gt (fun hh => h ⟨x, hx, hh⟩)
  obtain ⟨x, hx, less⟩ := improve
  have small : (U.erase x).card < S.card := by
    by_contra! h
    have inPool : U.erase x ∈ pool :=
      mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset x U).trans incl), h⟩
    exact (not_lt_of_ge (best _ inPool)) less
  have drop := card_erase_add_one hx
  have cmp := best _ top
  rw [symmF S] at cmp
  exact ⟨U.erase x, by omega, lt_of_lt_of_le less cmp⟩
