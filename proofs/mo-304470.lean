import OMAStatements.S_mo_304470
import Mathlib

open OMA.S_mo_304470

theorem OMA.solution : type_of% @OMA.S_mo_304470.main := by
  intro X _ hinf hinc hT2
  have key : ∀ U : Set X, @IsOpen X (orderTop X) U → U = ∅ ∨ Uᶜ.Finite := by
    intro U hU
    change TopologicalSpace.GenerateOpen _ U at hU
    induction hU with
    | basic s hs =>
      right
      rcases hs with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · apply (Set.finite_singleton x).subset
        intro y hy
        simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_not] at hy
        by_contra hne
        exact hinc x y (fun h => hne (h ▸ rfl)) hy
      · apply (Set.finite_singleton x).subset
        intro y hy
        simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_not] at hy
        by_contra hne
        exact hinc y x hne hy
    | univ =>
      right
      simp
    | inter s u _ _ ihs ihu =>
      rcases ihs with hs | hs
      · left
        rw [hs, Set.empty_inter]
      rcases ihu with hu | hu
      · left
        rw [hu, Set.inter_empty]
      right
      rw [Set.compl_inter]
      exact hs.union hu
    | sUnion S _ ih =>
      by_cases h : ∃ s ∈ S, s ≠ ∅
      · obtain ⟨s, hs, hne⟩ := h
        right
        rcases ih s hs with h0 | hfin
        · exact absurd h0 hne
        · apply hfin.subset
          exact Set.compl_subset_compl.mpr (Set.subset_sUnion_of_mem hs)
      · left
        push_neg at h
        rw [Set.sUnion_eq_empty]
        exact h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨u, v, hu, hv, hxu, hyv, hdisj⟩ := @t2_separation X (orderTop X) hT2 x y hxy
  have hu' : uᶜ.Finite := by
    rcases key u hu with h0 | h
    · rw [h0] at hxu
      exact absurd hxu (Set.notMem_empty x)
    · exact h
  have hv' : vᶜ.Finite := by
    rcases key v hv with h0 | h
    · rw [h0] at hyv
      exact absurd hyv (Set.notMem_empty y)
    · exact h
  have huniv : (Set.univ : Set X).Finite := by
    apply (hu'.union hv').subset
    intro z _
    by_contra hz
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hz
    exact Set.disjoint_left.mp hdisj hz.1 hz.2
  exact Set.infinite_univ huniv
