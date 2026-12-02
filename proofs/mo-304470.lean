import OMAStatements.S_mo_304470
import Mathlib

namespace MO304470
open OMA.S_mo_304470

theorem final : ∀ (X : Type) [PartialOrder X], Infinite X → (∀ x y : X, x ≠ y → ¬ x ≤ y) →
    ¬ @T2Space X (orderTop X) := by
  intro X _ hinf hanti hT2
  have key : ∀ U : Set X, (orderTop X).IsOpen U → U = ∅ ∨ Uᶜ.Finite := by
    intro U hU
    induction hU with
    | basic s hs =>
      right
      rcases hs with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · apply (Set.finite_singleton x).subset
        intro y hy
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hy
        by_contra hne
        exact hanti x y (fun h => hne h.symm) hy
      · apply (Set.finite_singleton x).subset
        intro y hy
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hy
        by_contra hne
        exact hanti y x hne hy
    | univ => right; simp
    | inter s t _ _ hs ht =>
      rcases hs with hs | hs
      · left; rw [hs, Set.empty_inter]
      rcases ht with ht | ht
      · left; rw [ht, Set.inter_empty]
      right; rw [Set.compl_inter]; exact hs.union ht
    | sUnion S _ hS =>
      by_cases h : ∃ s ∈ S, s ≠ ∅
      · obtain ⟨s, hs, hne⟩ := h
        right
        rcases hS s hs with h' | h'
        · exact absurd h' hne
        · exact h'.subset (Set.compl_subset_compl.2 (Set.subset_sUnion_of_mem hs))
      · left
        push Not at h
        exact Set.sUnion_eq_empty.2 h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := @t2_separation X (orderTop X) hT2 x y hxy
  rcases key U hU with h1 | h1
  · rw [h1] at hxU; exact hxU
  rcases key V hV with h2 | h2
  · rw [h2] at hyV; exact hyV
  have hsub : U ⊆ Vᶜ := fun z hz hzV => Set.disjoint_left.1 hUV hz hzV
  have : (Set.univ : Set X).Finite := by
    have := (h2.subset hsub).union h1
    rwa [Set.union_compl_self] at this
  exact Set.infinite_univ this

end MO304470

theorem OMA.solution : type_of% @OMA.S_mo_304470.main := MO304470.final
