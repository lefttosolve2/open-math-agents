import OMAStatements.S_mo_64058
import Mathlib

open Set

theorem OMA.solution : type_of% @OMA.S_mo_64058.main := by
  classical
  intro K V I _ _ _ _ B S k h
  have hex : ∀ i, ∃ T : Finset V, S i ⊆ T ∧ T ⊆ B i ∧ T.card = k i := by
    intro i
    let R := B i \ S i
    have hR : R.card = (B i).card - (S i).card := by
      dsimp [R]
      rw [Finset.card_sdiff]
      rw [Finset.inter_eq_left.mpr (h i).1]
    have hr : k i - (S i).card ≤ R.card := by
      rw [hR]
      have hks := (h i).2.1
      have hkb := (h i).2.2
      omega
    obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hr
    let T := S i ∪ U
    have hdis : Disjoint (S i) U := Finset.disjoint_left.mpr (by
      intro x hxS hxU
      exact (Finset.mem_sdiff.mp (hUsub hxU)).2 hxS)
    refine ⟨T, Finset.subset_union_left, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hxS | hxU
      · exact (h i).1 hxS
      · exact (Finset.mem_sdiff.mp (hUsub hxU)).1
    · rw [Finset.card_union_of_disjoint hdis, hUcard]
      have hks := (h i).2.1
      omega
  choose T hST hTB hcard using hex
  refine ⟨T, ?_, ?_⟩
  · intro i
    exact ⟨hST i, hTB i, hcard i⟩
  · apply Submodule.span_mono
    intro x hx
    simp only [Set.mem_iUnion] at hx ⊢
    obtain ⟨i, hi⟩ := hx
    exact ⟨i, hST i hi⟩
