import OMAStatements.S_opg_circular_choosability_of_planar_graphs
import Mathlib

-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_opg_circular_choosability_of_planar_graphs.main := by
  constructor
  · intro p L hL
    obtain ⟨f, hf, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective L).mp (by
      intro s
      rcases s.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
      · simp
      · calc s.card ≤ 4 := by simpa using Finset.card_le_univ s
          _ ≤ (L v).card := hL v
          _ ≤ (s.biUnion L).card := Finset.card_le_card (Finset.subset_biUnion_of_mem L hv))
    exact ⟨f, hmem, hf⟩
  · rintro ⟨c, hc⟩
    have := Fintype.card_le_of_injective c hc
    simp at this
