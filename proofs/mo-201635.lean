import OMAStatements.S_mo_201635

theorem OMA.solution : type_of% @OMA.S_mo_201635.main := by
  intro n
  refine ⟨(Finset.range n).image (fun k => 2 * k + 1), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  · simp
  · grind
