import OMAStatements.S_mo_302598

open OMA.S_mo_302598

theorem OMA.solution : type_of% @OMA.S_mo_302598.main := by
  unfold degree common triangleCount adjacent
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel