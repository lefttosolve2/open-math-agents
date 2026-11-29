import OMAStatements.S_mse_2903100

open OMA.S_mse_2903100

theorem OMA.solution : type_of% @OMA.S_mse_2903100.main := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [selected, twins, gap] <;> decide +kernel