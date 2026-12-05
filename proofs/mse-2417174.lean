import OMAStatements.S_mse_2417174
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2417174.main := by
  refine ⟨fun n ⟨m, hm⟩ => ⟨m - 2, by omega⟩, fun n ⟨m, hm⟩ => ⟨m - 3, by omega⟩⟩
