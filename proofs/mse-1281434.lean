import OMAStatements.S_mse_1281434
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1281434.main := by
  refine ⟨GaloisField 2 4, inferInstance, ?_⟩
  have h := GaloisField.card 2 4 (by norm_num)
  rw [h]
  norm_num
