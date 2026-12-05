import OMAStatements.S_mse_1150264
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1150264.main := by
  refine ⟨?_, ?_⟩
  · first | decide +kernel | (unfold Nat.ModEq; norm_num)
  · first | decide +kernel | (unfold Nat.ModEq; norm_num)
