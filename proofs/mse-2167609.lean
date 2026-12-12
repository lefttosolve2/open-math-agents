import OMAStatements.S_mse_2167609
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2167609.main := by
  refine ⟨by norm_num, ?_⟩
  first | decide +kernel | (unfold Nat.ModEq; norm_num)
