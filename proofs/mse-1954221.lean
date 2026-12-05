import OMAStatements.S_mse_1954221
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1954221.main := by
  intro n A B hA hB
  exact Submonoid.mul_mem _ hA hB
