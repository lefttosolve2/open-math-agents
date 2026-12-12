import OMAStatements.S_mse_1670380
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1670380.main := by
  refine ⟨fun h => ?_, fun y => ⟨2 * y, ?_⟩⟩
  · have h12 := @h 1 2 (by norm_num)
    omega
  · show (2 * y + 1) / 2 = y
    omega
