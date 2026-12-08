import OMAStatements.S_mse_780802
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_780802.main := by
  refine ⟨QuaternionGroup 2, inferInstance, by decide, ?_⟩
  intro a b
  rw [Subgroup.mem_center_iff]
  revert a b
  decide
