import OMAStatements.S_mo_176435
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_176435.main := by
  refine ⟨fun t => t, fun _ => 1, fun t => ⟨hasDerivAt_id t, hasDerivAt_const t 1⟩, rfl, rfl, ?_⟩
  norm_num
