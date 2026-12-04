import OMAStatements.S_mse_1318579
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1318579.main := by
  refine ⟨fun r => ⟨(r, 0), by simp⟩, fun p => ⟨p.1 - p.2, rfl, fun r hr => hr.symm⟩⟩
