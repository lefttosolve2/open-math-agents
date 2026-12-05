import OMAStatements.S_mse_125436
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_125436.main := by
  intro n A
  exact ⟨A.charpoly, A.charpoly_monic.ne_zero, Matrix.aeval_self_charpoly A⟩
