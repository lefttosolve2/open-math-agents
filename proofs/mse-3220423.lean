import OMAStatements.S_mse_3220423
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3220423.main := by
  intro S
  rw [Set.finite_iff_bddAbove, bddAbove_def]
