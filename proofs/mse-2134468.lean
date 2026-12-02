import OMAStatements.S_mse_2134468
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2134468.main := by
  intro F K _ _ _ a h
  exact isAlgebraic_iff_isIntegral.2 ((isAlgebraic_iff_isIntegral.1 h).pow 2)
