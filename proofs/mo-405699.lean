import OMAStatements.S_mo_405699
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_405699.main := by
  intro x
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x
