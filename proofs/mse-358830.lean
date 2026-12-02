import OMAStatements.S_mse_358830
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_358830.main := by
  intro x
  exact Real.tendsto_one_add_div_pow_exp x
