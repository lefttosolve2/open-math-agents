import OMAStatements.S_mse_2291656
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2291656.main := by
  intro x hx
  have hp : 0 < x ^ 2 := by positivity
  have h1 := Real.add_one_lt_exp (show x ^ 2 ≠ 0 from hp.ne')
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_lt_one_div_of_lt hp (by linarith)
