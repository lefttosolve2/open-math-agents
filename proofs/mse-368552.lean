import OMAStatements.S_mse_368552
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_368552.main := by
  intro n hn
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  exact Real.sin_lt (by positivity)
