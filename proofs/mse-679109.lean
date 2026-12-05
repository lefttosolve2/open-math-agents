import OMAStatements.S_mse_679109
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_679109.main := by
  intro B a _ hlub n hn
  have hn' : (0 : ℝ) < 1 / (n : ℝ) := one_div_pos.mpr (by exact_mod_cast hn)
  constructor
  · intro x hx
    linarith [hlub.1 hx]
  · intro h
    have h2 := hlub.2 h
    linarith
