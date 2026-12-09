import OMAStatements.S_mse_1683328
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1683328.main := by
  intro h t hh ht
  have h1 : Real.exp (-h * t) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have h2 : 1 - h * t ≤ Real.exp (-h * t) := by
    linarith [Real.add_one_le_exp (-h * t)]
  rw [abs_div, abs_of_pos hh, abs_of_nonpos (by linarith), div_le_iff₀ hh]
  linarith
