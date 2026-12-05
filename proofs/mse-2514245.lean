import OMAStatements.S_mse_2514245
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2514245.main := by
  intro t ht
  have h1 := Real.add_one_le_exp t
  have h2 := Real.add_one_le_exp (-t)
  have hE : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add]
    simp
  have hpos := Real.exp_pos (-t)
  constructor
  · rw [div_le_iff₀ (by linarith)]
    nlinarith
  · rw [le_div_iff₀ (by linarith)]
    nlinarith
