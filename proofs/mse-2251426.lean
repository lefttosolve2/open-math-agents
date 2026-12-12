import OMAStatements.S_mse_2251426
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2251426.main := by
  intro a b c d hb hd hbd h
  refine ⟨?_, h⟩
  rw [div_eq_div_iff hbd hb]
  rw [div_eq_div_iff hb hd] at h
  linear_combination (-1 : ℝ) * h
