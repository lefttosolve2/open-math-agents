import OMAStatements.S_mse_1579571
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1579571.main := by
  rintro α a ⟨p, q, r, s, t, u, h⟩
  have h00 := h 0 0
  have h10 := h 1 0
  have hm0 := h (-1) 0
  have h01 := h 0 1
  have h0m := h 0 (-1)
  have h11 := h 1 1
  have hru : r * u = 1 := by linear_combination -h00
  have hps : p * s = 3 := by linear_combination (-1 / 2) * h10 + (-1 / 2) * hm0 + h00
  have h2a : p * u + r * s = 2 * a := by linear_combination (-1 / 2) * h10 + (1 / 2) * hm0
  have hqt : q * t = 2 := by linear_combination (-1 / 2) * h01 + (-1 / 2) * h0m + h00
  have h4 : q * u + r * t = -4 := by linear_combination (-1 / 2) * h01 + (1 / 2) * h0m
  have h2α : p * t + q * s = 2 * α := by linear_combination -h11 - hps - hqt - hru - h2a - h4
  have hα : α = (p * t + q * s) / 2 := by linarith
  have ha : a = (p * u + r * s) / 2 := by linarith
  subst hα ha
  linear_combination (-2) * hps + (p * s - ((p * u + r * s) / 2) ^ 2) * hqt + (p * s * (q * t) - ((p * t + q * s) / 2) ^ 2) * hru + ((2 * ((p * t + q * s) / 2) * ((p * u + r * s) / 2) + p * s * (2 - (q * u + r * t) / 2)) / 2) * h4
