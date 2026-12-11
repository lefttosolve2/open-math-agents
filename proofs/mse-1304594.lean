import OMAStatements.S_mse_1304594
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1304594.main := by
  intro θ h0 h1
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
  nlinarith [Real.sin_sq_add_cos_sq θ, mul_pos hs hc]
