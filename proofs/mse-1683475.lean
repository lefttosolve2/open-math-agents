import OMAStatements.S_mse_1683475
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1683475.main := by
  intro x h0 h1
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hc := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h1⟩
  nlinarith [Real.sin_sq_add_cos_sq x, mul_nonneg hs hc, add_nonneg hs hc]
