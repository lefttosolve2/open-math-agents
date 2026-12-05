import OMAStatements.S_mse_1668838
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1668838.main := by
  intro f h
  have h0 := h 0
  have h1 := h 1
  have h3 := h 3
  have h9 := h 9
  rw [mul_zero] at h0
  rw [mul_one] at h1
  norm_num at h3 h9
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
