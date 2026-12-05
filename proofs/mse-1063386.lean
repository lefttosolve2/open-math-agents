import OMAStatements.S_mse_1063386
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1063386.main := by
  intro h
  have h1 := h (Real.pi / 2)
  have h2 : Real.cos (5 * (Real.pi / 2)) = 0 := by
    rw [show 5 * (Real.pi / 2) = Real.pi / 2 + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi_div_two]
  rw [h2, Real.cos_pi_div_two, Real.sin_pi_div_two] at h1
  norm_num at h1
