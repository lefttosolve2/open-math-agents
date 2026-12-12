import OMAStatements.S_mse_1419019
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1419019.main := by
  constructor
  · refine ⟨2 * Real.pi / 3, -(2 * Real.pi / 3), ?_⟩
    have h1 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      have e : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [e, Real.cos_pi_sub, Real.cos_pi_div_three]
      norm_num
    have h2 : Real.cos (2 * Real.pi / 3 - -(2 * Real.pi / 3)) = -1 / 2 := by
      have e : 2 * Real.pi / 3 - -(2 * Real.pi / 3) = Real.pi / 3 + Real.pi := by ring
      rw [e, Real.cos_add_pi, Real.cos_pi_div_three]
      norm_num
    rw [h2, Real.cos_neg, h1]
    norm_num
  · rintro z ⟨x, y, rfl⟩
    rw [Real.cos_sub]
    nlinarith [sq_nonneg (1 + Real.cos x + Real.cos y), sq_nonneg (Real.sin x + Real.sin y), Real.sin_sq_add_cos_sq x, Real.sin_sq_add_cos_sq y]
