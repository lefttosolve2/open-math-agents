import OMAStatements.S_mse_346664
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_346664.main := by
  have h1 : Real.sin (4 * (Real.pi / 14)) = Real.cos (3 * (Real.pi / 14)) := by
    rw [show 4 * (Real.pi / 14) = Real.pi / 2 - 3 * (Real.pi / 14) by ring, Real.sin_pi_div_two_sub]
  rw [show 4 * (Real.pi / 14) = 2 * (2 * (Real.pi / 14)) by ring, Real.sin_two_mul, Real.sin_two_mul,
    Real.cos_two_mul, Real.cos_three_mul] at h1
  have hc : 0 < Real.cos (Real.pi / 14) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
  have hpy := Real.sin_sq_add_cos_sq (Real.pi / 14)
  generalize Real.sin (Real.pi / 14) = s at h1 hpy ⊢
  generalize Real.cos (Real.pi / 14) = c at h1 hpy hc
  have hcQ : c * (4 * s * (2 * c ^ 2 - 1) - 4 * c ^ 2 + 3) = 0 := by linear_combination h1
  have hQ : 4 * s * (2 * c ^ 2 - 1) - 4 * c ^ 2 + 3 = 0 := by
    rcases mul_eq_zero.1 hcQ with h | h
    · linarith
    · exact h
  have hP : 8 * s ^ 3 - 4 * s ^ 2 - 4 * s + 1 = 0 := by
    linear_combination -hQ + (8 * s - 4) * hpy
  linear_combination (-(s + 1 / 2)) * hP
