import OMAStatements.S_mse_1370329
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1370329.main := by
  have hpi := Real.pi_pos
  have hc : 0 < Real.cos (2 * Real.pi / 9) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rw [Real.tan_eq_sin_div_cos, div_add' _ _ _ hc.ne', div_eq_iff hc.ne']
  have e1 : Real.sin (2 * Real.pi / 9 + Real.pi / 3)
      = Real.sin (2 * Real.pi / 9) * (1 / 2) + Real.cos (2 * Real.pi / 9) * (Real.sqrt 3 / 2) := by
    rw [Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
  have e2 : Real.sin (2 * Real.pi / 9 + Real.pi / 3)
      = 2 * Real.sin (2 * Real.pi / 9) * Real.cos (2 * Real.pi / 9) := by
    rw [show 2 * Real.pi / 9 + Real.pi / 3 = Real.pi - 2 * (2 * Real.pi / 9) by ring,
      Real.sin_pi_sub, Real.sin_two_mul]
  linear_combination 2 * e2 - 2 * e1
