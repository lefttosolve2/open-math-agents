import OMAStatements.S_mse_498532
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_498532.main := by
  intro x hx
  have hc := Real.cos_arctan x
  have hs := Real.sin_arctan x
  have hθ0 : 0 < Real.arctan x := Real.arctan_pos.mpr hx
  have hθ1 : Real.arctan x < Real.pi / 2 := Real.arctan_lt_pi_div_two x
  have hq : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hq0 : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have e : Real.sin (2 * Real.arctan x) / 2 = x / (1 + x ^ 2) := by
    rw [Real.sin_two_mul, hs, hc]
    generalize Real.sqrt (1 + x ^ 2) = s at hq hq0 ⊢
    rw [← hq]
    ring
  constructor
  · have := Real.sin_lt (by linarith : 0 < 2 * Real.arctan x)
    linarith
  · have := Real.lt_tan hθ0 hθ1
    rwa [Real.tan_arctan] at this
