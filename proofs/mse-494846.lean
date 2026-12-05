import OMAStatements.S_mse_494846
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_494846.main := by
  intro x y hx hy h
  have h1 : 0 < 1 + Real.sqrt x := by positivity
  have h2 : 0 < 1 + Real.sqrt y := by positivity
  rw [div_eq_div_iff h1.ne' h2.ne'] at h
  have h3 : Real.sqrt x = Real.sqrt y := by nlinarith
  rwa [Real.sqrt_inj hx.le hy.le] at h3
