import OMAStatements.S_mse_2017063
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2017063.main := by
  intro x y z hx hy hz h
  have ha := Real.sqrt_pos.2 hx
  have hb := Real.sqrt_pos.2 hy
  have hc := Real.sqrt_pos.2 hz
  have ex := Real.sq_sqrt hx.le
  have ey := Real.sq_sqrt hy.le
  have ez := Real.sq_sqrt hz.le
  rw [Real.sqrt_mul (by positivity) z, Real.sqrt_mul hx.le y]
  rw [← ex, ← ey, ← ez] at h
  generalize Real.sqrt x = a at *
  generalize Real.sqrt y = b at *
  generalize Real.sqrt z = c at *
  have hp : 0 < a * b * c := by positivity
  have key : a * b * c * (a + b + c) ≤ (a * b * c) ^ 2 := by
    nlinarith [sq_nonneg (a * b - b * c), sq_nonneg (b * c - c * a), sq_nonneg (c * a - a * b)]
  nlinarith
