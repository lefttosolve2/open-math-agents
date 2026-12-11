import OMAStatements.S_mse_3803069
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3803069.main := by
  intro x y z hx hy hz
  have k : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → Real.sqrt (u * v) ≤ (u + v) / 2 := fun u v hu hv => by
    nlinarith [Real.sq_sqrt (mul_nonneg hu hv), Real.sqrt_nonneg (u * v), sq_nonneg (u - v)]
  have h1 := k y z hy.le hz.le
  have h2 := k x z hx.le hz.le
  have h3 := k x y hx.le hy.le
  nlinarith [mul_le_mul_of_nonneg_left h1 hx.le, mul_le_mul_of_nonneg_left h2 hy.le, mul_le_mul_of_nonneg_left h3 hz.le]
