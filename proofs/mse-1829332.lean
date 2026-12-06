import OMAStatements.S_mse_1829332
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1829332.main := by
  intro V _ _ _ f hf
  have h1 : f * f = -1 := LinearMap.ext fun v => by simp [hf]
  have h2 : LinearMap.det f * LinearMap.det f = (-1) ^ Module.finrank ℝ V := by
    rw [← map_mul, h1, ← neg_one_smul ℝ (1 : V →ₗ[ℝ] V), LinearMap.det_smul, map_one, mul_one]
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  rw [hodd.neg_one_pow] at h2
  nlinarith [mul_self_nonneg (LinearMap.det f)]
