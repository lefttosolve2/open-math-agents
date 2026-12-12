import OMAStatements.S_mse_3739394
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3739394.main := by
  intro r θ
  have h3 : |Real.cos θ ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ)
  have h5 : |Real.cos θ ^ 5| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ)
  obtain ⟨a3, b3⟩ := abs_le.1 h3
  obtain ⟨a5, b5⟩ := abs_le.1 h5
  have hr := sq_nonneg r
  constructor <;> nlinarith [mul_nonneg hr (by linarith : (0:ℝ) ≤ 1 - Real.cos θ ^ 5), mul_nonneg hr (by linarith : (0:ℝ) ≤ 1 + Real.cos θ ^ 5)]
