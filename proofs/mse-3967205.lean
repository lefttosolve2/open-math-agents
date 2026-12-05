import OMAStatements.S_mse_3967205
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3967205.main := by
  intro x hx
  have h := Real.cos_bound hx
  have h4 : |x| ^ 4 = x ^ 4 := by
    rw [pow_abs]
    exact abs_of_nonneg (by positivity)
  rw [h4] at h
  have hx2 : x ^ 2 ≤ 1 := by
    have := sq_abs x
    nlinarith [abs_nonneg x]
  obtain ⟨h1, h2⟩ := abs_le.mp h
  nlinarith [mul_le_mul_of_nonneg_left hx2 (sq_nonneg x)]
