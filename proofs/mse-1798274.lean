import OMAStatements.S_mse_1798274
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1798274.main := by
  constructor
  · intro x hx
    rw [← sub_nonneg]
    have e : 4 * (1 / 27 : ℝ) * x ^ 2 + 1 / x - 1 = 4 / 27 * (x + 3) * (x - 3 / 2) ^ 2 / x := by
      field_simp
      ring
    rw [e]
    positivity
  · intro a ha
    have h := ha (3 / 2) (by norm_num)
    norm_num at h
    linarith
