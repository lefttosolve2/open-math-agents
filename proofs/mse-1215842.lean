import OMAStatements.S_mse_1215842
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1215842.main := by
  constructor
  · exact ⟨0, by norm_num, by norm_num⟩
  · rintro z ⟨x, hx, rfl⟩
    have hu : 0 < Real.cos x ^ 2 := by positivity
    have hu1 : Real.cos x ^ 2 ≤ 1 := Real.cos_sq_le_one x
    have e : 9 / Real.cos x ^ 2 + Real.cos x ^ 2 - 10 = (1 - Real.cos x ^ 2) * (9 - Real.cos x ^ 2) / Real.cos x ^ 2 := by
      field_simp
      ring
    have h : 0 ≤ (1 - Real.cos x ^ 2) * (9 - Real.cos x ^ 2) / Real.cos x ^ 2 := by
      apply div_nonneg _ hu.le
      exact mul_nonneg (by linarith) (by linarith)
    linarith
