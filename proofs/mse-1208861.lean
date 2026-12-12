import OMAStatements.S_mse_1208861
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1208861.main := by
  intro A B hA hAB hB
  have hdA : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero
  have hdB : B.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det B).mp hB).ne_zero
  have h := congrArg Matrix.det hAB
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_mul, Fintype.card_fin] at h
  have h0 : A.det * B.det = 0 := by linear_combination (-1 / 3 : ℝ) * h
  exact mul_ne_zero hdA hdB h0
