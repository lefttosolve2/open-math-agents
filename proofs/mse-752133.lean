import OMAStatements.S_mse_752133
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_752133.main := by
  rintro ⟨A, hA⟩
  have h : A ^ 2 = -1 := eq_neg_of_add_eq_zero_left hA
  have h2 := congrArg Matrix.det h
  rw [Matrix.det_pow, Matrix.det_neg, Matrix.det_one] at h2
  simp only [Fintype.card_fin] at h2
  nlinarith [sq_nonneg A.det]
