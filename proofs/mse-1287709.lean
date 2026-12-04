import OMAStatements.S_mse_1287709
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1287709.main := by
  intro n A hA
  have h1 : A.det = -A.det := by
    conv_lhs => rw [hA]
    rw [Matrix.det_neg, Matrix.det_transpose, Fintype.card_fin, pow_succ, pow_mul]
    norm_num
  linarith
