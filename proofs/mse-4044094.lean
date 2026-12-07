import OMAStatements.S_mse_4044094
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4044094.main := by
  intro n A B
  rw [← neg_sub (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (A * B),
    ← neg_sub (1 : Matrix (Fin n) (Fin n) ℝ) (B * A), Matrix.det_neg, Matrix.det_neg,
    Matrix.det_one_sub_mul_comm, Fintype.card_fin, Fintype.card_fin, pow_succ]
  ring
