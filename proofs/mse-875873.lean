import OMAStatements.S_mse_875873
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_875873.main := by
  intro n A
  refine ⟨(1 / 2 : ℝ) • (A + A.transpose), (1 / 2 : ℝ) • (A - A.transpose), ?_, ?_, ?_⟩
  · rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  · rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose, ← smul_neg, neg_sub]
  · ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
