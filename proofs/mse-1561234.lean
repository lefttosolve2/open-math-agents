import OMAStatements.S_mse_1561234
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1561234.main := by
  intro n A X hn h
  have h1 := congrArg Matrix.trace h
  rw [Matrix.trace_sub, Matrix.trace_mul_comm A X, sub_self, Matrix.trace_one, Fintype.card_fin] at h1
  have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith
