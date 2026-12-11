import OMAStatements.S_mse_2307945
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2307945.main := by
  intro n hn A B k hk h
  have h2 := congrArg Matrix.trace h
  rw [Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin] at h2
  have h3 : k * (n : ℂ) = 0 := by simpa [smul_eq_mul] using h2.symm
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact hk h4
  · exact hn.ne' (by exact_mod_cast h4)
