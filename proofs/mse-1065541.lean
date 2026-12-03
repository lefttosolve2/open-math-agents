import OMAStatements.S_mse_1065541
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1065541.main := by
  constructor
  · simpa using Nat.prime_five.irrational_sqrt
  · refine ⟨Polynomial.X ^ 2 - Polynomial.C 5, Polynomial.X_pow_sub_C_ne_zero (by norm_num) 5, ?_⟩
    first
      | (simp [Real.sq_sqrt]; done)
      | (simp; norm_num; done)
