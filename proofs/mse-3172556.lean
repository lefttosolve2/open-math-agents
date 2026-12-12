import OMAStatements.S_mse_3172556
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3172556.main := by
  have h8 : (8 : Polynomial (ZMod 8)) = 0 := by
    have h : ((8 : ℕ) : Polynomial (ZMod 8)) = 0 := CharP.cast_eq_zero _ 8
    exact_mod_cast h
  refine IsUnit.of_mul_eq_one (3 + 2 * Polynomial.X) ?_
  linear_combination (Polynomial.X ^ 3 + 3 * Polynomial.X ^ 2 + 3 * Polynomial.X + 1) * h8
