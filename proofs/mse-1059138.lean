import OMAStatements.S_mse_1059138
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1059138.main := by
  intro a b ha hb x
  have hs : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have ht : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
  have key : x ^ 4 - 2 * (a + b) * x ^ 2 + (a - b) ^ 2 = (x - (Real.sqrt a + Real.sqrt b)) * (x - (Real.sqrt a - Real.sqrt b)) * (x - (-Real.sqrt a + Real.sqrt b)) * (x - (-Real.sqrt a - Real.sqrt b)) := by
    linear_combination (2 * x ^ 2 - (a - b + Real.sqrt a ^ 2 - Real.sqrt b ^ 2)) * hs + (2 * x ^ 2 + (a - b + Real.sqrt a ^ 2 - Real.sqrt b ^ 2)) * ht
  rw [key, mul_eq_zero, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]
  tauto
