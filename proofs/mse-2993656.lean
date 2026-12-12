import OMAStatements.S_mse_2993656
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2993656.main := by
  intro n k
  first
    | exact Nat.choose_le_pow n k
    | (have h := Nat.descFactorial_le_pow n k
       rw [Nat.descFactorial_eq_factorial_mul_choose] at h
       exact le_trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)) h)
