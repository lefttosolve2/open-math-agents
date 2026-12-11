import OMAStatements.S_mse_1894632
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1894632.main := by
  intro k
  calc (k.factorial) ^ 2 = k.factorial * k.factorial := sq _
    _ ∣ (k + k).factorial := Nat.factorial_mul_factorial_dvd_factorial_add k k
    _ ∣ (2 * k + 2).factorial := Nat.factorial_dvd_factorial (by omega)
