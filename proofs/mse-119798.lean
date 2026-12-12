import OMAStatements.S_mse_119798
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_119798.main := by
  apply Nat.not_prime_of_mul_eq (a := (65 ^ 16) ^ 2 + 2 * (2 ^ 97) ^ 2 + 2 * 65 ^ 16 * 2 ^ 97) (b := (65 ^ 16) ^ 2 + 2 * (2 ^ 97) ^ 2 - 2 * 65 ^ 16 * 2 ^ 97)
  · norm_num
  · norm_num
  · norm_num
