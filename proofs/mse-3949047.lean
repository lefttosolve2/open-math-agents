import OMAStatements.S_mse_3949047
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3949047.main := by
  intro k
  have h1 : 64 ^ k % 9 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have e1 : 2 ^ (6 * k) = 64 ^ k := by
    rw [pow_mul]
    norm_num
  have hE : 2 ^ (6 * k) * 4 = 18 * (64 ^ k * 4 / 18) + 4 := by
    rw [e1]
    omega
  unfold Nat.ModEq
  rw [hE, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num
