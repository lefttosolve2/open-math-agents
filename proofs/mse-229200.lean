import OMAStatements.S_mse_229200
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_229200.main := by
  intro n
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h : 2 ^ n % 7 = 2 ^ (n % 3) % 7 := by
    conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hr with hr | hr | hr <;> rw [hr] at h <;> norm_num at h <;> omega
