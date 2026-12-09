import OMAStatements.S_mse_4306267
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4306267.main := by
  intro n
  have h1 : 5 ^ (2 * n) ≡ 4 ^ n [MOD 21] := by
    rw [pow_mul]
    exact Nat.ModEq.pow n (by decide)
  have h2 : 2 ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
  have h3 : 2 ^ (2 * n + 1) = 4 ^ n + 4 ^ n := by rw [pow_succ, pow_mul]; ring
  rw [h2, h3]
  exact Nat.ModEq.add_right _ h1
