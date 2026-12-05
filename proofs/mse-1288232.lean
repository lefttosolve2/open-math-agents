import OMAStatements.S_mse_1288232
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1288232.main := by
  intro n
  have key : ∀ m : ℕ, 2 ^ (2 ^ m) % 7 = 2 ∨ 2 ^ (2 ^ m) % 7 = 4 := by
    intro m
    induction m with
    | zero => left; norm_num
    | succ m ih =>
      rw [pow_succ, pow_mul, Nat.pow_mod]
      rcases ih with h | h <;> rw [h] <;> norm_num
  have h2 : 2 ^ (2 ^ (n + 1)) % 7 = (2 ^ (2 ^ n) % 7) ^ 2 % 7 := by
    rw [pow_succ, pow_mul, Nat.pow_mod]
  rcases key n with h | h <;> rw [h] at h2 <;> norm_num at h2 <;> omega
