import OMAStatements.S_mse_1922013
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1922013.main := by
  intro n hn
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (10 ^ (n - 1)) (by positivity)
  refine ⟨p, hp, ?_⟩
  rw [Nat.length_digits 10 p (by norm_num) hp.ne_zero]
  have hpos : 0 < 10 ^ (n - 1) := by positivity
  have hlog : Nat.log 10 p = n - 1 := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · omega
    · rw [pow_succ]
      omega
  omega
