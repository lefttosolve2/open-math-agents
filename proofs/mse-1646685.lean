import OMAStatements.S_mse_1646685
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1646685.main := by
  intro n a b c ha hb hc
  have key : (a : ℚ) ^ 3 + (b : ℚ) ^ 3 + (c : ℚ) ^ 3 = (a : ℚ) * ((10 : ℚ) ^ n) ^ 2 + (b : ℚ) * (10 : ℚ) ^ n + (c : ℚ) := by
    have ha' : (a : ℚ) = ((10 : ℚ) ^ n - 4) / 6 := by
      have := congrArg (Nat.cast : ℕ → ℚ) ha
      push_cast at this
      linarith
    have hb' : (b : ℚ) = (10 : ℚ) ^ n / 2 := by
      have := congrArg (Nat.cast : ℕ → ℚ) hb
      push_cast at this
      linarith
    have hc' : (c : ℚ) = ((10 : ℚ) ^ n - 1) / 3 := by
      have := congrArg (Nat.cast : ℕ → ℚ) hc
      push_cast at this
      linarith
    rw [ha', hb', hc']
    ring
  have e : (10 : ℕ) ^ (2 * n) = (10 ^ n) ^ 2 := by rw [← pow_mul, mul_comm]
  rw [e]
  exact_mod_cast key
