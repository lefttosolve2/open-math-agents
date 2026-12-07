import OMAStatements.S_mse_3773124
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3773124.main := by
  refine squeeze_zero' (Filter.Eventually.of_forall fun n => by positivity) ?_ tendsto_factorial_div_pow_self_atTop
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have e : (Nat.factorial n : ℝ) ^ n / (n : ℝ) ^ (n ^ 2) = ((Nat.factorial n : ℝ) / (n : ℝ) ^ n) ^ n := by
    rw [div_pow, ← pow_mul, sq]
  rw [e]
  apply pow_le_of_le_one (by positivity) _ (by omega)
  rw [div_le_one (by positivity)]
  exact_mod_cast Nat.factorial_le_pow n
