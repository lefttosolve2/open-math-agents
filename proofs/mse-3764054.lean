import OMAStatements.S_mse_3764054
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3764054.main := by
  intro n
  have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
  rw [eq_div_iff hn, Finset.sum_mul]
  have step : ∀ k ∈ Finset.range (n + 1), (2 : ℚ) ^ (k + 1) * (n.choose k : ℚ) / (k + 1) * (n + 1) = 2 ^ (k + 1) * ((n + 1).choose (k + 1) : ℚ) := by
    intro k _
    have e : ((n + 1 : ℕ) : ℚ) * (n.choose k : ℚ) = ((n + 1).choose (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n k
    push_cast at e
    have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
    rw [div_mul_eq_mul_div, div_eq_iff hk]
    linear_combination (2 : ℚ) ^ (k + 1) * e
  rw [Finset.sum_congr rfl step]
  have hb := add_pow (2 : ℚ) 1 (n + 1)
  rw [Finset.sum_range_succ'] at hb
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one] at hb
  rw [show (2 : ℚ) + 1 = 3 by norm_num] at hb
  linarith [hb]
