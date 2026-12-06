import OMAStatements.S_mse_3394427
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3394427.main := by
  intro n
  constructor
  · intro h
    rcases Nat.lt_or_ge n 3 with h3 | h3
    · interval_cases n <;> first | rfl | norm_num at h
    · exfalso
      have h3' : (3 : ℝ) ≤ n := by exact_mod_cast h3
      nlinarith [mul_le_mul_of_nonneg_left (show (9 : ℝ) ≤ (n : ℝ) ^ 2 by nlinarith) (show (0 : ℝ) ≤ n by positivity)]
  · rintro rfl
    norm_num
