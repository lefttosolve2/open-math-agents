import OMAStatements.S_mse_2192881
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2192881.main := by
  intro G _ x h9 h11
  have h55 : x ^ (54 + 1) = 1 := by
    rw [show 54 + 1 = 11 * 5 by norm_num, pow_mul, h11, one_pow]
  rw [pow_succ, show 54 = 9 * 6 by norm_num, pow_mul, h9, one_pow, one_mul] at h55
  exact h55
