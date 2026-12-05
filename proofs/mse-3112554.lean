import OMAStatements.S_mse_3112554
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3112554.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have e : 2 / Real.sqrt 2 = Real.sqrt 2 := by
      rw [div_eq_iff hs0.ne', Real.mul_self_sqrt (by norm_num)]
    have hlt : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    norm_num [e]
    linarith
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast
    have hs2 : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have ht2 : Real.sqrt ((n : ℝ) + 1 + 1) ^ 2 = (n : ℝ) + 1 + 1 := Real.sq_sqrt (by positivity)
    have hs0 : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have ht0 : 0 < Real.sqrt ((n : ℝ) + 1 + 1) := Real.sqrt_pos.mpr (by positivity)
    have hst : Real.sqrt ((n : ℝ) + 1) < Real.sqrt ((n : ℝ) + 1 + 1) := Real.sqrt_lt_sqrt (by positivity) (by linarith)
    have h : 1 + 2 * Real.sqrt ((n : ℝ) + 1 + 1) * Real.sqrt ((n : ℝ) + 1) < 2 * Real.sqrt ((n : ℝ) + 1 + 1) ^ 2 := by
      nlinarith [sq_pos_of_pos (sub_pos.mpr hst)]
    have step : 1 / (((n : ℝ) + 1 + 1) * Real.sqrt ((n : ℝ) + 1)) + 2 / Real.sqrt ((n : ℝ) + 1 + 1) < 2 / Real.sqrt ((n : ℝ) + 1) := by
      generalize Real.sqrt ((n : ℝ) + 1) = u at hs2 hs0 h ⊢
      generalize Real.sqrt ((n : ℝ) + 1 + 1) = v at ht2 ht0 h ⊢
      rw [← ht2, div_add_div _ _ (mul_pos (pow_pos ht0 2) hs0).ne' ht0.ne',
        div_lt_div_iff₀ (mul_pos (mul_pos (pow_pos ht0 2) hs0) ht0) hs0]
      nlinarith [mul_lt_mul_of_pos_left h (mul_pos hs0 ht0)]
    linarith
