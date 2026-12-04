import OMAStatements.S_mse_2165688
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2165688.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have e : Finset.Icc 1 2 = {1, 2} := by decide
    rw [e, Finset.sum_pair (by norm_num)]
    norm_num
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm0 : (0 : ℚ) ≤ m := Nat.cast_nonneg m
    have key : (m : ℚ) ^ 2 / (m + 1) + ((m : ℚ) + 1) / ((m : ℚ) + 1 + 1) ≤ ((m : ℚ) + 1) ^ 2 / ((m : ℚ) + 1 + 1) := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hm0 (by positivity : (0 : ℚ) ≤ (m : ℚ) + 1 + 1), mul_nonneg (mul_nonneg hm0 hm0) hm0]
    push_cast
    linarith
