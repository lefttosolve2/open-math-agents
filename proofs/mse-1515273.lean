import OMAStatements.S_mse_1515273
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1515273.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [Finset.prod_Icc_succ_top (by omega)]
    have hv : (1 / 2 : ℝ) ^ (m + 1) ≤ 1 / 4 := by
      calc (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2) ^ 2 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 4 := by norm_num
    have hv0 : 0 ≤ (1 / 2 : ℝ) ^ (m + 1) := by positivity
    have e : (1 / 2 : ℝ) ^ (m + 1 + 1) = (1 / 2) ^ (m + 1) / 2 := by rw [pow_succ]; ring
    rw [e]
    have h1 : 0 ≤ 1 - (1 / 2 : ℝ) ^ (m + 1) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right ih h1, mul_nonneg hv0 (sub_nonneg.2 hv)]
