import OMAStatements.S_mse_56335
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_56335.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast
    have hA := Real.sqrt_nonneg (m : ℝ)
    have hA2 : Real.sqrt (m : ℝ) ^ 2 = m := Real.sq_sqrt (by positivity)
    have hB2 : Real.sqrt ((m : ℝ) + 1) ^ 2 = (m : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have hB : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hAB : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have key : Real.sqrt ((m : ℝ) + 1) ≤ Real.sqrt (m : ℝ) + 1 / Real.sqrt ((m : ℝ) + 1) := by
      rw [← sub_le_iff_le_add', le_div_iff₀ hB]
      nlinarith [mul_nonneg hA (sub_nonneg.2 hAB)]
    linarith [ih, key]
