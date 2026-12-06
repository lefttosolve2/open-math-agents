import OMAStatements.S_mse_1449561
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1449561.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have h2 := Real.log_two_lt_d9
    norm_num [Finset.Icc_self]
    linarith
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast
    have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h1 : Real.log ((k : ℝ) + 1 + 1)
        = Real.log ((k : ℝ) + 1) + Real.log (((k : ℝ) + 1 + 1) / ((k : ℝ) + 1)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      field_simp
    have hne : ((k : ℝ) + 1 + 1) / ((k : ℝ) + 1) ≠ 1 := by
      intro h
      rw [div_eq_one_iff_eq hk0.ne'] at h
      linarith
    have h2 := Real.log_lt_sub_one_of_pos (by positivity) hne
    have h3 : ((k : ℝ) + 1 + 1) / ((k : ℝ) + 1) - 1 = 1 / ((k : ℝ) + 1) := by
      rw [div_sub_one hk0.ne']
      ring
    linarith
