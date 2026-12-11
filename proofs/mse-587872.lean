import OMAStatements.S_mse_587872
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_587872.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => first | norm_num | (simp; norm_num)
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (show 1 ≤ k + 1 by omega), ih]
    have hk1 : (1 : ℚ) ≤ k := by exact_mod_cast hk
    have hk0 : (k : ℚ) ≠ 0 := ne_of_gt (by linarith)
    have e1 : (k : ℚ) + 1 ≠ 0 := by positivity
    have e2 : (k : ℚ) + 2 ≠ 0 := by positivity
    have e3 : (k : ℚ) + 3 ≠ 0 := by positivity
    have e4 : (k : ℚ) + 4 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
