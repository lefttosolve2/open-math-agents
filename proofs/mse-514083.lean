import OMAStatements.S_mse_514083
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_514083.main := by
  intro a h0 h1 hr
  have hd : ∀ n, a (n + 1) - a n = (-1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero =>
      show a 1 - a 0 = (-1 / 2 : ℝ) ^ 0
      rw [h0, h1]
      norm_num
    | succ m ih =>
      show a (m + 2) - a (m + 1) = (-1 / 2 : ℝ) ^ (m + 1)
      rw [hr m, pow_succ, ← ih]
      ring
  apply cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num)
  intro n
  rw [Real.dist_eq, abs_sub_comm, hd n, abs_pow, one_mul]
  norm_num
