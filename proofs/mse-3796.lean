import OMAStatements.S_mse_3796
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3796.main := by
  intro n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := by linarith
  rw [div_lt_iff₀ hpos]
  rcases eq_or_lt_of_le hn' with h | h
  · rw [← h, Real.log_one]; norm_num
  · have h3 := Real.sq_sqrt hpos.le
    have hs : Real.sqrt n ≠ 1 := by
      intro h1
      rw [h1] at h3
      norm_num at h3
      linarith
    have h1 := Real.log_lt_sub_one_of_pos (Real.sqrt_pos.2 hpos) hs
    have h2 : Real.log n = 2 * Real.log (Real.sqrt n) := by
      rw [Real.log_sqrt hpos.le]; ring
    nlinarith [sq_nonneg (Real.sqrt n - 2)]
