import OMAStatements.S_mse_676816
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_676816.main := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn => ?_⟩
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  rw [div_sub_one hpos.ne', show (n : ℝ) + 1 - ((n : ℝ) + 2) = -1 by ring, neg_div, abs_neg,
    abs_of_pos (by positivity), div_lt_iff₀ hpos]
  rw [div_lt_iff₀ hε] at hN
  nlinarith [mul_le_mul_of_nonneg_left hn' hε.le]
