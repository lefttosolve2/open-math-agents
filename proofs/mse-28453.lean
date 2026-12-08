import OMAStatements.S_mse_28453
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_28453.main := by
  refine Summable.of_norm_bounded
    (summable_geometric_of_lt_one (Real.exp_pos (-1)).le (Real.exp_lt_one_iff.mpr (by norm_num)))
    (fun n => ?_)
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    simp
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h0 : 0 ≤ 1 - 1 / (n : ℝ) := by
      rw [sub_nonneg, div_le_one (by linarith)]
      exact hn1
    rw [Real.norm_eq_abs, abs_pow, abs_sub_comm, abs_of_nonneg h0, sq, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg h0 n) (Real.one_sub_div_pow_le_exp_neg hn1) n
