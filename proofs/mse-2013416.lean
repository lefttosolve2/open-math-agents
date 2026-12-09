import OMAStatements.S_mse_2013416
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2013416.main := by
  refine Summable.of_norm_bounded (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3)) (fun k => ?_)
  rcases Nat.eq_zero_or_pos k with h0 | hk
  · subst h0
    simp
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hk0 : (0 : ℝ) < k := by linarith
    rw [Real.norm_eq_abs, abs_mul]
    have hs : |Real.sin ((-1) ^ k / (1 + (k : ℝ) ^ 2))| ≤ 1 / (k : ℝ) ^ 2 := by
      refine Real.abs_sin_le_abs.trans ?_
      rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
      exact one_div_le_one_div_of_le (pow_pos hk0 2) (by linarith)
    calc |1 / (k : ℝ)| * |Real.sin ((-1) ^ k / (1 + (k : ℝ) ^ 2))| ≤ |1 / (k : ℝ)| * (1 / (k : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hs (abs_nonneg _)
      _ = 1 / (k : ℝ) ^ 3 := by
          rw [abs_of_pos (one_div_pos.mpr hk0)]
          have hk' := hk0.ne'
          first
          | (field_simp; done)
          | (field_simp; ring)
          | ring
