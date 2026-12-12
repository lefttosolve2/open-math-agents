import OMAStatements.S_mse_2408604
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2408604.main := by
  have h : Filter.Tendsto (fun x : ℝ => x ^ 2 * Real.sin (1 / x)) (nhds 0) (nhds 0) := by
    refine squeeze_zero_norm (a := fun x : ℝ => x ^ 2) (fun x => ?_) ?_
    · simp only [norm_mul, norm_pow, Real.norm_eq_abs]
      calc |x| ^ 2 * |Real.sin (1 / x)| ≤ |x| ^ 2 * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (sq_nonneg _)
        _ = x ^ 2 := by rw [mul_one, sq_abs]
    · simpa using ((continuous_pow 2 : Continuous fun x : ℝ => x ^ 2).tendsto 0)
  exact h.mono_left nhdsWithin_le_nhds
