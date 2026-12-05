import OMAStatements.S_mo_79332
open Filter

theorem OMA.solution : type_of% @OMA.S_mo_79332.main := by
  intro x hx
  apply Filter.Tendsto.mono_left _ nhdsWithin_le_nhds
  apply tendsto_tsum_of_dominated_convergence hx
  · intro n
    have hc : Continuous (fun h : ℝ => (Real.sinc ((n : ℝ)*h) : ℂ) * x n) := by fun_prop
    simpa using hc.tendsto 0
  · filter_upwards with h n
    rw [norm_mul, Complex.norm_real]
    calc
      |Real.sinc ((n : ℝ) * h)| * ‖x n‖ ≤ 1 * ‖x n‖ :=
        mul_le_mul_of_nonneg_right (Real.abs_sinc_le_one _) (norm_nonneg _)
      _ = ‖x n‖ := one_mul _