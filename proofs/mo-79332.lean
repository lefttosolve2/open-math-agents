import OMAStatements.S_mo_79332

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_79332.main := by
  intro x hx
  have hbound : ∀ n : ℕ, ∀ h : ℝ, ‖(Real.sinc ((n : ℝ) * h) : ℂ) * x n‖ ≤ ‖x n‖ := by
    intro n h
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hsinc : |Real.sinc ((n : ℝ) * h)| ≤ 1 := Real.abs_sinc_le_one _
    calc
      |Real.sinc ((n : ℝ) * h)| * ‖x n‖ ≤ 1 * ‖x n‖ :=
        mul_le_mul_of_nonneg_right hsinc (norm_nonneg _)
      _ = ‖x n‖ := one_mul _
  refine tendsto_tsum_of_dominated_convergence hx (fun n => ?_)
    (Eventually.of_forall fun h n => hbound n h)
  have hcont : Continuous (fun h : ℝ => (Real.sinc ((n : ℝ) * h) : ℂ) * x n) :=
    (Complex.continuous_ofReal.comp (Real.continuous_sinc.comp (continuous_const.mul continuous_id))).mul
      continuous_const
  have h0 : Tendsto (fun h : ℝ => (Real.sinc ((n : ℝ) * h) : ℂ) * x n)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 ((Real.sinc ((n : ℝ) * 0) : ℂ) * x n)) :=
    (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa [Real.sinc_zero] using h0
