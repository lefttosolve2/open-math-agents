import OMAStatements.S_mo_79332
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_79332.main := by
  intro x hx
  refine tendsto_tsum_of_dominated_convergence (bound := fun n => ‖x n‖) hx ?_ ?_
  · intro k
    have h1 : Filter.Tendsto (fun h : ℝ => Real.sinc ((k : ℝ) * h))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (1 : ℝ)) := by
      have hc : Continuous (fun h : ℝ => Real.sinc ((k : ℝ) * h)) :=
        Real.continuous_sinc.comp (continuous_const.mul continuous_id)
      have h0 := hc.tendsto 0
      simp only [mul_zero, Real.sinc_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have h2 : Filter.Tendsto (fun h : ℝ => ((Real.sinc ((k : ℝ) * h) : ℝ) : ℂ))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds ((1 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp h1
    have h3 := h2.mul_const (x k)
    simpa using h3
  · refine Filter.Eventually.of_forall ?_
    intro h k
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |Real.sinc ((k : ℝ) * h)| * ‖x k‖ ≤ 1 * ‖x k‖ :=
          mul_le_mul_of_nonneg_right (Real.abs_sinc_le_one _) (norm_nonneg _)
      _ = ‖x k‖ := one_mul _
