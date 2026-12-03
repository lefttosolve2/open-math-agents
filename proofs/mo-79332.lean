import OMAStatements.S_mo_79332

namespace OMA.P_mo_79332
open OMA.S_mo_79332 Filter
open scoped Topology

theorem solution : ∀ (x : ℕ → ℂ), Summable (fun n => ‖x n‖) →
  Tendsto (fun h : ℝ => ∑' n : ℕ, (Real.sinc ((n : ℝ)*h) : ℂ) * x n)
    (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 (∑' n, x n)) := by
  intro x hx
  apply tendsto_tsum_of_dominated_convergence hx
  · intro n
    have hc : Continuous (fun h : ℝ => (Real.sinc ((n : ℝ) * h) : ℂ) * x n) :=
      (Complex.continuous_ofReal.comp (Real.continuous_sinc.comp (continuous_const.mul continuous_id))).mul continuous_const
    have h0 : Tendsto (fun h : ℝ => (Real.sinc ((n : ℝ) * h) : ℂ) * x n) (𝓝 0)
        (𝓝 ((Real.sinc ((n : ℝ) * 0) : ℂ) * x n)) := hc.tendsto 0
    simp only [mul_zero, Real.sinc_zero, Complex.ofReal_one, one_mul] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  · refine Filter.Eventually.of_forall fun h n => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hsinc : |Real.sinc ((n : ℝ) * h)| ≤ 1 := by
      by_cases ht : (n : ℝ) * h = 0
      · simp [ht]
      · rw [Real.sinc_of_ne_zero ht, abs_div]
        exact (div_le_one (abs_pos.mpr ht)).mpr (Real.abs_sin_le_abs)
    exact mul_le_of_le_one_left (norm_nonneg _) hsinc

end OMA.P_mo_79332

theorem OMA.solution : type_of% @OMA.S_mo_79332.main := OMA.P_mo_79332.solution
