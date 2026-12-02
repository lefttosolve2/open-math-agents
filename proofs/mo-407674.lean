import OMAStatements.S_mo_407674

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_407674.main := by
  intro n Ω σ _ x hx
  let δ := Metric.infDist x (frontier Ω)
  change 0 < δ at hx
  rw [div_eq_mul_inv]
  have hg : Integrable (fun z : EuclideanSpace ℝ (Fin n) => (δ^(n-1))⁻¹)
      (σ.restrict (frontier Ω)) := integrable_const _
  have hf : Integrable (fun z : EuclideanSpace ℝ (Fin n) => 1 / dist x z ^ (n-1))
      (σ.restrict (frontier Ω)) := by
    have m : Measurable (fun z : EuclideanSpace ℝ (Fin n) => dist x z ^ (n-1)) := by fun_prop
    refine hg.mono' ((measurable_const.div m).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_frontier] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_div]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hx.le (Metric.infDist_le_dist_of_mem hz) _)
  calc
    _ ≤ ∫ z in frontier Ω, (δ^(n-1))⁻¹ ∂σ := by
      refine integral_mono_ae hf hg ?_
      filter_upwards [ae_restrict_mem measurableSet_frontier] with z hz
      rw [one_div]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hx.le (Metric.infDist_le_dist_of_mem hz) _)
    _ = _ := by simp [integral_const, measureReal_restrict_apply, mul_comm, δ]
