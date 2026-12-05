import OMAStatements.S_mo_407674

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_407674.main := by
  intro n Ω σ _ x hδ
  let c := (1 : ℝ) / Metric.infDist x (frontier Ω) ^ (n - 1)
  calc
    _ ≤ ∫ _ in frontier Ω, c ∂σ := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall fun _ => by positivity
      · exact integrable_const c
      · filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with z hz
        have h := Metric.infDist_le_dist_of_mem (x := x) hz
        exact one_div_le_one_div_of_le (pow_pos hδ _) (pow_le_pow_left₀ hδ.le h _)
    _ = _ := by
      rw [integral_const, Measure.real, Measure.real, Measure.restrict_apply_univ]
      simp [c, div_eq_mul_inv]
