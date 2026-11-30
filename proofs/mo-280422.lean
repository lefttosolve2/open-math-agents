import OMAStatements.S_mo_280422

open MeasureTheory
open OMA.S_mo_280422

private theorem continuousDistance (red : Point) : Continuous (distance red) := by
  unfold distance
  fun_prop

theorem OMA.solution : type_of% @OMA.S_mo_280422.main := by
  intro n
  apply lintegral_congr
  intro red
  let axis : Measure ℝ := volume.restrict (Set.Icc 0 1)
  have : IsProbabilityMeasure axis := ⟨by simp [axis, Real.volume_Icc]⟩
  have : IsProbabilityMeasure square := by
    change IsProbabilityMeasure (axis.prod axis)
    infer_instance
  rw [lintegral_eq_lintegral_meas_lt]
  · apply lintegral_congr
    intro r
    let ball : Set Point := {y | distance red y ≤ r}
    have hb : MeasurableSet ball := isClosed_le (continuousDistance red) continuous_const |>.measurableSet
    have htail : {blue : Fin (n + 1) → Point | r < nearest red blue} =
        Set.pi Set.univ (fun _ => ballᶜ) := by
      ext blue
      simp [nearest, Finset.lt_inf'_iff, ball, not_le]
    rw [htail, Measure.pi_pi]
    simp [measure_compl hb (measure_ne_top square ball), ball]
  · exact Filter.Eventually.of_forall fun blue =>
      Finset.le_inf' _ _ fun i _ => Real.sqrt_nonneg _
  · apply Continuous.aemeasurable
    unfold nearest
    exact Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ =>
      (continuousDistance red).comp (continuous_apply i)
