import OMAStatements.S_mo_266771

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_266771.main := by
  intro Y t hY hA hB
  have hAm : MeasurableSet (Y ∩ Set.Iio t) := hY.inter measurableSet_Iio
  have hBm : MeasurableSet (Y ∩ Set.Ioi t) := hY.inter measurableSet_Ioi
  have hA' := Measure.sub_mem_nhds_zero_of_addHaar_pos volume _ hAm hA
  have hB' := Measure.sub_mem_nhds_zero_of_addHaar_pos volume _ hBm hB
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hA' hB')
  have hd : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  obtain ⟨hdA, hdB⟩ := hball hd
  obtain ⟨a1, ha1, a2, ha2, hA2⟩ := Set.mem_sub.mp hdA
  obtain ⟨b1, hb1, b2, hb2, hB2⟩ := Set.mem_sub.mp hdB
  refine ⟨a2, ha2.1, a1, ha1.1, b2, hb2.1, b1, hb1.1, by linarith, ?_, by linarith, by linarith⟩
  have h1 : a1 < t := ha1.2
  have h2 : t < b2 := hb2.2
  linarith
