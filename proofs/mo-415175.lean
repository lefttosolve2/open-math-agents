import OMAStatements.S_mo_415175

open OMA.S_mo_415175

theorem OMA.solution : type_of% @OMA.S_mo_415175.main := by
  rintro ⟨θ, hθc, hθ0, hθ⟩
  have hcont : Continuous (fun s : NNReal => (θ s : ℝ)) := NNReal.continuous_coe.comp hθc
  have hint : ∀ a b : ℝ, IntervalIntegrable density MeasureTheory.volume a b := by
    intro a b
    apply Continuous.intervalIntegrable
    unfold density
    exact (Real.continuous_exp.comp (by continuity)).div_const _
  have hpos : 0 < ∫ u in (1:ℝ)..2, density u := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (hint 1 2)
    · intro u _
      unfold density
      positivity
    · norm_num
  have hdiff : Φ 2 - Φ 1 = ∫ u in (1:ℝ)..2, density u := by
    unfold Φ
    have := intervalIntegral.integral_add_adjacent_intervals (hint 0 1) (hint 1 2)
    linarith
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuous_iff.mp hcont 0 _ hpos
  let s : NNReal := ⟨δ / 2, by positivity⟩
  have hs : 0 < s := by
    rw [← NNReal.coe_pos]
    show (0:ℝ) < δ / 2
    linarith
  have hsq : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hs)
  have h1 := hθ s hs (Real.sqrt s - s)
  have e1 : (Real.sqrt (s : ℝ) - s + s) / Real.sqrt s = 1 := by
    rw [sub_add_cancel, div_self hsq.ne']
  have e2 : 2 * (Real.sqrt (s : ℝ) - s + s) / Real.sqrt s = 2 := by
    rw [sub_add_cancel, mul_div_assoc, div_self hsq.ne', mul_one]
  rw [e1, e2, abs_sub_comm, hdiff, abs_of_pos hpos] at h1
  have h2 := hδ' s (by
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_pos (NNReal.coe_pos.mpr hs)]
    show δ / 2 < δ
    linarith)
  rw [Real.dist_eq, hθ0, NNReal.coe_zero, sub_zero] at h2
  have h3 := le_abs_self (θ s : ℝ)
  linarith
