import OMAReductions.R_Transcendental_transcendental_gompertzConstant_R1

theorem OMA.solution : OMA.R_Transcendental_transcendental_gompertzConstant_R1.H1 := by
  unfold OMA.R_Transcendental_transcendental_gompertzConstant_R1.H1 gompertzConstant
  rw [neg_mul, ← MeasureTheory.integral_const_mul]
  congr 1
  have hshift :
      (∫ (t : ℝ) in Set.Ioi (1 : ℝ), Real.exp 1 * (Real.exp (-t) / t)) =
      ∫ (u : ℝ) in Set.Ioi (0 : ℝ), Real.exp 1 * (Real.exp (-(u + 1)) / (u + 1)) := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_add_right_eq_self _ (1 : ℝ)]
    congr 1
    funext u
    by_cases hu : (0 : ℝ) < u
    · have hu1 : (1 : ℝ) < u + 1 := by linarith
      simp [Set.indicator_of_mem, Set.mem_Ioi, hu, hu1]
    · have hu1 : ¬ (1 : ℝ) < u + 1 := by linarith
      simp [Set.indicator_of_notMem, Set.mem_Ioi, hu, hu1]
  rw [hshift]
  congr 1
  funext u
  rw [mul_div_assoc', ← Real.exp_add]
  congr 2
  ring
