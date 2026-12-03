import OMAStatements.S_arxiv_1903_05527

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_1903_05527.main := by
  intro u v hu hv
  have hint0 := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
    (s := u) (by linarith)
  have hcont : Continuous (fun t : ℝ => t ^ u * Real.exp (-((t + v) ^ 2) / 2)) := by
    have := Real.continuous_rpow_const hu.le
    fun_prop
  have hint : IntegrableOn (fun t : ℝ => t ^ u * Real.exp (-((t + v) ^ 2) / 2)) (Ioi 0) := by
    refine hint0.mono' hcont.aestronglyMeasurable.restrict ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun t ht => ?_
    have ht' : (0 : ℝ) < t := ht
    have hp : 0 ≤ t ^ u := Real.rpow_nonneg ht'.le u
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp (Real.exp_pos _).le)]
    apply mul_le_mul_of_nonneg_left _ hp
    apply Real.exp_le_exp.mpr
    nlinarith
  refine ⟨hint, ?_⟩
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint]
  · have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun t : ℝ => t ^ u * Real.exp (-((t + v) ^ 2) / 2)) ∩ Ioi 0 := by
      intro t ht
      refine ⟨?_, ht⟩
      exact (mul_pos (Real.rpow_pos_of_pos ht u) (Real.exp_pos _)).ne'
    calc (0 : ENNReal) < volume (Ioi (0 : ℝ)) := by simp
      _ ≤ _ := measure_mono hsub
  · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun t ht => ?_
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt ht) u) (Real.exp_pos _).le
