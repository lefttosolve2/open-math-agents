import OMAStatements.S_arxiv_1903_05527

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_05527.main := by
  intro u v hu hv
  have hI0 := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := u)
    (by linarith)
  have hcont : ContinuousOn (fun t : ℝ => t ^ u * Real.exp (-((t + v) ^ 2) / 2)) (Ioi 0) := by
    apply ContinuousOn.mul
    · exact fun t ht => (Real.continuousAt_rpow_const t u (Or.inl (ne_of_gt ht))).continuousWithinAt
    · exact (by fun_prop : Continuous fun t : ℝ => Real.exp (-((t + v) ^ 2) / 2)).continuousOn
  have hint : IntegrableOn (fun t : ℝ => t ^ u * Real.exp (-((t + v) ^ 2) / 2)) (Ioi 0) := by
    refine Integrable.mono' hI0 (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_)
    have ht' : 0 < t := ht
    have hr : 0 ≤ t ^ u := Real.rpow_nonneg ht'.le u
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr (Real.exp_pos _).le)]
    apply mul_le_mul_of_nonneg_left _ hr
    apply Real.exp_le_exp.mpr
    nlinarith
  refine ⟨hint, ?_⟩
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint]
  · have hsupp : Function.support (fun t : ℝ => t ^ u * Real.exp (-((t + v) ^ 2) / 2)) ∩ Ioi 0
        = Ioi 0 := by
      ext t
      simp only [Function.mem_support, mem_inter_iff, mem_Ioi]
      constructor
      · exact fun h => h.2
      · intro ht
        exact ⟨(mul_pos (Real.rpow_pos_of_pos ht u) (Real.exp_pos _)).ne', ht⟩
    rw [hsupp, Real.volume_Ioi]
    simp
  · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_)
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt ht) u) (Real.exp_pos _).le
