import OMAStatements.S_arxiv_1903_05527

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_05527.main := by
  intro u v hu hv
  let f : ℝ → ℝ := fun t => t ^ u * Real.exp (-((t + v) ^ 2) / 2)
  have hf_cont : ContinuousOn f (Ioi 0) := by
    refine ContinuousOn.mul ?_ ?_
    · exact ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl (ne_of_gt ht))
    · fun_prop
  have hf_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ f t := fun t ht =>
    mul_nonneg (Real.rpow_nonneg (le_of_lt ht) u) (Real.exp_pos _).le
  have hf_int : IntegrableOn f (Ioi 0) := by
    have hdom : IntegrableOn (fun t : ℝ => t ^ u * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) (Ioi 0) :=
      integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : -1 < u)
    refine hdom.mono' (hf_cont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (hf_nn t ht)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg (le_of_lt ht) u)
    have ht0 : 0 < t := ht
    nlinarith
  refine ⟨hf_int, ?_⟩
  let c : ℝ := Real.exp (-((2 + v) ^ 2) / 2)
  have hc_pos : 0 < c := Real.exp_pos _
  have hsub : Icc (1 : ℝ) 2 ⊆ Ioi 0 := fun t ht => lt_of_lt_of_le (by norm_num) ht.1
  have hle1 : ∫ t in Icc (1 : ℝ) 2, c ≤ ∫ t in Icc (1 : ℝ) 2, f t := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (hf_int.mono_set hsub) measurableSet_Icc fun t ht => ?_
    have ht1 : 1 ≤ t ^ u := Real.one_le_rpow ht.1 hu.le
    have hexp : c ≤ Real.exp (-((t + v) ^ 2) / 2) :=
      Real.exp_le_exp.mpr (by have := ht.1; have := ht.2; nlinarith)
    calc c = 1 * c := (one_mul c).symm
      _ ≤ t ^ u * Real.exp (-((t + v) ^ 2) / 2) := mul_le_mul ht1 hexp hc_pos.le (by positivity)
  have hle2 : ∫ t in Icc (1 : ℝ) 2, f t ≤ ∫ t in Ioi (0 : ℝ), f t :=
    setIntegral_mono_set hf_int (ae_restrict_of_forall_mem measurableSet_Ioi hf_nn)
      (Filter.Eventually.of_forall hsub)
  have hconst : ∫ t in Icc (1 : ℝ) 2, c = c := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc]
    norm_num
  linarith
