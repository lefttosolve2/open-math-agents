import OMAStatements.S_arxiv_1903_05527

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_05527.main := by
  intro u v hu hv
  have hdom : MeasureTheory.IntegrableOn
      (fun t : ℝ => Real.exp (1 / 2) * (Real.exp (-t) * t ^ (u + 1 - 1))) (Set.Ioi 0) :=
    (Real.GammaIntegral_convergent (by linarith : (0 : ℝ) < u + 1)).const_mul _
  have hcont : ContinuousOn (fun t : ℝ => t ^ u * Real.exp (-((t + v) ^ 2) / 2)) (Set.Ioi 0) := by
    refine ContinuousOn.mul ?_ ?_
    · exact ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl (ne_of_gt ht))
    · exact (Real.continuous_exp.comp (((continuous_id.add continuous_const).pow 2).neg.div_const 2)).continuousOn
  have hint : MeasureTheory.IntegrableOn
      (fun t : ℝ => t ^ u * Real.exp (-((t + v) ^ 2) / 2)) (Set.Ioi 0) := by
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have hnonneg : 0 ≤ t ^ u * Real.exp (-((t + v) ^ 2) / 2) :=
      mul_nonneg (Real.rpow_nonneg ht0.le u) (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hnonneg]
    have hexp_le : -((t + v) ^ 2) / 2 ≤ 1 / 2 + (-t) := by nlinarith [sq_nonneg (t - 1)]
    have hexp : Real.exp (-((t + v) ^ 2) / 2) ≤ Real.exp (1 / 2) * Real.exp (-t) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr hexp_le
    have hpow : t ^ (u + 1 - 1) = t ^ u := by ring_nf
    rw [hpow]
    calc
      t ^ u * Real.exp (-((t + v) ^ 2) / 2)
          ≤ t ^ u * (Real.exp (1 / 2) * Real.exp (-t)) :=
        mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg ht0.le u)
      _ = Real.exp (1 / 2) * (Real.exp (-t) * t ^ u) := by ring
  refine ⟨hint, ?_⟩
  have hsub : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi 0 := fun t ht => lt_of_lt_of_le zero_lt_one ht.1
  have h1 : ∫ t in Set.Icc (1 : ℝ) 2, Real.exp (-((2 + v) ^ 2) / 2) ≤
      ∫ t in Set.Icc (1 : ℝ) 2, t ^ u * Real.exp (-((t + v) ^ 2) / 2) := by
    refine MeasureTheory.setIntegral_mono_on (MeasureTheory.integrableOn_const (by simp))
      (hint.mono_set hsub) measurableSet_Icc fun t ht => ?_
    have ht1 : 1 ≤ t := ht.1
    have ht2 : t ≤ 2 := ht.2
    have hpow1 : (1 : ℝ) ≤ t ^ u := Real.one_le_rpow ht1 hu.le
    have hexp1 : Real.exp (-((2 + v) ^ 2) / 2) ≤ Real.exp (-((t + v) ^ 2) / 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    calc
      Real.exp (-((2 + v) ^ 2) / 2) = 1 * Real.exp (-((2 + v) ^ 2) / 2) := (one_mul _).symm
      _ ≤ t ^ u * Real.exp (-((t + v) ^ 2) / 2) :=
        mul_le_mul hpow1 hexp1 (Real.exp_pos _).le (le_trans zero_le_one hpow1)
  have h2 : ∫ t in Set.Icc (1 : ℝ) 2, t ^ u * Real.exp (-((t + v) ^ 2) / 2) ≤
      ∫ t in Set.Ioi (0 : ℝ), t ^ u * Real.exp (-((t + v) ^ 2) / 2) := by
    refine MeasureTheory.setIntegral_mono_set hint ?_ (Filter.Eventually.of_forall hsub)
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt ht) u) (Real.exp_pos _).le
  have h3 : 0 < ∫ t in Set.Icc (1 : ℝ) 2, Real.exp (-((2 + v) ^ 2) / 2) := by
    rw [MeasureTheory.setIntegral_const, MeasureTheory.Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
    simp only [smul_eq_mul]
    have : (2 : ℝ) - 1 = 1 := by norm_num
    rw [this, one_mul]
    exact Real.exp_pos _
  linarith
