import OMAStatements.S_arxiv_2302_12229

open MeasureTheory ProbabilityTheory OMA.S_arxiv_2302_12229

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_12229.main := by
  intro Ω _ μ _ Y hfinite
  have hmgf : AnalyticAt ℂ (complexMGF Y μ) 0 :=
    analyticAt_complexMGF (by simpa only [Complex.zero_re] using hfinite)
  have hmgf_zero : complexMGF Y μ 0 = 1 := by
    simpa only [Complex.ofReal_zero, mgf_zero, Complex.ofReal_one] using
      (complexMGF_ofReal (X := Y) (μ := μ) 0)
  have hslit : complexMGF Y μ 0 ∈ Complex.slitPlane := by
    rw [hmgf_zero]
    exact Complex.one_mem_slitPlane
  have hanalytic : AnalyticAt ℂ (complexCGF Y μ) 0 := hmgf.clog hslit
  obtain ⟨ε, hε, hball⟩ := hanalytic.exists_ball_analyticOnNhd
  have hzero : complexCGF Y μ 0 = 0 := by
    rw [complexCGF, hmgf_zero, Complex.log_one]
  refine ⟨ε, hε, hball, ?_⟩
  intro z hz
  have htaylor := Complex.hasSum_taylorSeries_on_ball hball.differentiableOn hz
  have htail := (hasSum_nat_add_iff' 1).mpr htaylor
  simp only [Finset.sum_range_one, iteratedDeriv_zero, hzero, smul_zero, sub_zero] at htail
  refine htail.congr_fun fun n => ?_
  simp only [smul_eq_mul, div_eq_mul_inv]
  ac_rfl
