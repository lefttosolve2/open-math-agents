import OMAStatements.S_arxiv_2302_12229

/-!
# The Taylor series of the complex cumulant generating function
Credit: @Oceanswave

At zero the moment generating function equals one. Its logarithm is
therefore analytic on a ball about zero. Its constant term vanishes,
so the Taylor series starts with the first cumulant.
-/
open MeasureTheory ProbabilityTheory OMA.S_arxiv_2302_12229

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_12229.main := by
  intro Ω _ μ _ Y hfinite
  have hmg : AnalyticAt ℂ (complexMGF Y μ) 0 :=
    analyticAt_complexMGF (by simpa using hfinite)
  have hone : complexMGF Y μ 0 = 1 := by simp [complexMGF]
  have hzero : complexCGF Y μ 0 = 0 := by simp [complexCGF,hone]
  have ha : AnalyticAt ℂ (complexCGF Y μ) 0 := hmg.clog (by simp [hone])
  obtain ⟨r,hr,han⟩ := Metric.mem_nhds_iff.mp ha.eventually_analyticAt
  have hball : AnalyticOnNhd ℂ (complexCGF Y μ) (Metric.ball 0 r) := fun _ hz => han hz
  refine ⟨r,hr,hball,?_⟩
  intro z hz
  let term (n : ℕ) := iteratedDeriv n (complexCGF Y μ) 0 / (n.factorial : ℂ) * z^n
  have hs : HasSum term (complexCGF Y μ z) := by
    simpa [term,smul_eq_mul,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using
      Complex.hasSum_taylorSeries_on_ball hball.differentiableOn hz
  have hhead : term 0 = 0 := by simp [term,hzero]
  exact (hasSum_nat_add_iff 1 (f := term)).mpr (by simpa [hhead] using hs)
