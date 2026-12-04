import OMAStatements.S_arxiv_2302_12229

open MeasureTheory ProbabilityTheory Set OMA.S_arxiv_2302_12229
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_12229.main := by
  intro Ω _ μ _ Y hfinite
  let f := complexCGF Y μ
  have hm : complexMGF Y μ 0 = 1 := by simp [complexMGF]
  have hmgf : AnalyticAt ℂ (complexMGF Y μ) 0 :=
    analyticAt_complexMGF (by simpa using hfinite)
  have hf : AnalyticAt ℂ f 0 := hmgf.clog (by rw [hm]; exact Complex.one_mem_slitPlane)
  have hzero : f 0 = 0 := by simp [f,complexCGF,hm]
  obtain ⟨r,hr⟩ := hf.hasFPowerSeriesAt
  obtain ⟨a,ha,har⟩ := exists_between hr.r_pos
  have hatop : a ≠ ⊤ := ne_top_of_lt har
  have hball : Metric.ball (0 : ℂ) a.toReal ⊆ Metric.eball 0 r := by
    rw [← Metric.eball_ofReal,ENNReal.ofReal_toReal hatop]
    exact Metric.eball_subset_eball har.le
  refine ⟨a.toReal,ENNReal.toReal_pos (ne_of_gt ha) hatop,hr.analyticOnNhd.mono hball,?_⟩
  intro z hz
  have hs := hr.hasSum (y := z) (by simpa using hball hz)
  have ht : HasSum (fun n : ℕ => (iteratedDeriv n f 0 / (n.factorial : ℂ))*z^n) (f z) := by
    simpa only [zero_add,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul] using hs
  simpa [Finset.sum_range_one,hzero] using (hasSum_nat_add_iff' 1).mpr ht
