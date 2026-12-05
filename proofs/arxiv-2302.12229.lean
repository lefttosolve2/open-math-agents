import OMAStatements.S_arxiv_2302_12229

open OMA.S_arxiv_2302_12229

namespace OMA.P_arxiv_2302_12229
end OMA.P_arxiv_2302_12229

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_12229.main := by
  intro Ω _ μ _ Y hfinite
  have hA := analyticOnNhd_complexMGF (X := Y) (μ := μ)
  have hSo : IsOpen {z : ℂ | z.re ∈ interior (integrableExpSet Y μ)} :=
    isOpen_interior.preimage Complex.continuous_re
  have h0S : (0:ℂ) ∈ {z : ℂ | z.re ∈ interior (integrableExpSet Y μ)} := by
    show (0:ℂ).re ∈ interior (integrableExpSet Y μ)
    rw [Complex.zero_re]; exact hfinite
  have hcont := hA.continuousOn
  have hM0 : complexMGF Y μ 0 = 1 := by simp [complexMGF]
  have hTo := hcont.isOpen_inter_preimage hSo Complex.isOpen_slitPlane
  have h0T : (0:ℂ) ∈ {z : ℂ | z.re ∈ interior (integrableExpSet Y μ)} ∩
      complexMGF Y μ ⁻¹' Complex.slitPlane :=
    ⟨h0S, by rw [Set.mem_preimage, hM0]; exact Complex.one_mem_slitPlane⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hTo 0 h0T
  have hAn : AnalyticOnNhd ℂ (complexCGF Y μ) (Metric.ball 0 ε) := by
    intro z hz
    have hz' := hball hz
    exact (hA z hz'.1).clog hz'.2
  refine ⟨ε, hε, hAn, fun z hz => ?_⟩
  have hs := Complex.hasSum_taylorSeries_on_ball hAn.differentiableOn hz
  have h0 : complexCGF Y μ 0 = 0 := by simp [complexCGF, hM0]
  have hs' := (hasSum_nat_add_iff' 1).2 hs
  have hf : (fun n : ℕ => (iteratedDeriv (n + 1) (complexCGF Y μ) 0 / ((n + 1).factorial : ℂ)) *
      z ^ (n + 1)) = fun n : ℕ => ((n + 1).factorial : ℂ)⁻¹ • (z - 0) ^ (n + 1) •
      iteratedDeriv (n + 1) (complexCGF Y μ) 0 := by
    funext n
    simp only [sub_zero, smul_eq_mul, div_eq_mul_inv]
    ring
  have hv : complexCGF Y μ z - ∑ i ∈ Finset.range 1, ((i.factorial : ℕ) : ℂ)⁻¹ • (z - 0) ^ i •
      iteratedDeriv i (complexCGF Y μ) 0 = complexCGF Y μ z := by
    rw [Finset.sum_range_one, iteratedDeriv_zero, h0]
    simp
  rw [hv] at hs'
  rw [hf]
  exact hs'
