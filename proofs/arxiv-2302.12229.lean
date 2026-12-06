import OMAStatements.S_arxiv_2302_12229
import Mathlib

namespace OMA.P2302

open MeasureTheory ProbabilityTheory OMA.S_arxiv_2302_12229

theorem main' {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hfinite : (0 : ℝ) ∈ interior (integrableExpSet Y μ)) :
    ∃ ε : ℝ, 0 < ε ∧ AnalyticOnNhd ℂ (complexCGF Y μ) (Metric.ball 0 ε) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) ε,
        HasSum (fun n : ℕ =>
          (iteratedDeriv (n + 1) (complexCGF Y μ) 0 / ((n + 1).factorial : ℂ)) *
            z ^ (n + 1)) (complexCGF Y μ z) := by
  have h0 : complexMGF Y μ 0 = 1 := by
    simp [complexMGF]
  have hM : AnalyticAt ℂ (complexMGF Y μ) 0 := analyticAt_complexMGF (by simpa using hfinite)
  have hL : AnalyticAt ℂ (complexCGF Y μ) 0 := by
    unfold complexCGF
    exact hM.clog (by rw [h0]; exact Complex.one_mem_slitPlane)
  obtain ⟨ε, hε, han⟩ := hL.exists_ball_analyticOnNhd
  refine ⟨ε, hε, han, fun z hz => ?_⟩
  have hs := Complex.hasSum_taylorSeries_on_ball han.differentiableOn hz
  have hc0 : complexCGF Y μ 0 = 0 := by
    simp [complexCGF, h0]
  rw [← hasSum_nat_add_iff' 1] at hs
  simp only [Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, inv_one,
    sub_zero, pow_zero, iteratedDeriv_zero, hc0, smul_zero, one_smul] at hs
  refine hs.congr_fun ?_
  intro n
  simp only [sub_zero, smul_eq_mul]
  field_simp

end OMA.P2302

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_12229.main := by
  intro Ω _ μ _ Y hfinite
  exact OMA.P2302.main' μ Y hfinite
