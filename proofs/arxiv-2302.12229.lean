import OMAStatements.S_arxiv_2302_12229

/-!
# Proof of Lemma 1 and Equation (35) of Domingo-Enrich & Pooladian (arXiv:2302.12229)

Since `0` lies in the interior of `integrableExpSet Y μ`, `complexMGF Y μ` is
analytic on an open ball `Metric.ball 0 δ` around `0` in `ℂ` and equals `1` at `0`.
By continuity at `0`, there exists `0 < ε ≤ δ` such that `‖complexMGF Y μ z - 1‖ < 1`
on `Metric.ball 0 ε`, keeping `complexMGF Y μ z` in `Complex.slitPlane`.
Composing with `Complex.analyticAt_log` gives `AnalyticOnNhd ℂ (complexCGF Y μ)` on
`Metric.ball 0 ε`, and `Complex.hasSum_taylorSeries_on_ball` together with
`complexCGF Y μ 0 = 0` yields the desired cumulant series.
-/

open MeasureTheory ProbabilityTheory

namespace OMA.P_arxiv_2302_12229

open OMA.S_arxiv_2302_12229

private lemma complexMGF_zero_eq_one {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → ℝ) :
    complexMGF Y μ 0 = 1 := by
  simp [complexMGF, measureReal_def]

end OMA.P_arxiv_2302_12229

open OMA.S_arxiv_2302_12229 OMA.P_arxiv_2302_12229

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_12229.main := by
  intro Ω _ μ _ Y hfinite
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_interior 0 hfinite
  have hMGF_cont : ContinuousAt (complexMGF Y μ) 0 :=
    (analyticAt_complexMGF hfinite).continuousAt
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.continuousAt_iff.mp hMGF_cont 1 zero_lt_one
  have hdiff_mgf : DifferentiableOn ℂ (complexMGF Y μ) (Metric.ball 0 (min δ r)) := by
    intro z hz
    have hz_mem := Metric.mem_ball.mp hz
    have hz_re : z.re ∈ interior (integrableExpSet Y μ) := by
      refine hδ_sub (Metric.mem_ball.mpr ?_)
      rw [Real.dist_eq, sub_zero]
      calc
        |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
        _ < min δ r := by simpa [Complex.dist_eq, sub_zero] using hz_mem
        _ ≤ δ := min_le_left δ r
    exact (analyticAt_complexMGF hz_re).differentiableAt.differentiableWithinAt
  have hslit : ∀ z ∈ Metric.ball (0 : ℂ) (min δ r), complexMGF Y μ z ∈ Complex.slitPlane := by
    intro z hz
    have hnear : dist (complexMGF Y μ z) (complexMGF Y μ 0) < 1 :=
      hr_sub (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_right δ r))
    rw [complexMGF_zero_eq_one] at hnear
    have hre_pos : 0 < (complexMGF Y μ z).re := by
      have habs : |(1 : ℝ) - (complexMGF Y μ z).re| < 1 := by
        calc
          |(1 : ℝ) - (complexMGF Y μ z).re|
              = |(1 - complexMGF Y μ z).re| := by simp
          _ ≤ ‖1 - complexMGF Y μ z‖ := Complex.abs_re_le_norm _
          _ = dist (complexMGF Y μ z) 1 := by rw [dist_comm, Complex.dist_eq]
          _ < 1 := hnear
      linarith [(abs_lt.mp habs).2]
    exact Complex.mem_slitPlane_iff.mpr (Or.inl hre_pos)
  have hana : AnalyticOnNhd ℂ (complexCGF Y μ) (Metric.ball 0 (min δ r)) :=
    (hdiff_mgf.clog hslit).analyticOnNhd Metric.isOpen_ball
  refine ⟨min δ r, lt_min hδ_pos hr_pos, hana, ?_⟩
  intro z hz
  have hsum := Complex.hasSum_taylorSeries_on_ball hana.differentiableOn hz
  let g : ℕ → ℂ := fun n =>
    ((n.factorial : ℂ))⁻¹ • (z - 0) ^ n • iteratedDeriv n (complexCGF Y μ) 0
  have hsum' : HasSum g (complexCGF Y μ z) := hsum
  have hshift := (hasSum_nat_add_iff' 1).mpr hsum'
  have h0 : complexCGF Y μ 0 = 0 := by
    simp [complexCGF, complexMGF_zero_eq_one]
  have hterm0 : (Finset.range 1).sum g = 0 := by
    simp [g, h0]
  rw [hterm0, sub_zero] at hshift
  have hfun : (fun n : ℕ =>
      (iteratedDeriv (n + 1) (complexCGF Y μ) 0 / ((n + 1).factorial : ℂ)) * z ^ (n + 1)) =
      fun n : ℕ => g (n + 1) := by
    ext n
    dsimp only [g]
    simp only [sub_zero, smul_eq_mul, div_eq_inv_mul]
    ring
  rw [hfun]
  exact hshift
