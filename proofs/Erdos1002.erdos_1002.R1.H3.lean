import OMAReductions.R_Erdos1002_erdos_1002_R1

/-!
# Step H3 of `Erdos1002.erdos_1002.R1`: the Cauchy distribution function

For the centered Cauchy law of scale `γ = (2π)⁻¹`, the function
`g c = ((cauchyMeasure 0 γ) (Iic c)).toReal` is monotone, tends to `0` at `-∞` and to `1` at `+∞`.
Since `cauchyMeasure 0 γ` is a probability measure, `g` is its cumulative distribution function
`ProbabilityTheory.cdf` (by `ProbabilityTheory.cdf_eq_real`), and Mathlib's `monotone_cdf`,
`tendsto_cdf_atBot` and `tendsto_cdf_atTop` give the three properties. The argument works for
every scale `γ : ℝ≥0`.

Proof by Claude Opus 5.5.
-/

open Filter MeasureTheory Set
open scoped Topology NNReal

namespace E1002R1H3

/-- The distribution function of `cauchyMeasure 0 γ`, written with `toReal`, is the Mathlib `cdf`. -/
theorem cauchy_toReal_Iic_eq_cdf (γ : ℝ≥0) :
    (fun c : ℝ => ((ProbabilityTheory.cauchyMeasure 0 γ) (Iic c)).toReal) =
      ⇑(ProbabilityTheory.cdf (ProbabilityTheory.cauchyMeasure 0 γ)) := by
  funext c
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def]

/-- Monotonicity and endpoint limits of the Cauchy distribution function, for every scale. -/
theorem cauchy_cdf_props (γ : ℝ≥0) :
    Monotone (fun c : ℝ => ((ProbabilityTheory.cauchyMeasure 0 γ) (Iic c)).toReal) ∧
      Tendsto (fun c : ℝ => ((ProbabilityTheory.cauchyMeasure 0 γ) (Iic c)).toReal) atBot
        (𝓝 0) ∧
      Tendsto (fun c : ℝ => ((ProbabilityTheory.cauchyMeasure 0 γ) (Iic c)).toReal) atTop
        (𝓝 1) := by
  rw [cauchy_toReal_Iic_eq_cdf γ]
  exact ⟨ProbabilityTheory.monotone_cdf _, ProbabilityTheory.tendsto_cdf_atBot _,
    ProbabilityTheory.tendsto_cdf_atTop _⟩

end E1002R1H3

/-- Step H3 of `Erdos1002.erdos_1002.R1`. -/
theorem OMA.solution : OMA.R_Erdos1002_erdos_1002_R1.H3 := by
  unfold OMA.R_Erdos1002_erdos_1002_R1.H3
  intro γ g
  exact E1002R1H3.cauchy_cdf_props γ
