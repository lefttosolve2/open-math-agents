import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Support of a measure with characteristic functional continuous in Lᵖ, 1 ≤ p < 2

Source: https://mathoverflow.net/questions/199039

The probability law is on the real tempered distributions, with the sigma algebra generated
by evaluation on real Schwartz functions. Its characteristic functional admits a continuous
extension to Lᵖ of Lebesgue measure.

The support conclusion is that the law gives mass one to the weighted Sobolev space
of order `-s` and weight `(1 + x²)^(-r/2)`, for every `s > 1/2` and `r * p > 1`.
Membership is expressed by boundedness on Schwartz tests for the dual norm
`‖(1 + ξ²)^(s/2) 𝓕[(1 + x²)^(r/2) f]‖₂`. Thus the spatial weight acts on the
distribution before the negative-order Bessel potential.
-/

namespace OMA.S_mo_199039

open MeasureTheory FourierTransform
open scoped SchwartzMap ENNReal

noncomputable section

abbrev Test := 𝓢(ℝ, ℝ)

def RealTempered := Test →L[ℝ] ℝ

instance : CoeFun RealTempered (fun _ ↦ Test → ℝ) :=
  ⟨fun u ↦ (show Test →L[ℝ] ℝ from u)⟩

instance : MeasurableSpace RealTempered :=
  ⨆ f : Test, (borel ℝ).comap (fun u : RealTempered ↦ u f)

def characteristic (μ : Measure RealTempered) (f : Test) : ℂ :=
  ∫ u, Complex.exp ((u f : ℂ) * Complex.I) ∂μ

def weight (r : ℝ) (x : ℝ) : ℝ :=
  (1 + ‖x‖ ^ 2) ^ (r / 2)

def weightedTest (r : ℝ) : Test →L[ℝ] Test :=
  SchwartzMap.smulLeftCLM ℝ (weight r)

def frequencyWeight (s : ℝ) : 𝓢(ℝ, ℂ) →L[ℝ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (weight s)

def sobolevTest (s r : ℝ) : Test →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
  (SchwartzMap.toLpCLM ℝ ℂ 2 volume).comp
    ((frequencyWeight s).comp ((SchwartzMap.fourierTransformCLM ℝ).comp
      ((SchwartzMap.postcompCLM Complex.ofRealCLM).comp (weightedTest r))))

def weightedSobolev (s r : ℝ) : Set RealTempered :=
  {u | ∃ C : ℝ, ∀ f : Test, ‖u f‖ ≤ C * ‖sobolevTest s r f‖}

theorem main :
    ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p < 2 →
    ∀ (μ : Measure RealTempered) [IsProbabilityMeasure μ],
    (∃ χ : Lp ℝ p (volume : Measure ℝ) → ℂ,
      Continuous χ ∧ ∀ f : Test, χ (f.toLp p volume) = characteristic μ f) →
    ∀ (s r : ℝ), 1 / 2 < s → 1 < r * p.toReal →
      μ (weightedSobolev s r) = 1 := by sorry

end

end OMA.S_mo_199039
