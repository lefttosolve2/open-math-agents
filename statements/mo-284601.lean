import Mathlib

/-!
# Gaussian product and uncorrelatedness

Source: MathOverflow question mo-284601, https://mathoverflow.net/questions/284601
-- Credit: @max-otc

Claim (Aleksandr Samarin's answer): let `X` be a standard normal real random variable
and `Y` a real random variable independent of `X`, and set `η = Y * X`.
Then `η` is standard normal and uncorrelated with `X` (`Cov(η, X) = 0`) if and only if
`E[Y] = 0` and `E[exp(-(t Y)^2 / 2)] = exp(-t^2 / 2)` for every real `t`.
-/

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_284601

theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X Y : Ω → ℝ), Measurable X → Measurable Y →
      μ.map X = gaussianReal 0 1 →
      IndepFun X Y μ →
      ((μ.map (fun ω => Y ω * X ω) = gaussianReal 0 1 ∧
        (∫ ω, (Y ω * X ω) * X ω ∂μ - (∫ ω, Y ω * X ω ∂μ) * (∫ ω, X ω ∂μ)) = 0) ↔
      (Integrable Y μ ∧ (∫ ω, Y ω ∂μ) = 0 ∧
        ∀ t : ℝ, (∫ ω, Real.exp (-((t * Y ω) ^ 2 / 2)) ∂μ) =
          Real.exp (-(t ^ 2 / 2)))) := by
  sorry

end OMA.S_mo_284601
