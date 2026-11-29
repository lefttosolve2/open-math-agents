import Mathlib

/-!
# Sub-Gaussianity of the derivative of a random function

Source: https://mathoverflow.net/questions/163081

The question asks: if a random function `f(z)` is a sub-Gaussian random variable at a fixed
value `z = k`, is its derivative `f'(k)` (with respect to `z`) also sub-Gaussian? (The asker's
motivating example is `f(z) = cos(wz)` with `w` normally distributed.) Sub-Gaussian is taken in
the sense of a sub-Gaussian moment-generating function, Mathlib's `HasSubgaussianMGF`:
`E[exp(t X)] ≤ exp(c t² / 2)` for all real `t`.
-/

namespace OMA.S_mo_163081

open MeasureTheory ProbabilityTheory

theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω), IsProbabilityMeasure μ →
      ∀ (f : ℝ → Ω → ℝ) (k : ℝ) (c : NNReal),
        (∀ ω, Differentiable ℝ (fun z => f z ω)) →
        HasSubgaussianMGF (f k) c μ →
        ∃ c' : NNReal, HasSubgaussianMGF (fun ω => deriv (fun z => f z ω) k) c' μ := by
  sorry

end OMA.S_mo_163081
