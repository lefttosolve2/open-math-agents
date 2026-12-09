import Mathlib

/-!
# A moment identity for the stationary law of X_{n+1} = X_n - Phi(alpha X_n) + W_{n+1}
Source: https://mathoverflow.net/questions/160648

The asker considers `X_{n+1} = F(X_n) + W_{n+1}` with `F(x) = x - Phi(alpha x)`, `Phi` the standard
normal CDF, `W_n` i.i.d. Bernoulli(p), and asks for the stationary distribution, "or at least some
moments of it".  Given `X_n = x`, the next state is `F x` with probability `1-p` and `F x + 1` with
probability `p`; so a probability measure `mu` is stationary iff
`mu = (1-p) * (F_* mu) + p * ((F+1)_* mu)`.

The claim: every stationary law with a finite first moment satisfies the exact identity
`E[Phi(alpha X)] = p` (here `alpha` is an arbitrary real constant, `0 <= p <= 1`).
-/

namespace OMA.S_mo_160648

open MeasureTheory ProbabilityTheory

theorem main : ∀ (α p : ℝ), 0 ≤ p → p ≤ 1 →
    ∀ (μ : Measure ℝ), IsProbabilityMeasure μ → Integrable (fun x : ℝ => x) μ →
    μ = ENNReal.ofReal (1 - p) • μ.map (fun x : ℝ => x - cdf (gaussianReal 0 1) (α * x)) +
        ENNReal.ofReal p • μ.map (fun x : ℝ => x - cdf (gaussianReal 0 1) (α * x) + 1) →
    ∫ x, cdf (gaussianReal 0 1) (α * x) ∂μ = p := by
  sorry

end OMA.S_mo_160648
