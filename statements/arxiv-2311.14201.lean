import Mathlib

/-!
# A lower bound for the SABR previsible step size

James Foster and Andraž Jelinčič,
*On the convergence of adaptive approximations for stochastic differential equations*,
Theorem D.1.
https://arxiv.org/abs/2311.14201

For Brownian motion W, log-volatility at time t is W(t) minus t/2.
The mean step size for the positive control parameter C is at least
the logarithm of one plus C times the exponential of t.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace OMA.S_arxiv_2311_14201

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P)
    (t : ℝ≥0) (C : ℝ) (hC : 0 < C),
    Real.log (1 + C * Real.exp (t : ℝ)) ≤
      ∫ ω, Real.log (1 + C * Real.exp (-2 * (W t ω - (t : ℝ) / 2))) ∂P := by
  sorry

end OMA.S_arxiv_2311_14201
