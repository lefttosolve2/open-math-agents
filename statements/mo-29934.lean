import Mathlib

/-!
# Second moment of the time-averaged geometric Brownian volatility

MathOverflow question and answer: https://mathoverflow.net/questions/29934#34491

With unit initial value and unit diffusion coefficient, the Brownian exponential
solution is v(t) = exp(W(t) - t/2). The answer computes the second moment of the
root mean square of v over a positive horizon T as (exp(T) - 1) / T.
This moment excludes the proposed lognormal law for every T > 0.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace OMA.S_mo_29934

noncomputable def rms {Ω : Type} (W : ℝ≥0 → Ω → ℝ) (T : ℝ) (ω : Ω) : ℝ :=
  Real.sqrt ((∫ t in (0 : ℝ)..T, Real.exp (W t.toNNReal ω - t / 2) ^ 2) / T)

noncomputable def proposed (T z : ℝ) : ℝ :=
  Real.exp (z * Real.sqrt (T / 3) - T / 6)

theorem main :
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : ℝ≥0 → Ω → ℝ),
      IsBrownianReal W P → Measurable (Function.uncurry W) →
      ∀ T : ℝ, 0 < T →
        (∫ ω, rms W T ω ^ 2 ∂P) = (Real.exp T - 1) / T ∧
          P.map (rms W T) ≠ (gaussianReal 0 1).map (proposed T) := by
  sorry

end OMA.S_mo_29934
