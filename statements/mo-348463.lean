import Mathlib

/-!
# Numerical evaluation of the likelihood ratio for a scalar diffusion
Source: https://mathoverflow.net/questions/348463 (MathOverflow, 2019).

The question asks for a scheme targeting either the Radon–Nikodym derivative
or KL divergence. We target the former, for a C¹ drift v with primitive A.
For dX = v(X)dt + dW, write J for the stochastic integral of v(X) against X.
We take the Girsanov formula from the question and the Itô identity for A(X)
as hypotheses. For this transformation see Beskos and Roberts, "Exact simulation
of diffusions" (2005), https://doi.org/10.1214/105051605000000485.

The numerical rule uses only the endpoints and finitely many path evaluations.
It has a deterministic two-sided multiplicative error certificate on every grid
and converges almost surely to the Radon–Nikodym derivative. No derivative of the
sample path is required.
-/

open Filter MeasureTheory Set
open scoped Topology
namespace OMA.S_mo_348463

noncomputable def correction (v x : ℝ → ℝ) (s : ℝ) : ℝ :=
  deriv v (x s) + v (x s) ^ 2

noncomputable def estimate (A v x : ℝ → ℝ) (T : ℝ) (n : ℕ) : ℝ :=
  Real.exp (A (x T) - A (x 0) -
    ((T / n) * ∑ i ∈ Finset.range n, correction v x (i * (T / n))) / 2)

theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (P W : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure W] (T : ℝ), 0 < T →
    ∀ (A v : ℝ → ℝ), (∀ x, HasDerivAt A (v x) x) → ContDiff ℝ 1 v →
    ∀ (X : Ω → ℝ → ℝ) (J : Ω → ℝ),
    (∀ᵐ ω ∂W, Continuous (X ω)) →
    (∀ᵐ ω ∂W, (P.rnDeriv W ω).toReal =
      Real.exp (J ω - (∫ s in (0 : ℝ)..T, v (X ω s) ^ 2) / 2)) →
    (∀ᵐ ω ∂W, A (X ω T) - A (X ω 0) =
      J ω + (∫ s in (0 : ℝ)..T, deriv v (X ω s)) / 2) →
    ∀ᵐ ω ∂W,
      Tendsto (estimate A v (X ω) T) atTop (𝓝 (P.rnDeriv W ω).toReal) ∧
      ∀ (n : ℕ), 0 < n → ∀ ε : ℝ,
        (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, |s - t| ≤ T / n →
          |correction v (X ω) s - correction v (X ω) t| ≤ ε) →
        (P.rnDeriv W ω).toReal * Real.exp (-(T * ε / 2)) ≤ estimate A v (X ω) T n ∧
        estimate A v (X ω) T n ≤ (P.rnDeriv W ω).toReal * Real.exp (T * ε / 2) := by
  sorry

end OMA.S_mo_348463
