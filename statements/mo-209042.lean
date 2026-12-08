import Mathlib

/-!
# Growth speed of Brownian motion: the probability of exceeding a*sqrt(k) somewhere in [n, 2n]
Source: https://mathoverflow.net/questions/209042

The asker fixes a > 0, lets E_k = {B(k)/sqrt k > a} for a standard Brownian motion B, and asks how to
control P(E_n u E_{n+1} u ... u E_{2n}) in terms of n.

Claim below, for a genuine Brownian motion (Mathlib's `IsBrownianReal`: Brownian finite-dimensional
laws and almost surely continuous paths): for every n >= 1 the probability is squeezed between two
constants independent of n,

  P(N(0,1) > a)  <=  P(E_n u ... u E_{2n})  <=  exp(-a^2/4)  < 1.

So it neither tends to 0 nor to 1: it stays bounded away from both, uniformly in n. The lower bound is
the single event E_n (the Gaussian tail); the upper bound is the exponential maximal inequality.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace OMA.S_mo_209042

theorem main : ∀ (a : ℝ), 0 < a → ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P → ∀ n : ℕ, 1 ≤ n →
    gaussianReal 0 1 (Set.Ioi a) ≤
        P {ω | ∃ k ∈ Finset.Icc n (2 * n), a < B (k : ℝ≥0) ω / Real.sqrt (k : ℝ)} ∧
      P {ω | ∃ k ∈ Finset.Icc n (2 * n), a < B (k : ℝ≥0) ω / Real.sqrt (k : ℝ)} ≤
        ENNReal.ofReal (Real.exp (-(a ^ 2) / 4)) := by
  sorry

end OMA.S_mo_209042
