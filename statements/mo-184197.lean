import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Treating Hurst-zero increments as ordinary small time steps
Source: https://mathoverflow.net/questions/184197
See Jean Duchon's warning at https://mathoverflow.net/a/214429 and the
noise-only statement proposal in https://github.com/lefttosolve2/open-math-agents/pull/257772.

The usual fractional Brownian increment variance |h|^(2H) at H = 0 gives
unit variance for every nonzero step. At any time and along any shrinking
positive steps, D denotes those Gaussian increments, c ≠ 0 their coefficient,
R the remaining drift and white-noise increment, and V the numerical step.
Any ordinary continuous-step method with V → 0 in probability fails even
one-step consistency in probability when R → 0 in probability. We give
a nonvanishing Gaussian lower bound at every mesh, with no independence
or coupling assumptions. V = 0 also rules out stochastic continuity of
the proposed solution. This concerns the literal H = 0 increment model,
not band-limited approximations or distribution-valued log noise.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace OMA.S_mo_184197

noncomputable def tail {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (c : ℝ) (Y : Ω → ℝ) : ℝ≥0∞ := P {ω | |c| / 3 ≤ |Y ω|}

theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D R V : ℕ → Ω → ℝ) (c : ℝ),
    c ≠ 0 → (∀ n, HasLaw (D n) (gaussianReal 0 1) P) →
    let error := fun n ω => R n ω + c * D n ω - V n ω
    let q := gaussianReal 0 1 {x : ℝ | 1 ≤ |x|}
    0 < q ∧ (∀ n, q ≤ tail P c (error n) + tail P c (R n) + tail P c (V n)) ∧
      (TendstoInMeasure P R atTop 0 → TendstoInMeasure P V atTop 0 →
        ¬ TendstoInMeasure P error atTop 0) := by
  sorry

end OMA.S_mo_184197
