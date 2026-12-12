import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Failure of the zero-noise limit for bounded Borel drift
Source: https://mathoverflow.net/questions/439662

Take d=2, T=1 and b(x,y)=(0,g(x)). The solution is explicit: the
horizontal component is εW¹, so substitution gives the vertical one
below. No stochastic integral with random integrand is needed. The
formula is nonanticipating, and determines every solution pathwise.

Let g be the indicator of alternate annuli with radii 2^(-n²).
At scales εₙ=2^(-n²-n) every fixed nonzero x eventually samples the
n-th annulus. For any jointly measurable continuous noise starting
at zero with atomless first coordinate at positive times (in particular
a standard planar Brownian motion), we prove that the expectations of
a bounded continuous test of the terminal height have two different
subsequential limits. This precludes weak convergence on continuous
path space because evaluation at time 1 is continuous.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace OMA.S_mo_439662

noncomputable def path (g : ℝ → ℝ) (ε : ℝ) (w : ℝ → ℝ × ℝ) (t : ℝ) :=
  (ε * (w t).1, (∫ s in Ioc (0 : ℝ) t, g (ε * (w s).1)) + ε * (w t).2)

noncomputable def clip (y : ℝ) := min 1 (max 0 y)

theorem main : ∃ g : ℝ → ℝ, Measurable g ∧ (∀ x, g x ∈ Icc (0 : ℝ) 1) ∧
    (∀ ε (w : ℝ → ℝ × ℝ), Continuous w → w 0 = 0 →
      path g ε w 0 = 0 ∧ ContinuousOn (path g ε w) (Icc 0 1) ∧
      ∀ t, path g ε w t =
        (ε * (w t).1, (∫ s in Ioc (0 : ℝ) t, g (path g ε w s).1) + ε * (w t).2)) ∧
    Continuous clip ∧ (∀ y, clip y ∈ Icc (0 : ℝ) 1) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Ω → ℝ → ℝ × ℝ), Measurable (Function.uncurry W) →
      (∀ t > 0, ∀ᵐ ω ∂P, (W ω t).1 ≠ 0) →
      ¬ ∃ L : ℝ, Tendsto (fun ε => ∫ ω, clip (path g ε (W ω) 1).2 ∂P)
        (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  sorry

end OMA.S_mo_439662
