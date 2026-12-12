import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Boundary flux for a nonlinear half-line Fokker–Planck equation
Source: https://mathoverflow.net/questions/409488

We answer the mass evolution question for classical solutions. Assume
local domination of the time derivative by an integrable function and
vanishing of the spatial derivative at infinity in addition to the stated
boundary data. The spatial derivatives at zero may be one-sided.
Writing J = p_x/(1+m)² - p, the PDE says p_t = J_x. Integrating the flux
yields the ODE below, or equivalently ((1+m)³)' = -3 p_x(t,0).
It is a boundary-driven equation, not an autonomous closure in m.
We also derive monotonicity directly from positivity and the trace.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace OMA.S_mo_409488

theorem main : ∀ (p px pxx : ℝ → ℝ → ℝ),
    let m := fun t => ∫ x in Ioi (0 : ℝ), p t x
    let pt := fun t x => pxx t x / (1 + m t)^2 - px t x
    (∀ t > 0, IntegrableOn (p t) (Ioi 0)) →
    (∀ t > 0, p t 0 = 0 ∧ ∀ x > 0, 0 ≤ p t x) →
    (∀ t > 0, Tendsto (p t) atTop (𝓝 0) ∧ Tendsto (px t) atTop (𝓝 0)) →
    (∀ t > 0, HasDerivWithinAt (p t) (px t 0) (Ici 0) 0 ∧
      ContinuousWithinAt (px t) (Ici 0) 0) →
    (∀ t > 0, ∀ x > 0, HasDerivAt (p t) (px t x) x ∧ HasDerivAt (px t) (pxx t x) x) →
    (∀ t > 0, ∀ x > 0, HasDerivAt (fun s => p s x) (pt t x) t) →
    (∀ t > 0, AEStronglyMeasurable (pt t) (volume.restrict (Ioi 0))) →
    (∀ t > 0, ∃ U ∈ 𝓝 t, ∃ b : ℝ → ℝ, IntegrableOn b (Ioi 0) ∧
      ∀ s ∈ U, ∀ x > 0, ‖pt s x‖ ≤ b x) →
    (∀ t > 0, HasDerivAt m (-(px t 0) / (1 + m t)^2) t ∧
      HasDerivAt (fun s => (1 + m s)^3) (-3 * px t 0) t) ∧
    AntitoneOn m (Ioi 0) := by
  sorry

end OMA.S_mo_409488
