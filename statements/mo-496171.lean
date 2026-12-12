import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-!
# The exterior sign in a fractional Green identity
Source: https://mathoverflow.net/questions/496171
Convention: Dipierro, Ros-Oton, Valdinoci, Nonlocal problems with Neumann
boundary conditions, https://arxiv.org/abs/1407.3313. For the actual
Green and Poisson kernels in a ball see Bucur, https://arxiv.org/abs/1502.06468.

Fix the pole x, let μ and ν be Lebesgue measure on Ω and its exterior
respectively and let g(z) = G(x,z) ≥ 0 be the Dirichlet Green function.
In particular g is zero outside. The whole-space Riesz kernel in the
post does not have this property. Use exponent a = n+2s and constant
c = c(n,s)>0. With the outward convention Nₛu(y) integrates u(y)−u(z)
over z in Ω. Thus NₛG on the exterior is flux below.

The proposed identity already fails in a ball for f identically one:
the left side is −1, whereas the proposed exterior integral is
∫ −NₛG ≥ 0. With the opposite convention change the sign accordingly.
For an exterior point at positive distance d we also give a bound
in terms of the Green mass.

Finally we derive the corrected identity for admissible data. h is
(−Δ)ˢf in Ω and v = f(x). The input for v is just inversion of the
zero-exterior problem on f 1Ω, whose source in Ω equals h plus
the exterior integral in the formula. Apply Fubini to move this
source to the exterior. We specify integrability since mere interior
smoothness alone does not control exterior growth or boundary behavior.
-/

open MeasureTheory
namespace OMA.S_mo_496171

noncomputable def flux {X : Type} [MeasurableSpace X] [MetricSpace X]
    (μ : Measure X) (g : X → ℝ) (c a : ℝ) (y : X) :=
  -(∫ z, g z * c / dist z y ^ a ∂μ)

theorem main : ∀ {X : Type} [MeasurableSpace X] [MetricSpace X]
    (μ ν : Measure X) [SFinite μ] [SFinite ν] (g : X → ℝ) (c a : ℝ),
    0 < c → 0 < a → (∀ᵐ z ∂μ, 0 ≤ g z) → Integrable g μ →
    ((-1 : ℝ) ≠ ∫ y, -flux μ g c a y ∂ν) ∧
    (∀ y : X, ∀ d > (0:ℝ), (∀ᵐ z ∂μ, d ≤ dist z y) →
      Integrable (fun z => g z * c / dist z y ^ a) μ →
      |flux μ g c a y| ≤ (∫ z, g z ∂μ) * c / d ^ a) ∧
    ∀ (f h : X → ℝ) (v : ℝ),
      Integrable (fun z => g z * h z) μ →
      Integrable (fun p : X × X => g p.1 * c / dist p.1 p.2 ^ a * f p.2) (μ.prod ν) →
      v = (∫ z, g z * (h z + ∫ y, c / dist z y ^ a * f y ∂ν) ∂μ) →
      (∫ z, g z * h z ∂μ) - v = ∫ y, f y * flux μ g c a y ∂ν := by
  sorry

end OMA.S_mo_496171
