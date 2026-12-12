import Mathlib

/-!
# The maximum velocity gradient under the no-slip condition

Lozio
Source https://mathoverflow.net/questions/312273 by Bourne.

The question asks how to estimate the spatial L∞ norm of the gradient
for a two-dimensional incompressible Navier–Stokes flow on a bounded
domain with no slip. It does not specify which quantities should control
the gradient. We give two instantaneous estimates with explicit constants,
using a bound H on the spatial Hessian and either peak speed or kinetic
energy. They hold for every twice differentiable no-slip velocity field,
hence for every such time slice of the system, for arbitrary pressure
and forcing. This spatial estimate needs no vorticity boundary condition.

Norms on derivatives are induced by the Euclidean norms. A pointwise bound
controls the essential supremum. The integral is twice the kinetic energy
at unit density. No regularity or convexity of the boundary is assumed.
-/

namespace OMA.S_mo_312273

open Set MeasureTheory

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def NoSlip (Ω : Set Plane) (u : Plane → Plane) (H : ℝ) : Prop :=
  ContinuousOn u (closure Ω) ∧ (∀ x ∈ frontier Ω, u x = 0) ∧
  ∀ x ∈ Ω, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (fderiv ℝ u) x ∧
    ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ H

theorem main :
    ∀ (Ω : Set Plane), IsOpen Ω → Bornology.IsBounded Ω →
    ∀ (u : Plane → Plane) (H : ℝ), 0 < H → NoSlip Ω u H →
    ∀ x ∈ Ω,
      (∀ U : ℝ, (∀ y ∈ Ω, ‖u y‖ ≤ U) → ‖fderiv ℝ u x‖ ^ 2 ≤ 2 * H * U) ∧
      Real.pi * ‖fderiv ℝ u x‖ ^ 6 ≤ 32 * H ^ 4 * (∫ y in Ω, ‖u y‖ ^ 2) := by
  sorry

end OMA.S_mo_312273
