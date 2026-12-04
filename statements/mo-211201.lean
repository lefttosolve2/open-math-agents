import Mathlib

/-!
# MathOverflow 211201: Equidistribution of spheres in ℝ²/ℤ²

Source: https://mathoverflow.net/questions/211201
Credit: @YevhenDiachenko0

The asker has been told that, as for spheres in a hyperbolic surface, spheres (circles) in the
torus ℝ²/ℤ² equidistribute as their radii grow, and asks why this is true.
Formalization: the torus is `UnitAddTorus (Fin 2) = Fin 2 → ℝ/ℤ` with its normalized Haar
(product) measure `volume`; the circle of radius R about c ∈ ℝ² is θ ↦ c + R (cos θ, sin θ),
projected to the torus and carrying its normalized arc-length measure dθ/(2π) on [0, 2π].
Equidistribution means: for every continuous real function f on the torus and every center c,
the circle averages of f tend to the integral of f as R → ∞.
-/

namespace OMA.S_mo_211201

open MeasureTheory Filter Topology

theorem main : ∀ (f : UnitAddTorus (Fin 2) → ℝ), Continuous f → ∀ c : Fin 2 → ℝ,
    Tendsto (fun R : ℝ => (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f (fun i => ((c i + R * ![Real.cos θ, Real.sin θ] i : ℝ) : UnitAddCircle)))
      atTop (𝓝 (∫ x, f x)) := by
  sorry

end OMA.S_mo_211201
