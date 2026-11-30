import Mathlib

/-!
# Linear change of space-time for deterministic white-noise integrals

https://mathoverflow.net/questions/48114

The deterministic white-noise integral is represented by its isometry from
Lebesgue L² to random variables in L². On the plane, the change of variables
preserves the second moment with the square root of the absolute Jacobian.
This applies to sets and images in the space-time half-plane.
-/

open MeasureTheory Set

namespace OMA.S_mo_48114

abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure Plane) →ₗᵢ[ℝ] Lp ℝ 2 P)
    (φ : Plane ≃L[ℝ] Plane) (U : Set Plane) (hU : MeasurableSet U)
    (ξ : Plane → ℝ)
    (himage : MemLp ((φ '' U).indicator ξ) 2 volume)
    (hsource : MemLp (U.indicator
      (fun x ↦ Real.sqrt |φ.toLinearEquiv.toLinearMap.det| * ξ (φ x))) 2 volume),
    ‖W (himage.toLp _)‖ ^ 2 = ‖W (hsource.toLp _)‖ ^ 2 := by
  sorry

end OMA.S_mo_48114
