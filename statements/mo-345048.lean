import Mathlib

/-!
# The single-square case of decomposition into modular forms

https://mathoverflow.net/questions/345048

The question conjectures that in the single-square case the holomorphic factor is
itself a modular form of half the weight. In particular, it would obey the
translation and inversion laws with trivial multiplier.
-/

namespace OMA.S_mo_345048

open UpperHalfPlane

theorem main :
    ∀ (k : ℝ) (f : ℂ → ℂ), DifferentiableOn ℂ f upperHalfPlaneSet →
      (∀ z ∈ upperHalfPlaneSet, ‖f (z + 1)‖ ^ 2 = ‖f z‖ ^ 2) →
      (∀ z ∈ upperHalfPlaneSet, ‖f (-1 / z)‖ ^ 2 = ‖z‖ ^ k * ‖f z‖ ^ 2) →
      ∀ z ∈ upperHalfPlaneSet,
        f (z + 1) = f z ∧ f (-1 / z) = z ^ ((k : ℂ) / 2) * f z := by
  sorry

end OMA.S_mo_345048
