import Mathlib

/-!
# Energy quantization for harmonic maps from the plane to the sphere

Feng, MathOverflow 464506. https://mathoverflow.net/questions/464506

We model the sphere by the unit-norm constraint on a smooth map into Euclidean three-space.
The Laplacian is Mathlib's vector-valued Euclidean Laplacian. The squared gradient norm
is the sum of the squared norms of the derivatives along the two standard orthonormal
coordinate directions. Finite energy is integrability of this nonnegative density with
respect to Euclidean Lebesgue measure. The factor `4 * Real.pi` follows the normalization
in the question. The statement records the quantization identity for which the post asks
for an analytic proof.
-/

namespace OMA.S_mo_464506

open MeasureTheory
open scoped BigOperators ContDiff Laplacian

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Space := EuclideanSpace ℝ (Fin 3)

noncomputable def energyDensity (U : Plane → Space) (x : Plane) : ℝ :=
  ∑ i : Fin 2, ‖fderiv ℝ U x (EuclideanSpace.basisFun (Fin 2) ℝ i)‖ ^ 2

theorem main :
    ∀ U : Plane → Space, ContDiff ℝ ∞ U →
      (∀ x, ‖U x‖ = 1) →
      (∀ x, (Δ U) x + energyDensity U x • U x = 0) →
      Integrable (energyDensity U) →
      ∃ k : ℕ, (∫ x, energyDensity U x) / (4 * Real.pi) = k := by
  sorry

end OMA.S_mo_464506
