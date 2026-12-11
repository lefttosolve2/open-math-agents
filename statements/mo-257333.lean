import Mathlib

/-!
# The lower bound on the Euclidean shell in MathOverflow 257333

Source: https://mathoverflow.net/questions/257333 (Kevin Smith, 2016).

The question asks for a size estimate from two bounds. Its first bound is
asserted for every vector in the shell of norm asymptotic to the square root
of the dimension. In particular it must apply on the sphere of exactly that
radius. The basis vectors are the inverse adjoint images of the coordinate
vectors, as in the source. Indices start at one in the angular quotient.

We express a positive lower bound using a constant c > 0, and positive
density using a constant d > 0 independent of the dimension. The pointwise
part also covers any reading of non-sparse that requires the number of
indices to grow. It gives an obstruction before the property P is used.
-/

namespace OMA.S_mo_257333

abbrev Space (N : ℕ) := EuclideanSpace ℝ (Fin N)

noncomputable def dualDirection {N : ℕ} (M : Space N ≃L[ℝ] Space N)
    (j : Fin N) : Space N :=
  M.symm.toContinuousLinearMap.adjoint (EuclideanSpace.basisFun (Fin N) ℝ j)

noncomputable def angularScore {N : ℕ} (M : Space N ≃L[ℝ] Space N)
    (s : Space N) (j : Fin N) : ℝ :=
  Real.cos (InnerProductGeometry.angle (M s) (dualDirection M j)) ^ 2 /
    ((j.val : ℝ) + 1)

noncomputable def largeDirections {N : ℕ} (M : Space N ≃L[ℝ] Space N)
    (s : Space N) (c : ℝ) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun j => c / (N : ℝ) ^ 3 ≤ angularScore M s j)

def UniformLowerBound (M : ∀ N, Space N ≃L[ℝ] Space N) : Prop :=
  ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, 0 < N →
    ∀ s : Space N, ‖s‖ = Real.sqrt N →
      d * N ≤ ((largeDirections (M N) s c).card : ℝ)

theorem main :
    (∀ (N : ℕ) (M : Space N ≃L[ℝ] Space N) (i : Fin N) (c : ℝ), 0 < c →
      ∃ s : Space N, ‖s‖ = Real.sqrt N ∧
        (∀ j : Fin N, j ≠ i → angularScore M s j = 0) ∧
        (largeDirections M s c).card ≤ 1) ∧
    (∀ M : ∀ N, Space N ≃L[ℝ] Space N, ¬ UniformLowerBound M) := by
  sorry

end OMA.S_mo_257333
