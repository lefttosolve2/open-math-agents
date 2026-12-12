import Mathlib

/-!
# Atiyah's paper on complex structures on `S^6`

Source: https://mathoverflow.net/questions/253577
Credit: @markbentzjr

The MathOverflow post concerns Atiyah's claimed proof of non-existence of a complex structure on
the 6-sphere. The underlying open question is the Hopf problem: does the round smooth 6-sphere
admit the structure of a complex manifold? The statement below is the positive existence
proposition; proving it answers the question positively, while disproving it answers the question
negatively.

## Conventions

* `roundSixSphere` is the unit sphere in `EuclideanSpace ℝ (Fin 7)`, with its subspace topology
  and its standard stereographic smooth structure supplied by Mathlib.
* A complex structure is a charted-space structure modelled on `EuclideanSpace ℂ (Fin 3)` whose
  coordinate changes are `C^1` over `ℂ`, expressed by Mathlib's `IsManifold` with the identity
  model with corners. Over `ℂ`, these are holomorphic coordinate changes. Since the real dimension
  of the sphere is 6, the complex dimension is fixed to be 3.
* Merely putting a holomorphic atlas on the topological sphere would not record that it belongs to
  the smooth structure of the round sphere. The second conjunct therefore requires the underlying
  real smooth structure of the holomorphic atlas to be diffeomorphic, as a smooth real manifold,
  to the round sphere. This is enough for the existence question: pulling the holomorphic atlas
  back along such a diffeomorphism gives a complex structure compatible with the round smooth
  structure. The realification uses the canonical real normed-space structure on
  `EuclideanSpace ℂ (Fin 3)`.
* The diffeomorphism has regularity `∞` in Mathlib's smoothness type `ℕ∞ω`.
-/

namespace OMA.S_mo_253577

open scoped ContDiff

/-- The round unit 6-sphere, as a subtype of Euclidean space. -/
abbrev roundSixSphere : Set (EuclideanSpace ℝ (Fin 7)) :=
  Metric.sphere 0 1

/-- The positive form of the Hopf problem: the round smooth 6-sphere admits a complex-manifold
structure. -/
def AdmitsComplexStructure : Prop :=
  ∃ atlas : ChartedSpace (EuclideanSpace ℂ (Fin 3)) roundSixSphere,
    letI := atlas
    IsManifold (modelWithCornersSelf ℂ (EuclideanSpace ℂ (Fin 3))) 1 roundSixSphere ∧
      Nonempty
        (Diffeomorph
          (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 6)))
          (modelWithCornersSelf ℝ (EuclideanSpace ℂ (Fin 3)))
          roundSixSphere roundSixSphere ∞)

/-- Does the round smooth 6-sphere admit a complex structure? -/
theorem main : AdmitsComplexStructure := by
  sorry

end OMA.S_mo_253577
