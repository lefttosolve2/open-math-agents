import Mathlib

/-!
# Concentration of the norm of the projection of a uniform point on the sphere

Source: https://mathoverflow.net/questions/283824

Credit: Sudharsan Rajendiran

Let `x` be uniformly distributed on the unit sphere `S^(n-1)` of `ℝⁿ`, let `V` be a linear
subspace of dimension `k`, and let `P_V` be the orthogonal projection onto `V`. The asker
has seen quoted in the literature, without a proof they could find, the estimate
`P[ | ‖P_V x‖ - √(k/n) | ≤ ε ] ≥ 1 - 2 exp(-n ε² / 2)`, and asks for a proof. The answers
only discuss general concentration principles. We state the quoted estimate, for every
`n`, every subspace `V` of dimension `k` and every `ε > 0`.

Formalization conventions.
* `ℝⁿ` is `EuclideanSpace ℝ (Fin n)`; the uniform probability measure on the unit sphere is
  the surface measure `volume.toSphere`, normalised by its total mass.
* `P_V` is `V.starProjection`, the orthogonal projection viewed as a map `ℝⁿ → ℝⁿ`.
* `√(k/n)` is `Real.sqrt (k / n)` with real division.
-/

namespace OMA.S_mo_283824

open MeasureTheory

/-- The normalised surface measure of a set of points of the unit sphere of `ℝⁿ`. -/
noncomputable def unifSphere (n : ℕ) (A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) : ℝ :=
  (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real A /
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ

theorem main :
    ∀ (n k : ℕ) (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))),
      Module.finrank ℝ V = k → ∀ ε : ℝ, 0 < ε →
        1 - 2 * Real.exp (-(n * ε ^ 2) / 2) ≤
          unifSphere n {x | |‖V.starProjection (x : EuclideanSpace ℝ (Fin n))‖ -
            Real.sqrt ((k : ℝ) / n)| ≤ ε} := by
  sorry

end OMA.S_mo_283824
