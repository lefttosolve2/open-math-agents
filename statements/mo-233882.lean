import Mathlib

/-!
# Distance to the level sets of an almost linear function
Source: https://mathoverflow.net/questions/233882

The proposed lemma asks for small measure of bad pairs in the unit ball when the
integrated gradient-length defect and squared Hessian norm are small. It is
false in Euclidean dimension five. Add a smooth bump of fixed height and small
support to a coordinate function. Both integrals tend to zero as the support
shrinks, but the bump has nearby representatives of a fixed range of levels.

The derivative operator norm here is the Euclidean gradient length, and
`hessSq` sums the squares of the Hessian entries in the standard orthonormal
basis. `badPairs` uses the two unit balls and the level set restricted to the
radius-`R` ball. The counterexample works for any `R ≥ 2`, which includes the
larger-ball option in the post. The supplied comments give no answer.
-/

namespace OMA.S_mo_233882

open MeasureTheory Metric
open scoped BigOperators ENNReal ContDiff

abbrev Space := EuclideanSpace ℝ (Fin 5)

noncomputable def hessSq (u : Space → ℝ) (x : Space) : ℝ :=
  ∑ i : Fin 5, ∑ j : Fin 5,
    (iteratedFDeriv ℝ 2 u x (fun k => EuclideanSpace.single (if k = 0 then i else j) 1)) ^ 2

noncomputable def badPairs (u : Space → ℝ) (R ε : ℝ) : Set (Space × Space) :=
  {p | p.1 ∈ ball 0 1 ∧ p.2 ∈ ball 0 1 ∧
    ε < abs (abs (u p.2 - u p.1) - infDist p.2 {z ∈ ball 0 R | u z = u p.1})}

theorem main :
    ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η → ∀ R : ℝ, 2 ≤ R →
      ∃ u : Space → ℝ, ContDiff ℝ ∞ u ∧
        (∫ x in ball (0 : Space) R, |‖fderiv ℝ u x‖ ^ 2 - 1|) ≤ η ∧
        (∫ x in ball (0 : Space) R, hessSq u x) ≤ η ∧
        ENNReal.ofReal ε ≤ volume (badPairs u R ε) := by
  sorry

end OMA.S_mo_233882
