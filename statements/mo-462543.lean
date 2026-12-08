import Mathlib

/-!
# Pointwise-product group of maps S^n -> S^3 is abelian
Source: https://mathoverflow.net/questions/462543
The asker considers homotopy classes g(X, S^3) of maps X -> S^3, with the group operation induced by
the Lie group multiplication of S^3 (unit quaternions), and asks whether g(S^n, S^3) can be non-abelian.
Claim: it cannot.  For every n and all continuous maps f g : S^n -> S^3 into the unit quaternions, the
pointwise products f * g and g * f are homotopic, i.e. the group of homotopy classes is commutative.
-/

namespace OMA.S_mo_462543

open scoped Quaternion

theorem main : ∀ (n : ℕ)
    (f g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, Metric.sphere (0 : ℍ[ℝ]) 1)),
    (f * g).Homotopic (g * f) := by
  sorry

end OMA.S_mo_462543
