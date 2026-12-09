import Mathlib

/-!
# Image of the L1 ball under a matrix, in terms of singular values
Source: https://mathoverflow.net/questions/17384
The asker wants to describe the image `A B_1` of the unit `l^1` ball under a square matrix `A`
in terms of the singular values of `A`. Singular values `s_i = sqrt (lambda_i)` are the square
roots of the eigenvalues of `Aᵀ A`. The claim: `A B_1` lies in the Euclidean ball of radius `s_max`
(the largest singular value) and contains the Euclidean ball of radius `s_min / sqrt n`
(the smallest singular value over `sqrt n`); i.e. the image of the `l^1` ball is sandwiched
between the singular-value ellipsoid `A B_2` and its `1/sqrt n` multiple.
Both statements are quantified over all radii `r` that are bounded by the singular values.
-/

namespace OMA.S_mo_17384

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hH : (A.transpose * A).IsHermitian),
    (∀ r : ℝ, 0 ≤ r → (∀ i, Real.sqrt (hH.eigenvalues i) ≤ r) →
      ∀ x : Fin n → ℝ, ∑ i, |x i| ≤ 1 → Real.sqrt (∑ j, (A.mulVec x j) ^ 2) ≤ r) ∧
    (∀ r : ℝ, 0 ≤ r → (∀ i, r * Real.sqrt n ≤ Real.sqrt (hH.eigenvalues i)) →
      ∀ y : Fin n → ℝ, Real.sqrt (∑ j, y j ^ 2) ≤ r →
        ∃ x : Fin n → ℝ, ∑ i, |x i| ≤ 1 ∧ A.mulVec x = y) := by
  sorry

end OMA.S_mo_17384
