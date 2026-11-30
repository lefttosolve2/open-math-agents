import Mathlib

/-!
# Lower bound for the ratio of squared coordinate differences
For two centered orthogonal unit vectors, the ratio of the sums of pairwise
minima and maxima of squared coordinate differences is at least 1 / (2n - 1).
Ordered pairs give the same ratio as unordered pairs since the diagonal contributes zero.
Source: https://mathoverflow.net/questions/260169
-/

namespace OMA.S_mo_260169

open scoped BigOperators

theorem main :
    ∀ (n : ℕ) (f g : Fin n → ℝ),
      (∑ i, f i) = 0 →
      (∑ i, g i) = 0 →
      (∑ i, f i ^ 2) = 1 →
      (∑ i, g i ^ 2) = 1 →
      (∑ i, f i * g i) = 0 →
      (1 : ℝ) / (2 * n - 1) ≤
        (∑ i, ∑ j, min ((f i - f j) ^ 2) ((g i - g j) ^ 2)) /
        (∑ i, ∑ j, max ((f i - f j) ^ 2) ((g i - g j) ^ 2)) := by sorry

end OMA.S_mo_260169
