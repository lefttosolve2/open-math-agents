import Mathlib

/-!
# The next y consecutive integers sum to y² more than the previous y

The question: if `x` is the sum of `y` consecutive integers and `z` is the sum of the next `y` integers, is `z − x = y²` always? Yes, for any starting integer `a` (not only `1`): each of the `y` terms of `z` exceeds the matching term of `x` by `y`.

Source: https://math.stackexchange.com/questions/1851508
-/

namespace OMA.S_mse_1851508

theorem main : ∀ (a : ℤ) (y : ℕ), ∑ i ∈ Finset.range y, (a + y + i) - ∑ i ∈ Finset.range y, (a + i) = (y : ℤ) ^ 2 := by
  sorry

end OMA.S_mse_1851508
