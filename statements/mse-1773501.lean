import Mathlib

/-!
# 2 + 5 + 8 + ⋯ + (9n − 1) = 3n(9n + 1)/2

The question asks to prove by induction that `2 + 5 + 8 + 11 + ⋯ + (9n − 1) = 3n(9n + 1)/2` for `n ≥ 1`.
Formalized here over the naturals: the `3n` terms are `3i + 2` for `i ∈ range (3n)`, and the right side uses natural division (it is exact).

Source: https://math.stackexchange.com/questions/1773501
-/

namespace OMA.S_mse_1773501

theorem main : ∀ n : ℕ, 1 ≤ n → ∑ i ∈ Finset.range (3 * n), (3 * i + 2) = 3 * n * (9 * n + 1) / 2 := by
  sorry

end OMA.S_mse_1773501
