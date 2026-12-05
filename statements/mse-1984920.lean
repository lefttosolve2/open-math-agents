import Mathlib

/-!
# Sum over roots of unity is zero

The question asks: to show that the powers of a root of unity `z ≠ 1` sum to zero.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/1984920
-/

namespace OMA.S_mse_1984920

theorem main : ∀ (n : ℕ) (z : ℂ), z ^ n = 1 → z ≠ 1 → ∑ k ∈ Finset.range n, z ^ k = 0 := by
  sorry

end OMA.S_mse_1984920
