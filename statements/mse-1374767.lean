import Mathlib

/-!
# 1·3 + 3·5 + ⋯ + (2n-1)(2n+1) = n(4n² + 6n - 1)/3

The question asks to prove by induction that `1·3 + 3·5 + 5·7 + ⋯ + (2n-1)(2n+1) = n(4n² + 6n - 1)/3`. Formalized over `ℚ`.

Source: https://math.stackexchange.com/questions/1374767
-/

namespace OMA.S_mse_1374767

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (2 * (k : ℚ) - 1) * (2 * (k : ℚ) + 1) = (n : ℚ) * (4 * (n : ℚ) ^ 2 + 6 * (n : ℚ) - 1) / 3 := by
  sorry

end OMA.S_mse_1374767
