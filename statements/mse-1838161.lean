import Mathlib

/-!
# 3 + 3·5 + … + 3·5^n

The question asks: to prove by induction `3 + 3·5 + … + 3·5^n = 3(5^(n+1) − 1)/4`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/1838161
-/

namespace OMA.S_mse_1838161

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), (3 : ℚ) * 5 ^ k = 3 * (5 ^ (n + 1) - 1) / 4 := by
  sorry

end OMA.S_mse_1838161
