import Mathlib

/-!
# 13 divides 3^(n+1) + 3^n + 3^(n-1)

The question asks for a proof that `13 ∣ 3^(n+1) + 3^n + 3^(n-1)`.
Formalized here: for every natural number `n ≥ 1`, that divisibility.

Source: https://math.stackexchange.com/questions/1038109
-/

namespace OMA.S_mse_1038109

theorem main : ∀ n : ℕ, 1 ≤ n → 13 ∣ 3 ^ (n + 1) + 3 ^ n + 3 ^ (n - 1) := by
  sorry

end OMA.S_mse_1038109
