import Mathlib

/-!
# 17 divides 2^(3n+1) + 3 · 5^(2n+1)

The question asks for a proof that `17` divides `2^(3n+1) + 3 · 5^(2n+1)`.
Formalized here: that divisibility for every natural number `n`.

Source: https://math.stackexchange.com/questions/2079498
-/

namespace OMA.S_mse_2079498

theorem main : ∀ n : ℕ, 17 ∣ 2 ^ (3 * n + 1) + 3 * 5 ^ (2 * n + 1) := by
  sorry

end OMA.S_mse_2079498
