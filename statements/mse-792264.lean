import Mathlib

/-!
# 133 divides 11^(n+2) + 12^(2n+1)

The question asks for a proof that `133 ∣ 11^(n+2) + 12^(2n+1)`.
Formalized here: `∀ n : ℕ, 133 ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1)`.

Source: https://math.stackexchange.com/questions/792264
-/

namespace OMA.S_mse_792264

theorem main : ∀ n : ℕ, 133 ∣ 11 ^ (n + 2) + 12 ^ (2 * n + 1) := by
  sorry

end OMA.S_mse_792264
