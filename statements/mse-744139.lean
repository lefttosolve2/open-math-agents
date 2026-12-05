import Mathlib

/-!
# 7 divides 2·8^n + 3·15^n + 2

The question asks: to prove that `7 ∣ 2·8^n + 3·15^n + 2`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/744139
-/

namespace OMA.S_mse_744139

theorem main : ∀ n : ℕ, 7 ∣ 2 * 8 ^ n + 3 * 15 ^ n + 2 := by
  sorry

end OMA.S_mse_744139
