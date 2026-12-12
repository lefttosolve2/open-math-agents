import Mathlib

/-!
# 7 divides 5^(2n) - 2^(5n)

The question asks for a proof by induction that `7 ∣ 5^(2n) - 2^(5n)`.
Formalized here: that divisibility in the integers for every `n`.

Source: https://math.stackexchange.com/questions/344906
-/

namespace OMA.S_mse_344906

theorem main : ∀ n : ℕ, (7 : ℤ) ∣ 5 ^ (2 * n) - 2 ^ (5 * n) := by
  sorry

end OMA.S_mse_344906
