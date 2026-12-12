import Mathlib

/-!
# Squaring an odd number k - 2 times gives 1 modulo 2^k

The question asks to show that squaring any odd number `k - 2` times produces `1` modulo `2^k`.
Formalized here for an odd integer `a` and `k ≥ 3`: `2^k` divides `a^(2^(k-2)) - 1`.

Source: https://math.stackexchange.com/questions/520194
-/

namespace OMA.S_mse_520194

theorem main : ∀ (a : ℤ) (k : ℕ), Odd a → 3 ≤ k → (2 : ℤ) ^ k ∣ a ^ (2 ^ (k - 2)) - 1 := by
  sorry

end OMA.S_mse_520194
