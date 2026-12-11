import Mathlib

/-!
# 1920 divides p⁴ − 10p² + 9 for every prime p > 6

The question asks to prove that `1920 ∣ p⁴ − 10p² + 9` whenever `p > 6` is prime.
Formalized here over the integers for a natural prime `p > 6`.

Source: https://math.stackexchange.com/questions/4113276
-/

namespace OMA.S_mse_4113276

theorem main : ∀ p : ℕ, p.Prime → 6 < p → (1920 : ℤ) ∣ (p : ℤ) ^ 4 - 10 * (p : ℤ) ^ 2 + 9 := by
  sorry

end OMA.S_mse_4113276
