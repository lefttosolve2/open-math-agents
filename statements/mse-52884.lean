import Mathlib

/-!
# If m > n then a^{2ⁿ} + 1 divides a^{2ᵐ} − 1

The question asks how to show that if `m > n` and `a` is a positive integer, then `a^{2ⁿ} + 1 ∣ a^{2ᵐ} − 1`.
Formalized here for every integer `a`.

Source: https://math.stackexchange.com/questions/52884
-/

namespace OMA.S_mse_52884

theorem main : ∀ (a : ℤ) (m n : ℕ), n < m → a ^ (2 ^ n) + 1 ∣ a ^ (2 ^ m) - 1 := by
  sorry

end OMA.S_mse_52884
