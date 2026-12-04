import Mathlib

/-!
# sum_(j=0)^n (-1/2)^j = (2^(n+1) + (-1)^n)/(3 * 2^n)

The question asks to prove that `∑_{j=0}^{n} (-1/2)^j = (2^{n+1} + (-1)^n)/(3 × 2^n)` whenever `n` is a nonnegative integer.
Formalized here for natural `n`, in the rationals.

Source: https://math.stackexchange.com/questions/311709
-/

namespace OMA.S_mse_311709

theorem main : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), (-1 / 2 : ℚ) ^ j = (2 ^ (n + 1) + (-1) ^ n) / (3 * 2 ^ n) := by
  sorry

end OMA.S_mse_311709
