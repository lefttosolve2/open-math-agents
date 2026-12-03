import Mathlib

/-!
# The geometric sum formula

The question asks for a proof of `∑_{i=0}^n a^i = (1 - a^(n+1))/(1 - a)` for `a ≠ 1`.
Formalized here: that identity in the rationals.

Source: https://math.stackexchange.com/questions/208944
-/

namespace OMA.S_mse_208944

theorem main : ∀ a : ℚ, a ≠ 1 → ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), a ^ i = (1 - a ^ (n + 1)) / (1 - a) := by
  sorry

end OMA.S_mse_208944
