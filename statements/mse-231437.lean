import Mathlib

/-!
# 12 divides p^2 - 1 for every prime p > 3

For every prime `p > 3`, `12 ∣ p² - 1`.

Source: https://math.stackexchange.com/questions/231437
-/

namespace OMA.S_mse_231437

theorem main : ∀ p : ℕ, p.Prime → 3 < p → 12 ∣ p ^ 2 - 1 := by
  sorry

end OMA.S_mse_231437
