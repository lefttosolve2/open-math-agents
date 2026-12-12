import Mathlib

/-!
# For which positive n is 11n + 17 <= 2^n

The question asks for which positive integers `n` the inequality `11n + 17 ≤ 2^n` holds, and for a proof by induction.
Formalized here: for positive `n`, it holds exactly when `n ≥ 7`.

Source: https://math.stackexchange.com/questions/46734
-/

namespace OMA.S_mse_46734

theorem main : ∀ n : ℕ, 0 < n → (11 * n + 17 ≤ 2 ^ n ↔ 7 ≤ n) := by
  sorry

end OMA.S_mse_46734
