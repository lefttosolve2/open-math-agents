import Mathlib

/-!
# 4^m > 2m² + 5m for m ≥ 3

The question asks: to show `4^m > 2m² + 5m` for `m ≥ 3` by induction.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/1181932
-/

namespace OMA.S_mse_1181932

theorem main : ∀ m : ℕ, 3 ≤ m → 2 * m ^ 2 + 5 * m < 4 ^ m := by
  sorry

end OMA.S_mse_1181932
