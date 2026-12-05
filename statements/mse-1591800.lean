import Mathlib

/-!
# (1/a + 1)(1/b + 1)(1/c + 1) >= 64 when a + b + c = 1

The question asks to prove `(1/a + 1)(1/b + 1)(1/c + 1) ≥ 64` for positive `a, b, c` with `a + b + c = 1`.
Formalized here over `ℝ` exactly so.

Source: https://math.stackexchange.com/questions/1591800
-/

namespace OMA.S_mse_1591800

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a + b + c = 1 → 64 ≤ (1 / a + 1) * (1 / b + 1) * (1 / c + 1) := by
  sorry

end OMA.S_mse_1591800
