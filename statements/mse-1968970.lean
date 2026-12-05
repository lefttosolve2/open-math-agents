import Mathlib

/-!
# Solve y!/((y-2)! 2!) + 10y = 108

The question asks to solve `y!/((y-2)!·2!) + 10y = 108` for `y`.
Formalized here over natural `y ≥ 2` (where the factorials are defined), with the quotient taken in `ℝ`: the unique solution is `y = 8`.

Source: https://math.stackexchange.com/questions/1968970
-/

namespace OMA.S_mse_1968970

theorem main : ∀ y : ℕ, 2 ≤ y → ((Nat.factorial y : ℝ) / (Nat.factorial (y - 2) * Nat.factorial 2) + 10 * y = 108 ↔ y = 8) := by
  sorry

end OMA.S_mse_1968970
