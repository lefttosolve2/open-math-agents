import Mathlib

/-!
# a³ + 2 ≥ a² + 2√a

The question asks to prove `a³ + 2 ≥ a² + 2√a`.
Formalized here for real `a ≥ 0`.

Source: https://math.stackexchange.com/questions/1112733
-/

namespace OMA.S_mse_1112733

theorem main : ∀ a : ℝ, 0 ≤ a → a ^ 3 + 2 ≥ a ^ 2 + 2 * Real.sqrt a := by
  sorry

end OMA.S_mse_1112733
