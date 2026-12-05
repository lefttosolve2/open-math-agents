import Mathlib

/-!
# (a² + b² + c²)³ ≥ 6(a³ + b³ + c³)² when a + b + c = 0

The question asks to prove `(a² + b² + c²)³ ≥ 6(a³ + b³ + c³)²` when `a + b + c = 0`.
Formalized here for real `a, b, c`.

Source: https://math.stackexchange.com/questions/2930233
-/

namespace OMA.S_mse_2930233

theorem main : ∀ a b c : ℝ, a + b + c = 0 → (a ^ 2 + b ^ 2 + c ^ 2) ^ 3 ≥ 6 * (a ^ 3 + b ^ 3 + c ^ 3) ^ 2 := by
  sorry

end OMA.S_mse_2930233
