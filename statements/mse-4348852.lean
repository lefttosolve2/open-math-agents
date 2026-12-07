import Mathlib

/-!
# If a + b + c = 0, then Σa⁵/5 = (Σa³/3)(Σa²/2) and Σa⁷/7 = (Σa⁵/5)(Σa²/2)

The question: real numbers `a, b, c` satisfy `a + b + c = 0`; prove `(a⁵ + b⁵ + c⁵)/5 = ((a³ + b³ + c³)/3)·((a² + b² + c²)/2)` and `(a⁷ + b⁷ + c⁷)/7 = ((a⁵ + b⁵ + c⁵)/5)·((a² + b² + c²)/2)`. Substituting `c = −a − b` turns both into polynomial identities.

Source: https://math.stackexchange.com/questions/4348852
-/

namespace OMA.S_mse_4348852

theorem main : ∀ a b c : ℝ, a + b + c = 0 → (a ^ 5 + b ^ 5 + c ^ 5) / 5 = (a ^ 3 + b ^ 3 + c ^ 3) / 3 * ((a ^ 2 + b ^ 2 + c ^ 2) / 2) ∧ (a ^ 7 + b ^ 7 + c ^ 7) / 7 = (a ^ 5 + b ^ 5 + c ^ 5) / 5 * ((a ^ 2 + b ^ 2 + c ^ 2) / 2) := by
  sorry

end OMA.S_mse_4348852
