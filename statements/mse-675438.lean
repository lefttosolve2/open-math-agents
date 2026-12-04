import Mathlib

/-!
# arctan((a+d)/c) = 2 arctan(a/c) under a quartic relation

The question asks to prove `arctan((a + d)/c) = 2 arctan(a/c)` for positive reals `a, d, c` with `a⁴ + a²c² + a²d² + 2a³d = c²d²`.
Formalized here as stated, with `Real.arctan`.

Source: https://math.stackexchange.com/questions/675438
-/

namespace OMA.S_mse_675438

theorem main : ∀ a c d : ℝ, 0 < a → 0 < c → 0 < d → a ^ 4 + a ^ 2 * c ^ 2 + a ^ 2 * d ^ 2 + 2 * a ^ 3 * d = c ^ 2 * d ^ 2 → Real.arctan ((a + d) / c) = 2 * Real.arctan (a / c) := by
  sorry

end OMA.S_mse_675438
