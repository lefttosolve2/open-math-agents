import Mathlib

/-!
# If a ≠ b, a³ = b³ and a²b = b²a in a ring, then a² + b² is not a unit

The question: if `a ≠ b` in a ring `R` satisfy `a³ = b³` and `a²b = b²a`, show that `a² + b²` is not a unit. Stated for any (not necessarily commutative) ring. `(a² + b²)(a − b) = a³ − a²b + b²a − b³ = 0`, so if `a² + b²` were a unit then `a − b = 0`.

Source: https://math.stackexchange.com/questions/1641208
-/

namespace OMA.S_mse_1641208

theorem main : ∀ (R : Type) [Ring R] (a b : R), a ≠ b → a ^ 3 = b ^ 3 → a ^ 2 * b = b ^ 2 * a → ¬ IsUnit (a ^ 2 + b ^ 2) := by
  sorry

end OMA.S_mse_1641208
