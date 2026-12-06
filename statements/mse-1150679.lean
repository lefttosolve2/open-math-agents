import Mathlib

/-!
# If xax = e, then (xa)²ⁿ⁺² = aⁿ⁺¹

The question: in a group, prove that `(xa)^{2n+2} = a^{n+1}` if `xax = e`. From `xax = e`, `ax = x⁻¹`, so `(xa)² = x(ax)a = a`, and `(xa)^{2n+2} = ((xa)²)^{n+1} = a^{n+1}`. Stated for natural `n`.

Source: https://math.stackexchange.com/questions/1150679
-/

namespace OMA.S_mse_1150679

theorem main : ∀ (G : Type) [Group G] (x a : G), x * a * x = 1 → ∀ n : ℕ, (x * a) ^ (2 * n + 2) = a ^ (n + 1) := by
  sorry

end OMA.S_mse_1150679
