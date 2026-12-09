import Mathlib

/-!
# RMO 2014: the positive solution of the cyclic system with 1/2014 is x = y = z = 2014

The question (Regional Mathematical Olympiad 2014): find all positive reals `x, y, z` with `2x − 2y + 1/z = 1/2014`, `2y − 2z + 1/x = 1/2014`, `2z − 2x + 1/y = 1/2014`. The only solution is `x = y = z = 2014`. Adding gives `1/x + 1/y + 1/z = 3/2014`; multiplying each equation by `z, x, y` and adding gives `x + y + z = 3·2014`; then `z(x − y)² + x(y − z)² + y(z − x)² = (x + y + z)(xy + yz + zx) − 9xyz = 0`.

Source: https://math.stackexchange.com/questions/2780582
-/

namespace OMA.S_mse_2780582

theorem main : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → ((2 * x - 2 * y + 1 / z = 1 / 2014 ∧ 2 * y - 2 * z + 1 / x = 1 / 2014 ∧ 2 * z - 2 * x + 1 / y = 1 / 2014) ↔ (x = 2014 ∧ y = 2014 ∧ z = 2014)) := by
  sorry

end OMA.S_mse_2780582
