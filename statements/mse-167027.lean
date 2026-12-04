import Mathlib

/-!
# (ax + by + cz)^2 ≤ (a^2 + b^2 + c^2)(x^2 + y^2 + z^2)

The question asks to prove that for all real `a, b, c, x, y, z`, `(ax + by + cz)^2 ≤ (a^2 + b^2 + c^2)(x^2 + y^2 + z^2)`.

Source: https://math.stackexchange.com/questions/167027
-/

namespace OMA.S_mse_167027

theorem main : ∀ a b c x y z : ℝ, (a * x + b * y + c * z) ^ 2 ≤ (a ^ 2 + b ^ 2 + c ^ 2) * (x ^ 2 + y ^ 2 + z ^ 2) := by
  sorry

end OMA.S_mse_167027
