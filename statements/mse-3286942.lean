import Mathlib

/-!
# In a triangle with C = 60°, 1/(a + c) + 1/(b + c) = 3/(a + b + c)

The question: given `C = 60°` in a triangle `ABC`, prove `1/(a + c) + 1/(b + c) = 3/(a + b + c)`. Sides `a, b, c > 0` are opposite `A, B, C`, and `C = 60°` enters through the cosine rule `c² = a² + b² − 2ab cos(π/3)`, as the asker suggests. With `c² = a² + b² − ab`, clearing denominators leaves `a² + b² − ab − c² = 0`.

Source: https://math.stackexchange.com/questions/3286942
-/

namespace OMA.S_mse_3286942

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → c ^ 2 = a ^ 2 + b ^ 2 - 2 * a * b * Real.cos (Real.pi / 3) → 1 / (a + c) + 1 / (b + c) = 3 / (a + b + c) := by
  sorry

end OMA.S_mse_3286942
