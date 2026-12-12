import Mathlib

/-!
# If a² + b² − ab = c² for positive integers then (a − b)(b − c) ≤ 0

The question asks: if `a, b, c` are positive integers with `a² + b² − ab = c²`, prove that `(a − b)(b − c) ≤ 0`.

Source: https://math.stackexchange.com/questions/2077319
-/

namespace OMA.S_mse_2077319

theorem main : ∀ a b c : ℤ, 0 < a → 0 < b → 0 < c → a ^ 2 + b ^ 2 - a * b = c ^ 2 → (a - b) * (b - c) ≤ 0 := by
  sorry

end OMA.S_mse_2077319
