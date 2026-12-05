import Mathlib

/-!
# The integer system a² = a + b − 2c + 2d + e − 8, … has the single solution (3, 2, 1, 5, 4)

The question: find, with proof, all integers `a, b, c, d, e` such that `a² = a + b − 2c + 2d + e − 8`, `b² = −a − 2b − c + 2d + 2e − 6`, `c² = 3a + 2b + c + 2d + 2e − 31`, `d² = 2a + b + c + 2d + 2e − 2`, `e² = a + 2b + 3c + 2d + e − 8`. Answer: only `(a, b, c, d, e) = (3, 2, 1, 5, 4)`; adding the five equations gives `(a−3)² + (b−2)² + (c−1)² + (d−5)² + (e−4)² = 0`.

Source: https://math.stackexchange.com/questions/71041
-/

namespace OMA.S_mse_71041

theorem main : ∀ a b c d e : ℤ, (a ^ 2 = a + b - 2 * c + 2 * d + e - 8 ∧ b ^ 2 = -a - 2 * b - c + 2 * d + 2 * e - 6 ∧ c ^ 2 = 3 * a + 2 * b + c + 2 * d + 2 * e - 31 ∧ d ^ 2 = 2 * a + b + c + 2 * d + 2 * e - 2 ∧ e ^ 2 = a + 2 * b + 3 * c + 2 * d + e - 8) ↔ (a = 3 ∧ b = 2 ∧ c = 1 ∧ d = 5 ∧ e = 4) := by
  sorry

end OMA.S_mse_71041
