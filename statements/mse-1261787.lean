import Mathlib

/-!
# If x³ − x − 1 = 0, the numbers (1 + x)/(1 − x) are exactly the roots of y³ + 7y² − y + 1 = 0

The question: with `a, b, c` the roots of `x³ − x − 1 = 0`, find the equation whose roots are `(1 + a)/(1 − a)`, `(1 + b)/(1 − b)`, `(1 + c)/(1 − c)`. Stated over `ℂ` as an equality of root sets: `y` is a root of `y³ + 7y² − y + 1 = 0` exactly when `y = (1 + x)/(1 − x)` for a root `x` of `x³ − x − 1`. (The cubic `x³ − x − 1` has three distinct roots, its discriminant being `−23`, and `x ↦ (1 + x)/(1 − x)` is injective, so this is the cubic with exactly those three roots.) Substituting `x = (y − 1)/(y + 1)` gives `(y − 1)³ − (y − 1)(y + 1)² − (y + 1)³ = −(y³ + 7y² − y + 1)`.

Source: https://math.stackexchange.com/questions/1261787
-/

namespace OMA.S_mse_1261787

theorem main : ∀ y : ℂ, y ^ 3 + 7 * y ^ 2 - y + 1 = 0 ↔ ∃ x : ℂ, x ^ 3 - x - 1 = 0 ∧ y = (1 + x) / (1 - x) := by
  sorry

end OMA.S_mse_1261787
