import Mathlib

/-!
# A fast proof of (a²+b²+c²-ab-ac-bc)² = ...

The question asks for a fast proof that `(a²+b²+c²-ab-ac-bc)² = (a-b)²(a-c)² + (b-c)²(b-a)² + (c-b)²(c-a)²`.
Formalized here: as a polynomial identity over the reals.

Source: https://math.stackexchange.com/questions/593121
-/

namespace OMA.S_mse_593121

theorem main : ∀ a b c : ℝ, (a ^ 2 + b ^ 2 + c ^ 2 - a * b - a * c - b * c) ^ 2 = (a - b) ^ 2 * (a - c) ^ 2 + (b - c) ^ 2 * (b - a) ^ 2 + (c - b) ^ 2 * (c - a) ^ 2 := by
  sorry

end OMA.S_mse_593121
