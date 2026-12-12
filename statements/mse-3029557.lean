import Mathlib

/-!
# For a Pythagorean triple, (c - a)(c - b)/2 is a perfect square

The question asks: if `a, b, c` are positive integers with `a^2 + b^2 = c^2`, prove that `(1/2)(c - a)(c - b)` is a perfect square. Formalized as `(c - a)(c - b) = 2k^2` for some integer `k`; in fact `k = (a + b - c)/2`.

Source: https://math.stackexchange.com/questions/3029557
-/

namespace OMA.S_mse_3029557

theorem main : ∀ a b c : ℤ, 0 < a → 0 < b → 0 < c → a ^ 2 + b ^ 2 = c ^ 2 → ∃ k : ℤ, (c - a) * (c - b) = 2 * k ^ 2 := by
  sorry

end OMA.S_mse_3029557
