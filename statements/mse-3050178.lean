import Mathlib

/-!
# x^3 + 3y^3 + 9z^3 - 9xyz = 1 has infinitely many integer solutions

The question asks to prove that `x^3 + 3y^3 + 9z^3 - 9xyz = 1` has infinitely many integer solutions.
Formalized here as: the set of integer triples `(x, y, z)` solving it is infinite.

Source: https://math.stackexchange.com/questions/3050178
-/

namespace OMA.S_mse_3050178

theorem main : Set.Infinite {v : ℤ × ℤ × ℤ | v.1 ^ 3 + 3 * v.2.1 ^ 3 + 9 * v.2.2 ^ 3 - 9 * v.1 * v.2.1 * v.2.2 = 1} := by
  sorry

end OMA.S_mse_3050178
