import Mathlib

/-!
# Four terms of a geometric sequence: (b-c)^2 + (c-a)^2 + (d-b)^2 = (d-a)^2

The question asks for a proof that for consecutive terms `a, b, c, d` of a geometric sequence, `(b-c)^2 + (c-a)^2 + (d-b)^2 = (d-a)^2`.
Formalized here: with `b = a r`, `c = a r^2`, `d = a r^3` for real `a, r`, the identity holds.

Source: https://math.stackexchange.com/questions/515577
-/

namespace OMA.S_mse_515577

theorem main : ∀ a r : ℝ, (a * r - a * r ^ 2) ^ 2 + (a * r ^ 2 - a) ^ 2 + (a * r ^ 3 - a * r) ^ 2 = (a * r ^ 3 - a) ^ 2 := by
  sorry

end OMA.S_mse_515577
