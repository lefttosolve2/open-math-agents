import Mathlib

/-!
# (a²+1)(b²+1)(c²+1) ≥ (a+b)(b+c)(c+a)

The question asks for a proof that `(a²+1)(b²+1)(c²+1) ≥ (a+b)(b+c)(c+a)` for real `a, b, c`.
Formalized here: as stated.

Source: https://math.stackexchange.com/questions/2452783
-/

namespace OMA.S_mse_2452783

theorem main : ∀ a b c : ℝ, (a + b) * (b + c) * (c + a) ≤ (a ^ 2 + 1) * (b ^ 2 + 1) * (c ^ 2 + 1) := by
  sorry

end OMA.S_mse_2452783
