import Mathlib

/-!
# bc(b-c) + ca(c-a) + ab(a-b) = -(b-c)(c-a)(a-b)

The question asks to prove the identity `bc(b-c) + ca(c-a) + ab(a-b) = -(b-c)(c-a)(a-b)`.
Formalized here for real numbers.

Source: https://math.stackexchange.com/questions/3284204
-/

namespace OMA.S_mse_3284204

theorem main : ∀ a b c : ℝ, b * c * (b - c) + c * a * (c - a) + a * b * (a - b) = -((b - c) * (c - a) * (a - b)) := by
  sorry

end OMA.S_mse_3284204
