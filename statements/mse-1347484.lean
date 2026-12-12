import Mathlib

/-!
# Two 2x2 matrices commute when det [[b, c], [a, b]] = 0

The question takes `A = [[a, a], [b, b]]` and `B = [[b, b], [c, c]]` and asks to show that `AB = BA` when `det [[b, c], [a, b]] = 0`.
Formalized here over the reals.

Source: https://math.stackexchange.com/questions/1347484
-/

namespace OMA.S_mse_1347484

theorem main : ∀ a b c : ℝ, Matrix.det !![b, c; a, b] = 0 → !![a, a; b, b] * !![b, b; c, c] = !![b, b; c, c] * !![a, a; b, b] := by
  sorry

end OMA.S_mse_1347484
