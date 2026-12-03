import Mathlib

/-!
# The cube roots of 20 + 14 sqrt 2 and 20 - 14 sqrt 2 add to 4

The question asks for a proof that `∛(20 + 14√2) + ∛(20 - 14√2) = 4`.
Formalized here: real `u, v` with `u^3 = 20 + 14√2` and `v^3 = 20 - 14√2` satisfy `u + v = 4`.

Source: https://math.stackexchange.com/questions/2881657
-/

namespace OMA.S_mse_2881657

theorem main : ∀ u v : ℝ, u ^ 3 = 20 + 14 * Real.sqrt 2 → v ^ 3 = 20 - 14 * Real.sqrt 2 → u + v = 4 := by
  sorry

end OMA.S_mse_2881657
