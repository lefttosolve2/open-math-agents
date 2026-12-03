import Mathlib

/-!
# The sum of the cube roots of 18 + sqrt 325 and 18 - sqrt 325 is 3

The question asks for a proof, without Cardano's formula, that `∛(18 + √325) + ∛(18 - √325) = 3`.
Formalized here: real numbers `u, v` with `u^3 = 18 + √325` and `v^3 = 18 - √325` satisfy `u + v = 3`.

Source: https://math.stackexchange.com/questions/3509357
-/

namespace OMA.S_mse_3509357

theorem main : ∀ u v : ℝ, u ^ 3 = 18 + Real.sqrt 325 → v ^ 3 = 18 - Real.sqrt 325 → u + v = 3 := by
  sorry

end OMA.S_mse_3509357
