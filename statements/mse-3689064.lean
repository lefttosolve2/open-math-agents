import Mathlib

/-!
# Denesting sqrt(8 - 4 sqrt 3) as sqrt 6 - sqrt 2

The question asks for a technique that simplifies `√(8 - 4√3)` to `√6 - √2`.
Formalized here: `√(8 - 4√3) = √6 - √2`.

Source: https://math.stackexchange.com/questions/3689064
-/

namespace OMA.S_mse_3689064

theorem main : Real.sqrt (8 - 4 * Real.sqrt 3) = Real.sqrt 6 - Real.sqrt 2 := by
  sorry

end OMA.S_mse_3689064
