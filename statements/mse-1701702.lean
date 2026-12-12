import Mathlib

/-!
# A determinant that is a multiple of 17

The determinant of the matrix with rows `(1, 1, 9)`, `(1, 8, 7)`, `(1, 5, 3)` is a multiple of `17`
(it equals `-34`).

Source: https://math.stackexchange.com/questions/1701702
-/

namespace OMA.S_mse_1701702

theorem main : (17 : ℤ) ∣ Matrix.det !![(1 : ℤ), 1, 9; 1, 8, 7; 1, 5, 3] := by
  sorry

end OMA.S_mse_1701702
