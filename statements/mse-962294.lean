import Mathlib

/-!
# For A = [[1,0],[-1,1]], A^2 - 2A + I = 0 and A^50 = [[1,0],[-50,1]]

The question takes `A = [[1, 0], [-1, 1]]`, asks to show `A^2 - 2A + I_2 = 0`, and hence to find `A^50`.
Formalized here over `ℝ`: both the identity and the value `A^50 = [[1, 0], [-50, 1]]`.

Source: https://math.stackexchange.com/questions/962294
-/

namespace OMA.S_mse_962294

theorem main : (!![1, 0; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 - 2 • (!![1, 0; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ) + 1 = 0 ∧ (!![1, 0; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ) ^ 50 = !![1, 0; -50, 1] := by
  sorry

end OMA.S_mse_962294
