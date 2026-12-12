import Mathlib

/-!
# The n-th power of [[1, 2, 3], [0, 1, 2], [0, 0, 1]]

The question: compute the `n`-th power of the matrix `[[1, 2, 3], [0, 1, 2], [0, 0, 1]]`, each entry as a function of `n`. Stated over `ℤ` for every natural `n`: the power is `[[1, 2n, 2n² + n], [0, 1, 2n], [0, 0, 1]]`. Proved by induction on `n`.

Source: https://math.stackexchange.com/questions/2079950
-/

namespace OMA.S_mse_2079950

theorem main : ∀ n : ℕ, (!![1, 2, 3; 0, 1, 2; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℤ) ^ n = !![1, 2 * (n : ℤ), 2 * (n : ℤ) ^ 2 + n; 0, 1, 2 * (n : ℤ); 0, 0, 1] := by
  sorry

end OMA.S_mse_2079950
