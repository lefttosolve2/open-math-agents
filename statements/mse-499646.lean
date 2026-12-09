import Mathlib

/-!
# [[1, 1], [0, 1]]ⁿ = [[1, n], [0, 1]]

The question: show that `[[1, 1], [0, 1]]^n = [[1, n], [0, 1]]`. Formalized over the integers for every natural `n`, by induction on `n`.

Source: https://math.stackexchange.com/questions/499646
-/

namespace OMA.S_mse_499646

theorem main : ∀ n : ℕ, (!![(1 : ℤ), 1; 0, 1]) ^ n = !![1, (n : ℤ); 0, 1] := by
  sorry

end OMA.S_mse_499646
