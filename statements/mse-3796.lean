import Mathlib

/-!
# ln(n)/n < 1/2

The question asks for a proof of `ln(n)/n < 1/2` without calculus.
Formalized here: for every natural `n ≥ 1`, `Real.log n / n < 1 / 2`.

Source: https://math.stackexchange.com/questions/3796
-/

namespace OMA.S_mse_3796

theorem main : ∀ n : ℕ, 1 ≤ n → Real.log n / n < 1 / 2 := by
  sorry

end OMA.S_mse_3796
