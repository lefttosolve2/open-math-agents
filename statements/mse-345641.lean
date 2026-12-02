import Mathlib

/-!
# n^2 + n + 1 is never divisible by 5

The question asks for a proof that `n^2 + n + 1` is not divisible by `5` for any `n`.
Formalized here: for every integer `n`, `5` does not divide `n ^ 2 + n + 1`.

Source: https://math.stackexchange.com/questions/345641
-/

namespace OMA.S_mse_345641

theorem main : ∀ n : ℤ, ¬ (5 : ℤ) ∣ n ^ 2 + n + 1 := by
  sorry

end OMA.S_mse_345641
