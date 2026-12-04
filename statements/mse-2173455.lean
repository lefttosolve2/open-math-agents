import Mathlib

/-!
# 4 divides n^4 + 2n^3 + n^2

The question asks to prove that `n^4 + 2n^3 + n^2` is divisible by `4`.
Formalized here for every natural `n`.

Source: https://math.stackexchange.com/questions/2173455
-/

namespace OMA.S_mse_2173455

theorem main : ∀ n : ℕ, 4 ∣ n ^ 4 + 2 * n ^ 3 + n ^ 2 := by
  sorry

end OMA.S_mse_2173455
