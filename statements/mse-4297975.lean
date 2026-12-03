import Mathlib

/-!
# n^2 - 1 is divisible by 8 for odd n

The question asks for a proof that `n² - 1` is divisible by `8` for any odd integer `n`.
Formalized here: for an odd integer `n`, `8 ∣ n ^ 2 - 1`.

Source: https://math.stackexchange.com/questions/4297975
-/

namespace OMA.S_mse_4297975

theorem main : ∀ n : ℤ, Odd n → (8 : ℤ) ∣ n ^ 2 - 1 := by
  sorry

end OMA.S_mse_4297975
