import Mathlib

/-!
# If n^3 + 5 is even then n is odd

The question asks for a proof that for any integer `n`, if `n^3 + 5` is even then `n` is odd.
Formalized here: for every integer `n`, `Even (n ^ 3 + 5) → Odd n`.

Source: https://math.stackexchange.com/questions/4696935
-/

namespace OMA.S_mse_4696935

theorem main : ∀ n : ℤ, Even (n ^ 3 + 5) → Odd n := by
  sorry

end OMA.S_mse_4696935
