import Mathlib

/-!
# n² + n is even for any integer n

The question asks for a proof that `n^2 + n` is even for any integer `n`.
Formalized here: for every integer `n`, `Even (n ^ 2 + n)`.

Source: https://math.stackexchange.com/questions/511277
-/

namespace OMA.S_mse_511277

theorem main : ∀ n : ℤ, Even (n ^ 2 + n) := by
  sorry

end OMA.S_mse_511277
