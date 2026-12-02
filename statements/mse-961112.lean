import Mathlib

/-!
# If n² is even then n is even

The question asks for a proof that if `n²` is even then `n` is even.
Formalized here: for an integer `n`, `Even (n ^ 2)` implies `Even n`.

Source: https://math.stackexchange.com/questions/961112
-/

namespace OMA.S_mse_961112

theorem main : ∀ n : ℤ, Even (n ^ 2) → Even n := by
  sorry

end OMA.S_mse_961112
