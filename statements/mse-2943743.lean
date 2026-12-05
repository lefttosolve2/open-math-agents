import Mathlib

/-!
# n^2 + 3n + 1 is never even

The question asks to prove that the statement "`n² + 3n + 1` is even" always fails.
Formalized here for every integer `n`: `n² + 3n + 1` is not even.

Source: https://math.stackexchange.com/questions/2943743
-/

namespace OMA.S_mse_2943743

theorem main : ∀ n : ℤ, ¬ Even (n ^ 2 + 3 * n + 1) := by
  sorry

end OMA.S_mse_2943743
