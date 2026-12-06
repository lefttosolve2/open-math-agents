import Mathlib

/-!
# If 3n + 2 is even, then n is even

The question: using proof by contraposition, show that if `n ∈ ℤ` and `3n + 2` is even, then `n` is even. If `3n + 2 = 2k`, then `n = 2(k − n − 1)`.

Source: https://math.stackexchange.com/questions/1105906
-/

namespace OMA.S_mse_1105906

theorem main : ∀ n : ℤ, Even (3 * n + 2) → Even n := by
  sorry

end OMA.S_mse_1105906
