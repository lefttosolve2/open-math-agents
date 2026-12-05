import Mathlib

/-!
# The sum of binomial(n+1, k+1) for k from 0 to n is 2^(n+1) - 1

The question asks how to prove `∑_{k=0}^n C(n+1, k+1) = 2^(n+1) - 1`.
Formalized here: for every natural number `n`, `∑_{k=0}^n C(n+1, k+1) + 1 = 2^(n+1)` (the same identity, without truncated subtraction).

Source: https://math.stackexchange.com/questions/1939729
-/

namespace OMA.S_mse_1939729

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), (n + 1).choose (k + 1) + 1 = 2 ^ (n + 1) := by
  sorry

end OMA.S_mse_1939729
