import Mathlib

/-!
# Closed form of a_{n+2} = a_{n+1} + 2 a_n with a_0 = 5, a_1 = 1

The question asks for an induction proof that the sequence `a_0 = 5`, `a_1 = 1`, `a_{n+2} = a_{n+1} + 2 a_n`
satisfies `a_n = 2^(n+1) + 3 (-1)^n`.
Formalized here: for any integer sequence with those values and recursion, that formula holds.

Source: https://math.stackexchange.com/questions/2472103
-/

namespace OMA.S_mse_2472103

theorem main : ∀ a : ℕ → ℤ, a 0 = 5 → a 1 = 1 → (∀ n, a (n + 2) = a (n + 1) + 2 * a n) →
    ∀ n, a n = 2 ^ (n + 1) + 3 * (-1) ^ n := by
  sorry

end OMA.S_mse_2472103
