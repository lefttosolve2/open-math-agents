import Mathlib

/-!
# The recurrence f(n+2) = f(n+1) + 6 f(n) has closed form 2*3^n + (-2)^(n+1)

The question asks for an induction proof that `f(0) = 0`, `f(1) = 10`, `f(n+2) = f(n+1) + 6 f(n)` give
`f(n) = 2·3^n + (-2)^(n+1)`.
Formalized here: for `f : ℕ → ℤ` satisfying those conditions, that closed form holds for every `n`.

Source: https://math.stackexchange.com/questions/2400526
-/

namespace OMA.S_mse_2400526

theorem main : ∀ f : ℕ → ℤ, f 0 = 0 → f 1 = 10 → (∀ n, f (n + 2) = f (n + 1) + 6 * f n) →
    ∀ n, f n = 2 * 3 ^ n + (-2) ^ (n + 1) := by
  sorry

end OMA.S_mse_2400526
