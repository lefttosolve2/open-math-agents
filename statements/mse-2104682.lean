import Mathlib

/-!
# n^5 + n^4 + 1 is not prime

The question asks for a proof that `n^5 + n^4 + 1` is not prime for every `n > 1`, using the
factorization `(n^2 + n + 1)(n^3 - n + 1)`. Formalized here.

Source: https://math.stackexchange.com/questions/2104682
-/

namespace OMA.S_mse_2104682

theorem main : ∀ n : ℕ, 1 < n → ¬ Nat.Prime (n ^ 5 + n ^ 4 + 1) := by
  sorry

end OMA.S_mse_2104682
