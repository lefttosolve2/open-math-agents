import Mathlib

/-!
# The product of four consecutive positive integers plus one is a square

The question asks to prove that the product of four consecutive positive integers plus one is a perfect square. Formalized: `n(n+1)(n+2)(n+3) + 1 = (n^2 + 3n + 1)^2`.

Source: https://math.stackexchange.com/questions/155040
-/

namespace OMA.S_mse_155040

theorem main : ∀ n : ℕ, 0 < n → IsSquare (n * (n + 1) * (n + 2) * (n + 3) + 1) := by
  sorry

end OMA.S_mse_155040
