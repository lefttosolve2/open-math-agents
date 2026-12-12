import Mathlib

/-!
# (n+4)^4 + 4 is not prime

The question asks: to prove that `(n+4)^4 + 4` is not prime for natural `n`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/2242810
-/

namespace OMA.S_mse_2242810

theorem main : ∀ n : ℕ, ¬ Nat.Prime ((n + 4) ^ 4 + 4) := by
  sorry

end OMA.S_mse_2242810
