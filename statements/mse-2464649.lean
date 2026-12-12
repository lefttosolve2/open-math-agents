import Mathlib

/-!
# The only prime p with p + 1 a perfect square is p = 3

The question asks for all primes `p` such that `p + 1` is a perfect square. The answer: only `p = 3`, since `p = m^2 - 1 = (m - 1)(m + 1)`.

Source: https://math.stackexchange.com/questions/2464649
-/

namespace OMA.S_mse_2464649

theorem main : ∀ p : ℕ, p.Prime → (IsSquare (p + 1) ↔ p = 3) := by
  sorry

end OMA.S_mse_2464649
