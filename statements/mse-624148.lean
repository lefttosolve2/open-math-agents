import Mathlib

/-!
# (n + 2) Cat_{n+1} = (4n + 2) Cat_n

The question asks for a proof of the recurrence `(n + 2) Cat_{n+1} = (4n + 2) Cat_n` for the Catalan numbers (counted there as non-crossing matchings).
Formalized here for Mathlib `catalan`, for every natural `n`.

Source: https://math.stackexchange.com/questions/624148
-/

namespace OMA.S_mse_624148

theorem main : ∀ n : ℕ, (n + 2) * catalan (n + 1) = (4 * n + 2) * catalan n := by
  sorry

end OMA.S_mse_624148
