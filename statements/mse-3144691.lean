import Mathlib

/-!
# n! > 3n for n ≥ 4

The question asks: to prove by induction that `n! > 3n` for `n ≥ 4`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/3144691
-/

namespace OMA.S_mse_3144691

theorem main : ∀ n : ℕ, 4 ≤ n → 3 * n < n.factorial := by
  sorry

end OMA.S_mse_3144691
