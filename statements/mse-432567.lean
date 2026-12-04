import Mathlib

/-!
# n! > 3n for n >= 4

The question asks to use induction to prove that `n! > 3n` for `n ≥ 4`.
Formalized here for natural `n ≥ 4`.

Source: https://math.stackexchange.com/questions/432567
-/

namespace OMA.S_mse_432567

theorem main : ∀ n : ℕ, 4 ≤ n → 3 * n < n.factorial := by
  sorry

end OMA.S_mse_432567
