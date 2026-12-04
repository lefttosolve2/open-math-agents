import Mathlib

/-!
# n(n^2 - 1) = (n+1)!/(n-2)!

The question asks to prove `n(n^2 - 1) = (n+1)!/(n-2)!` for natural `n`.
Formalized here for `n ≥ 2`, where `(n - 2)!` is defined.

Source: https://math.stackexchange.com/questions/558118
-/

namespace OMA.S_mse_558118

theorem main : ∀ n : ℕ, 2 ≤ n → n * (n ^ 2 - 1) = (n + 1).factorial / (n - 2).factorial := by
  sorry

end OMA.S_mse_558118
