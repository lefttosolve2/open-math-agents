import Mathlib

/-!
# n 2^n < n! for n >= 6

The question asks to prove `n 2^n < n!` for `n ≥ 6`.
Formalized here for natural `n ≥ 6`.

Source: https://math.stackexchange.com/questions/2296968
-/

namespace OMA.S_mse_2296968

theorem main : ∀ n : ℕ, 6 ≤ n → n * 2 ^ n < n.factorial := by
  sorry

end OMA.S_mse_2296968
