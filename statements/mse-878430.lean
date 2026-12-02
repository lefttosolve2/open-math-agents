import Mathlib

/-!
# n(n+1)(2n+1) ≡ 0 mod 6

The question asks how to show `n(n+1)(2n+1) ≡ 0 (mod 6)`.
Formalized here: `∀ n : ℤ, 6 ∣ n * (n + 1) * (2 * n + 1)`.

Source: https://math.stackexchange.com/questions/878430
-/

namespace OMA.S_mse_878430

theorem main : ∀ n : ℤ, (6 : ℤ) ∣ n * (n + 1) * (2 * n + 1) := by
  sorry

end OMA.S_mse_878430
