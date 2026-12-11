import Mathlib

/-!
# C_1 = 0, C_n = 4C_{⌊n/2⌋} + n gives C_n ≤ 4(n-1)^2

The question asks: with `C_1 = 0` and `C_n = 4C_{⌊n/2⌋} + n`, prove `C_n ≤ 4(n-1)^2`.
Formalized here for any `C : ℕ → ℕ` with the recurrence for `n ≥ 2`, the claim for `n ≥ 1`; `n / 2` is the floor.

Source: https://math.stackexchange.com/questions/561718
-/

namespace OMA.S_mse_561718

theorem main : ∀ C : ℕ → ℕ, C 1 = 0 → (∀ n, 2 ≤ n → C n = 4 * C (n / 2) + n) → ∀ n, 1 ≤ n → C n ≤ 4 * (n - 1) ^ 2 := by
  sorry

end OMA.S_mse_561718
