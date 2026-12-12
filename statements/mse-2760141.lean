import Mathlib

/-!
# C_n = 3C_{n-1} - 2C_{n-2} with C_1 = 5, C_2 = 3

The question asks for an explicit formula for `C_n = 3C_{n-1} - 2C_{n-2}` with `C_1 = 5`, `C_2 = 3`.
Formalized here for an integer sequence: `C_n = 7 - 2ⁿ` for every `n ≥ 1`.

Source: https://math.stackexchange.com/questions/2760141
-/

namespace OMA.S_mse_2760141

theorem main : ∀ C : ℕ → ℤ, C 1 = 5 → C 2 = 3 → (∀ n : ℕ, 3 ≤ n → C n = 3 * C (n - 1) - 2 * C (n - 2)) → ∀ n : ℕ, 1 ≤ n → C n = 7 - 2 ^ n := by
  sorry

end OMA.S_mse_2760141
