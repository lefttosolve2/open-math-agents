import Mathlib

/-!
# (n+1)^n < n^(n+1) for n ≥ 3

The question asks to prove `(n+1)^n < n^(n+1)` for every natural `n ≥ 3`.
Formalized here over the naturals.

Source: https://math.stackexchange.com/questions/887170
-/

namespace OMA.S_mse_887170

theorem main : ∀ n : ℕ, 3 ≤ n → (n + 1) ^ n < n ^ (n + 1) := by
  sorry

end OMA.S_mse_887170
