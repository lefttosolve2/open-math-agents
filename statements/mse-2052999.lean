import Mathlib

/-!
# phi^n + phi^(n-1) = phi^(n+1) for phi = (1 + sqrt 5)/2

The question asks to prove `((1+√5)/2)^n + ((1+√5)/2)^(n-1) = ((1+√5)/2)^(n+1)`.
Formalized here for natural `n ≥ 1`.

Source: https://math.stackexchange.com/questions/2052999
-/

namespace OMA.S_mse_2052999

theorem main : ∀ n : ℕ, 1 ≤ n → ((1 + Real.sqrt 5) / 2) ^ n + ((1 + Real.sqrt 5) / 2) ^ (n - 1) = ((1 + Real.sqrt 5) / 2) ^ (n + 1) := by
  sorry

end OMA.S_mse_2052999
