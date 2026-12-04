import Mathlib

/-!
# sum_{n>=1} 2/(4n^2 - 1) = 1

The question asks to prove `∑_{n=1}^∞ 2/(4n^2 - 1) = 1`.
Formalized here as `HasSum` over `n : ℕ` with the term at index `n` being `2/(4(n+1)^2 - 1)`.

Source: https://math.stackexchange.com/questions/3919534
-/

namespace OMA.S_mse_3919534

theorem main : HasSum (fun n : ℕ => 2 / (4 * ((n : ℝ) + 1) ^ 2 - 1)) 1 := by
  sorry

end OMA.S_mse_3919534
