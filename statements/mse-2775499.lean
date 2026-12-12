import Mathlib

/-!
# n² - 7n + 12 ≥ 0 for every n ≥ 3

The question asks how to prove `n² − 7n + 12 ≥ 0` for every `n ≥ 3`.
Formalized here: for every integer `n ≥ 3`, `0 ≤ n ^ 2 - 7 * n + 12`.

Source: https://math.stackexchange.com/questions/2775499
-/

namespace OMA.S_mse_2775499

theorem main : ∀ n : ℤ, 3 ≤ n → 0 ≤ n ^ 2 - 7 * n + 12 := by
  sorry

end OMA.S_mse_2775499
