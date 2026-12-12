import Mathlib

/-!
# n/(n+2) is within ε of 1 for large n

The question asks to prove that for every `ε > 0`, `n/(n+2)` is within `ε` of `1` for large `n`.
Formalized here: there is `N` such that `|n/(n+2) - 1| < ε` for all `n ≥ N`.

Source: https://math.stackexchange.com/questions/1429158
-/

namespace OMA.S_mse_1429158

theorem main : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |(n : ℝ) / ((n : ℝ) + 2) - 1| < ε := by
  sorry

end OMA.S_mse_1429158
