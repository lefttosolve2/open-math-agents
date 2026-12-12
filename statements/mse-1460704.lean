import Mathlib

/-!
# n - n^2 tends to minus infinity

The question asks how to prove symbolically that `lim (n - n^2) = -∞`.
Formalized here: `n - n^2` tends to `atBot` as `n → ∞` over the naturals.

Source: https://math.stackexchange.com/questions/1460704
-/

namespace OMA.S_mse_1460704

theorem main : Filter.Tendsto (fun n : ℕ => (n : ℝ) - (n : ℝ) ^ 2) Filter.atTop Filter.atBot := by
  sorry

end OMA.S_mse_1460704
