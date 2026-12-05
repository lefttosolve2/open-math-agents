import Mathlib

/-!
# 2n - 18 < n^2 - 8n + 8 for every natural n

The question asks to prove by induction that `2n - 18 < n² - 8n + 8` for `n ∈ ℕ`.
Formalized here over `ℤ` for every natural `n`.

Source: https://math.stackexchange.com/questions/2325674
-/

namespace OMA.S_mse_2325674

theorem main : ∀ n : ℕ, 2 * (n : ℤ) - 18 < (n : ℤ) ^ 2 - 8 * n + 8 := by
  sorry

end OMA.S_mse_2325674
