import Mathlib

/-!
# n^n/3^n < n! for n >= 6

The question asks to prove by induction that `n^n/3^n < n!` for `n ≥ 6`.
Formalized here over `ℝ` for every natural `n ≥ 6`.

Source: https://math.stackexchange.com/questions/1410498
-/

namespace OMA.S_mse_1410498

theorem main : ∀ n : ℕ, 6 ≤ n → (n : ℝ) ^ n / 3 ^ n < n.factorial := by
  sorry

end OMA.S_mse_1410498
