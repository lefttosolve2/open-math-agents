import Mathlib

/-!
# G(n) = a G(n-1) + b: G(n) = aⁿ G(0) + b(aⁿ - 1)/(a - 1)

The question asks to solve `G(n) = a G(n-1) + b` (by generating functions).
Formalized here over `ℝ` for `a ≠ 1`: `G(n) = aⁿ G(0) + b(aⁿ - 1)/(a - 1)` for every natural `n`.

Source: https://math.stackexchange.com/questions/2935532
-/

namespace OMA.S_mse_2935532

theorem main : ∀ (a b : ℝ) (G : ℕ → ℝ), a ≠ 1 → (∀ n, 1 ≤ n → G n = a * G (n - 1) + b) → ∀ n, G n = a ^ n * G 0 + b * (a ^ n - 1) / (a - 1) := by
  sorry

end OMA.S_mse_2935532
