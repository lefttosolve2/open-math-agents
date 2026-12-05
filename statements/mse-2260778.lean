import Mathlib

/-!
# (1/2)(3/4)⋯((2n − 1)/(2n)) ≤ 1/√(3n + 1)

The question asks to prove by induction that `(1/2) · (3/4) · (5/6) ⋯ ((2n − 1)/(2n)) ≤ 1/√(3n + 1)` for all positive integers `n`.
Formalized here for natural `n ≥ 1`, with the product computed in `ℝ`.

Source: https://math.stackexchange.com/questions/2260778
-/

namespace OMA.S_mse_2260778

theorem main : ∀ n : ℕ, 1 ≤ n → ∏ k ∈ Finset.Icc 1 n, (2 * (k : ℝ) - 1) / (2 * k) ≤ 1 / Real.sqrt (3 * n + 1) := by
  sorry

end OMA.S_mse_2260778
