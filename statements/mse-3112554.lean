import Mathlib

/-!
# 1/(2√1) + 1/(3√2) + ⋯ + 1/((n+1)√n) < 2 − 2/√(n+1)

The question: prove by induction that `1/(2√1) + 1/(3√2) + ⋯ + 1/((n + 1)√n) < 2 − 2/√(n + 1)` for every natural number `n ≥ 1`.

Source: https://math.stackexchange.com/questions/3112554
-/

namespace OMA.S_mse_3112554

theorem main : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc (1 : ℕ) n, 1 / (((k : ℝ) + 1) * Real.sqrt k) < 2 - 2 / Real.sqrt ((n : ℝ) + 1) := by
  sorry

end OMA.S_mse_3112554
