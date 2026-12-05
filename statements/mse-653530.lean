import Mathlib

/-!
# 1 + 1/√2 + ⋯ + 1/√n < 2√n

The question: show by induction that `1 + 1/√2 + 1/√3 + ⋯ + 1/√n < 2√n` for `n ≥ 1`.

Source: https://math.stackexchange.com/questions/653530
-/

namespace OMA.S_mse_653530

theorem main : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc (1 : ℕ) n, 1 / Real.sqrt k < 2 * Real.sqrt n := by
  sorry

end OMA.S_mse_653530
