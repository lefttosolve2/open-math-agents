import Mathlib

/-!
# 2 sqrt(n+1) - 2 <= sum_{k=1}^n 1/sqrt k <= 2 sqrt n - 1

The question asks to prove that for every positive integer `n`, `2√(n+1) - 2 ≤ 1 + 1/√2 + ... + 1/√n ≤ 2√n - 1`.
Formalized here over `ℝ` with the sum over `k ∈ [1, n]`, for all `n ≥ 1`.

Source: https://math.stackexchange.com/questions/995110
-/

namespace OMA.S_mse_995110

theorem main : ∀ n : ℕ, 1 ≤ n → 2 * Real.sqrt ((n : ℝ) + 1) - 2 ≤ ∑ k ∈ Finset.Icc 1 n, 1 / Real.sqrt (k : ℝ) ∧ ∑ k ∈ Finset.Icc 1 n, 1 / Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt (n : ℝ) - 1 := by
  sorry

end OMA.S_mse_995110
