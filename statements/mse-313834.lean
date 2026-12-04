import Mathlib

/-!
# 1 + 1/√2 + ... + 1/√n > 2(√(n+1) - 1)

The question asks to prove by induction that `1 + 1/√2 + 1/√3 + ... + 1/√n > 2(√(n+1) - 1)`.
Formalized for natural `n ≥ 1` as a finite sum over `k = 1, ..., n` in ℝ.

Source: https://math.stackexchange.com/questions/313834
-/

namespace OMA.S_mse_313834

theorem main : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc (1 : ℕ) n, (1 : ℝ) / Real.sqrt (k : ℝ) > 2 * (Real.sqrt ((n : ℝ) + 1) - 1) := by
  sorry

end OMA.S_mse_313834
