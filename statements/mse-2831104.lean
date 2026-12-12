import Mathlib

/-!
# 1/(2 sqrt 1) + 1/(3 sqrt 2) + ... + 1/((n+1) sqrt n) < 2

The question asks to prove, for every positive integer `n`, `1/(2√1) + 1/(3√2) + ... + 1/((n+1)√n) < 2`.
Formalized here for natural `n ≥ 1` with real values.

Source: https://math.stackexchange.com/questions/2831104
-/

namespace OMA.S_mse_2831104

theorem main : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, 1 / (((k : ℝ) + 1) * Real.sqrt k) < 2 := by
  sorry

end OMA.S_mse_2831104
