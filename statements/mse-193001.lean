import Mathlib

/-!
# Σ_{n=1}^{m} arctan(1/(n² + n + 1)) = arctan(m + 1) − π/4

The question (GRE): evaluate `Σ_{n=1}^{m} arctan(1/(n² + n + 1))` explicitly. Stated: the sum equals `arctan(m + 1) − π/4` for every `m ≥ 0` (the empty sum at `m = 0`). The sum telescopes, since `arctan(n + 1) − arctan(n) = arctan(1/(n² + n + 1))`.

Source: https://math.stackexchange.com/questions/193001
-/

namespace OMA.S_mse_193001

theorem main : ∀ m : ℕ, ∑ n ∈ Finset.Icc 1 m, Real.arctan (1 / ((n : ℝ) ^ 2 + n + 1)) = Real.arctan ((m : ℝ) + 1) - Real.pi / 4 := by
  sorry

end OMA.S_mse_193001
