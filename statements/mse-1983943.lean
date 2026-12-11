import Mathlib

/-!
# Σ_{i=2^n+1}^{2^(n+1)} 1/i ≥ 1/2

The question asks to prove `Σ_{i=2^n+1}^{2^(n+1)} 1/i ≥ 1/2`.
Formalized here for every natural `n`, with the sum over `i ∈ Icc (2^n+1) (2^(n+1))`.

Source: https://math.stackexchange.com/questions/1983943
-/

namespace OMA.S_mse_1983943

theorem main : ∀ n : ℕ, (1 : ℝ) / 2 ≤ ∑ i ∈ Finset.Icc (2 ^ n + 1 : ℕ) (2 ^ (n + 1)), (1 : ℝ) / ((i : ℕ) : ℝ) := by
  sorry

end OMA.S_mse_1983943
