import Mathlib

/-!
# ∑_{k=1}^{n} (k + 2)/(k(k + 1)2ᵏ⁺¹) = 1/2 − 1/((n + 1)2ⁿ⁺¹)

The question: prove `∑_{k=1}^{n} (k + 2)/(k(k + 1)2^{k+1}) = 1/2 − 1/((n + 1)2^{n+1})` by induction and finish the step. Stated for every `n` (both sides are `0` at `n = 0`). The step is `−1/((n + 1)2^{n+1}) + (n + 3)/((n + 1)(n + 2)2^{n+2}) = −1/((n + 2)2^{n+2})`.

Source: https://math.stackexchange.com/questions/3162553
-/

namespace OMA.S_mse_3162553

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) + 2) / ((k : ℝ) * ((k : ℝ) + 1) * 2 ^ (k + 1)) = 1 / 2 - 1 / (((n : ℝ) + 1) * 2 ^ (n + 1)) := by
  sorry

end OMA.S_mse_3162553
