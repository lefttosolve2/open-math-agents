import Mathlib

/-!
# ∏_{i=1}^n (1 - (1/2)^i) ≥ 1/4 + 1/2^{n+1}

The question asks to prove `∏_{i=1}^n (1 - (1/2)^i) ≥ 1/4 + 1/2^{n+1}` for every integer `n ≥ 1`.
Formalized in ℝ for natural `n ≥ 1`, writing `1/2^{n+1}` as `(1/2)^{n+1}`.

Source: https://math.stackexchange.com/questions/1515273
-/

namespace OMA.S_mse_1515273

theorem main : ∀ n : ℕ, 1 ≤ n → ∏ i ∈ Finset.Icc 1 n, (1 - (1 / 2 : ℝ) ^ i) ≥ 1 / 4 + (1 / 2 : ℝ) ^ (n + 1) := by
  sorry

end OMA.S_mse_1515273
