import Mathlib

/-!
# sum_(i=1)^n 1/i^2 <= 2 - 1/n

The question asks to prove `∑_{i=1}^{n} 1/i^2 ≤ 2 - 1/n` for all natural `n`, starting from `n = 1`.
Formalized here for natural `n ≥ 1`, in the rationals.

Source: https://math.stackexchange.com/questions/3916502
-/

namespace OMA.S_mse_3916502

theorem main : ∀ n : ℕ, 1 ≤ n → ∑ i ∈ Finset.Icc 1 n, (1 : ℚ) / (i : ℚ) ^ 2 ≤ 2 - 1 / n := by
  sorry

end OMA.S_mse_3916502
