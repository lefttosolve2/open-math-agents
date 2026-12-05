import Mathlib

/-!
# Sum of 2/3^i equals 1 - (1/3)^n

The question asks for a proof that `2/3 + 2/9 + ⋯ + 2/3ⁿ = 1 − (1/3)ⁿ`.
Formalized here: for every `n`, `∑_{i=1}^n 2/3^i = 1 - (1/3)^n` in `ℝ`.

Source: https://math.stackexchange.com/questions/1325942
-/

namespace OMA.S_mse_1325942

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.Icc 1 n, (2 : ℝ) / 3 ^ i = 1 - (1 / 3) ^ n := by
  sorry

end OMA.S_mse_1325942
