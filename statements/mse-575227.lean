import Mathlib

/-!
# Sum of 3/4^i for i = 1..n is less than 1

The question asks to prove by induction that `∑_{i=1}^n 3/4^i < 1` for all `n ≥ 2`.
Formalized here over `ℝ` for natural `n ≥ 2`, with the sum over `Finset.Icc 1 n`.

Source: https://math.stackexchange.com/questions/575227
-/

namespace OMA.S_mse_575227

theorem main : ∀ n : ℕ, 2 ≤ n → ∑ i ∈ Finset.Icc 1 n, (3 : ℝ) / 4 ^ i < 1 := by
  sorry

end OMA.S_mse_575227
