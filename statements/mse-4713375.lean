import Mathlib

/-!
# (-1)^1 + (-1)^2 + ... + (-1)^n = ((-1)^n - 1)/2

The question asks to prove by induction that `(-1)^1 + (-1)^2 + ... + (-1)^n = ((-1)^n - 1)/2`.
Formalized here for every natural `n`, with real values.

Source: https://math.stackexchange.com/questions/4713375
-/

namespace OMA.S_mse_4713375

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.Icc 1 n, (-1 : ℝ) ^ i = ((-1 : ℝ) ^ n - 1) / 2 := by
  sorry

end OMA.S_mse_4713375
