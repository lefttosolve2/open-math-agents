import Mathlib

/-!
# sum_(i=1)^n i/2^i < 2

The question asks to show that `∑_{i=1}^{n} i/2^i < 2`.
Formalized here for every natural `n`, in the rationals.

Source: https://math.stackexchange.com/questions/2172730
-/

namespace OMA.S_mse_2172730

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.Icc 1 n, (i : ℚ) / 2 ^ i < 2 := by
  sorry

end OMA.S_mse_2172730
