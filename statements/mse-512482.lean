import Mathlib

/-!
# The sum of n - 2 for n from 5 to 204

The question asks for the value of `∑_{n=5}^{204} (n - 2)`.
Formalized here: that sum equals `20500`.

Source: https://math.stackexchange.com/questions/512482
-/

namespace OMA.S_mse_512482

theorem main : ∑ n ∈ Finset.Icc 5 204, (n - 2) = 20500 := by
  sorry

end OMA.S_mse_512482
