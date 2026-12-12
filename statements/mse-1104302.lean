import Mathlib

/-!
# sum_(k=1)^m 1/(k(k+1)) = 1 - 1/(m+1)

The question asks to prove `∑_{k=1}^{m} 1/(k(k+1)) = 1 - 1/(m+1)`.
Formalized here for every natural `m`, in the rationals.

Source: https://math.stackexchange.com/questions/1104302
-/

namespace OMA.S_mse_1104302

theorem main : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 m, (1 : ℚ) / (k * (k + 1)) = 1 - 1 / (m + 1) := by
  sorry

end OMA.S_mse_1104302
