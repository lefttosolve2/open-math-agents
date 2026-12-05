import Mathlib

/-!
# Partial sums of 2/(n² - n)

The question asks for a formula for sums of the sequence `2/(n² − n)`.
Formalized here: for every `m`, `∑_{n=2}^{m+1} 2/(n² − n) = 2 − 2/(m+1)`, a telescoping sum.

Source: https://math.stackexchange.com/questions/4570824
-/

namespace OMA.S_mse_4570824

theorem main : ∀ m : ℕ, ∑ i ∈ Finset.range m, (2 : ℚ) / (((i : ℚ) + 2) ^ 2 - ((i : ℚ) + 2)) = 2 - 2 / ((m : ℚ) + 1) := by
  sorry

end OMA.S_mse_4570824
