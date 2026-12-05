import Mathlib

/-!
# H_1 + ... + H_n = (n+1) H_n - n

The question: with `H_n = ∑_{i=1}^n 1/i`, prove `∑_{i=1}^n H_i = (n + 1) H_n - n` for every natural `n`. Formalized over `ℚ`.

Source: https://math.stackexchange.com/questions/1006850
-/

namespace OMA.S_mse_1006850

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.Icc 1 n, (∑ j ∈ Finset.Icc 1 i, (1 : ℚ) / j) = ((n : ℚ) + 1) * (∑ j ∈ Finset.Icc 1 n, (1 : ℚ) / j) - n := by
  sorry

end OMA.S_mse_1006850
