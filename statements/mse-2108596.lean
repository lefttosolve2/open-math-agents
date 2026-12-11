import Mathlib

/-!
# Sum of 1/(k(k+1)(k+2)) for k = 1..n

The question asks for a formula for `∑_{k=1}^{n} 1/(k(k+1)(k+2))`.
Formalized here over `ℚ`: the sum equals `1/4 - 1/(2(n+1)(n+2))` for every `n`.

Source: https://math.stackexchange.com/questions/2108596
-/

namespace OMA.S_mse_2108596

theorem main : ∀ n : ℕ, (∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (k * (k + 1) * (k + 2))) = 1 / 4 - 1 / (2 * (n + 1) * (n + 2)) := by
  sorry

end OMA.S_mse_2108596
