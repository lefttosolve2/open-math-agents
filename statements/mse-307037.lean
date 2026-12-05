import Mathlib

/-!
# sum_(k=1)^(2n) (-1)^(k+1)/k = sum_(k=1)^n 1/(k+n)

The question asks to prove `∑_{k=1}^{2n} (-1)^{k+1}/k = ∑_{k=1}^{n} 1/(k+n)`.
Formalized here for every natural `n`, in the rationals.

Source: https://math.stackexchange.com/questions/307037
-/

namespace OMA.S_mse_307037

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 (2 * n), (-1 : ℚ) ^ (k + 1) / k = ∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (k + n) := by
  sorry

end OMA.S_mse_307037
