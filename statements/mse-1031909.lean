import Mathlib

/-!
# The sum of k/(k+1)! equals 1 - 1/(n+1)!

The question asks for a proof that `1/2! + 2/3! + ... + n/(n+1)! = 1 - 1/(n+1)!`.
Formalized here: for every `n`, `∑_{k=0}^{n-1} (k+1)/(k+2)! = 1 - 1/(n+1)!` in the rationals.

Source: https://math.stackexchange.com/questions/1031909
-/

namespace OMA.S_mse_1031909

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.range n, ((k : ℚ) + 1) / ((k + 2).factorial : ℚ) = 1 - 1 / ((n + 1).factorial : ℚ) := by
  sorry

end OMA.S_mse_1031909
