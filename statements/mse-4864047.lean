import Mathlib

/-!
# Reflecting the index in n! times a sum of reciprocal factorials

The question asks why `n! ∑_{k=0}^n 1/(n-k)! = n! ∑_{k=0}^n 1/k!`.
Formalized here: for every `n`, `∑_{k=0}^n n!/(n-k)! = ∑_{k=0}^n n!/k!` in the rationals.

Source: https://math.stackexchange.com/questions/4864047
-/

namespace OMA.S_mse_4864047

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), (n.factorial : ℚ) / ((n - k).factorial : ℚ) =
    ∑ k ∈ Finset.range (n + 1), (n.factorial : ℚ) / (k.factorial : ℚ) := by
  sorry

end OMA.S_mse_4864047
