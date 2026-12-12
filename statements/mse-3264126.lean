import Mathlib

/-!
# Σ_{k=0}^n (2k+1)·C(n,k) = (n+1)·2ⁿ

The question asks for a closed formula for `Σ_{k=0}^n (2k + 1)·C(n, k)` and a proof of it. Answer: `(n + 1)·2ⁿ`.

Source: https://math.stackexchange.com/questions/3264126
-/

namespace OMA.S_mse_3264126

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), (2 * k + 1) * n.choose k = (n + 1) * 2 ^ n := by
  sorry

end OMA.S_mse_3264126
