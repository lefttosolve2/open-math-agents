import Mathlib

/-!
# 1·1! + 2·2! + ... + n·n! = (n+1)! - 1

The question asks for an induction proof of `1·1! + 2·2! + ... + n·n! = (n+1)! - 1`.
Formalized here: for every `n`, `∑_{i<n} (i+1)·(i+1)! + 1 = (n+1)!`.

Source: https://math.stackexchange.com/questions/1745647
-/

namespace OMA.S_mse_1745647

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.range n, (i + 1) * (i + 1).factorial + 1 = (n + 1).factorial := by
  sorry

end OMA.S_mse_1745647
