import Mathlib

/-!
# 1 + 3 + 5 + ... + (2n-1) = n·n

The question asks for a direct proof that `1 + 3 + 5 + ... + (2n - 1) = n·n`.
Formalized here as a sum over `Finset.range n` of `2i + 1`.

Source: https://math.stackexchange.com/questions/136237
-/

namespace OMA.S_mse_136237

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.range n, (2 * i + 1) = n * n := by
  sorry

end OMA.S_mse_136237
