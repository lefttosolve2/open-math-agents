import Mathlib

/-!
# [1 + 3 + ... + (2n-1)]^m = n^(2m)

The question asks to prove, for all `m, n ∈ ℕ`, that `[1 + 3 + ⋯ + (2n - 1)]^m = n^{2m}`.
Formalized here with the odd numbers written as `2i + 1` for `i = 0, …, n - 1`.

Source: https://math.stackexchange.com/questions/485916
-/

namespace OMA.S_mse_485916

theorem main : ∀ m n : ℕ, (∑ i ∈ Finset.range n, (2 * i + 1)) ^ m = n ^ (2 * m) := by
  sorry

end OMA.S_mse_485916
