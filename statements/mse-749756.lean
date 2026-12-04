import Mathlib

/-!
# (2m+1)^2 - 4(2n+1) is never a perfect square

The question asks to prove that `(2m+1)^2 - 4(2n+1)` can never be a perfect square, where `m, n` are integers.
Formalized here as: no integer `k` has `k^2 = (2m+1)^2 - 4(2n+1)`.

Source: https://math.stackexchange.com/questions/749756
-/

namespace OMA.S_mse_749756

theorem main : ∀ m n : ℤ, ¬ ∃ k : ℤ, (2 * m + 1) ^ 2 - 4 * (2 * n + 1) = k ^ 2 := by
  sorry

end OMA.S_mse_749756
