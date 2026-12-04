import Mathlib

/-!
# n^n is greater than 1·3·5···(2n-1)

The question asks to prove that `n^n` is greater than `1·3·5···(2n-1)`.
Formalized here for natural `n ≥ 2` (at `n = 1` both sides equal 1), with the product written as `∏_{i<n} (2i+1)`.

Source: https://math.stackexchange.com/questions/1876503
-/

namespace OMA.S_mse_1876503

theorem main : ∀ n : ℕ, 2 ≤ n → ∏ i ∈ Finset.range n, (2 * i + 1) < n ^ n := by
  sorry

end OMA.S_mse_1876503
