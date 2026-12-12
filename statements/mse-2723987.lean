import Mathlib

/-!
# 1·2 + 2·2^2 + ... + n·2^n = 2[1 + (n-1)2^n]

The question asks to prove by induction that `1·2 + 2·2^2 + 3·2^3 + ... + n·2^n = 2[1 + (n-1)2^n]`.
Formalized in ℤ for every natural `n` (both sides are 0 at `n = 0`).

Source: https://math.stackexchange.com/questions/2723987
-/

namespace OMA.S_mse_2723987

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (k : ℤ) * 2 ^ k = 2 * (1 + ((n : ℤ) - 1) * 2 ^ n) := by
  sorry

end OMA.S_mse_2723987
