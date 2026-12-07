import Mathlib

/-!
# ∑_{i=1}^n i·2^i = (n − 1)·2^{n+1} + 2

The question: prove by induction that `∑_{i=1}^{n} i·2^i = (n − 1)·2^{n+1} + 2`. Integer values; the identity also holds at `n = 0`, so no lower bound on `n` is needed. The step adds `(k + 1)·2^{k+1}` to both sides.

Source: https://math.stackexchange.com/questions/2940084
-/

namespace OMA.S_mse_2940084

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.Icc 1 n, (i : ℤ) * 2 ^ i = ((n : ℤ) - 1) * 2 ^ (n + 1) + 2 := by
  sorry

end OMA.S_mse_2940084
