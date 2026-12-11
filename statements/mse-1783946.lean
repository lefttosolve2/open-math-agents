import Mathlib

/-!
# The positive n with n^2 + n + 43 a perfect square are 2, 13, 42

The question asks for all positive integers `n` such that `n^2 + n + 43` is a perfect square. The answer is `n ∈ {2, 13, 42}` (giving `7^2`, `15^2`, `43^2`).

Source: https://math.stackexchange.com/questions/1783946
-/

namespace OMA.S_mse_1783946

theorem main : {n : ℕ | 0 < n ∧ ∃ m : ℕ, n ^ 2 + n + 43 = m ^ 2} = {2, 13, 42} := by
  sorry

end OMA.S_mse_1783946
