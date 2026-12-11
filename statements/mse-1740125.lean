import Mathlib

/-!
# The only positive integer n with n, n + 2, n + 4 all prime is 3

The question asks for all positive integers `n` such that `n`, `n + 2` and `n + 4` are all prime.
The answer is `n = 3` only.

Source: https://math.stackexchange.com/questions/1740125
-/

namespace OMA.S_mse_1740125

theorem main : {n : ℕ | 0 < n ∧ n.Prime ∧ (n + 2).Prime ∧ (n + 4).Prime} = {3} := by
  sorry

end OMA.S_mse_1740125
