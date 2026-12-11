import Mathlib

/-!
# n^4 + n^3 + n^2 + n + 1 is a perfect square for positive n only at n = 3

The question asks whether there are positive `n` for which `n^4 + n^3 + n^2 + n + 1` is a perfect square.
There is exactly one, `n = 3` (value `121 = 11^2`). Formalized here as the full solution set over `ℕ`.

Source: https://math.stackexchange.com/questions/116064
-/

namespace OMA.S_mse_116064

theorem main : {n : ℕ | 0 < n ∧ ∃ m : ℕ, n ^ 4 + n ^ 3 + n ^ 2 + n + 1 = m ^ 2} = {3} := by
  sorry

end OMA.S_mse_116064
