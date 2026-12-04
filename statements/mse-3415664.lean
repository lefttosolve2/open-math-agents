import Mathlib

/-!
# The possible values of gcd(n^2 + 2, n^4 + 4) are 1 and 2

The question asks for all possible values of `gcd(n^2 + 2, n^4 + 4)` for natural `n`.
They are `1` (odd `n`) and `2` (even `n`). Formalized here for positive natural `n` as the set of values `{1, 2}`.

Source: https://math.stackexchange.com/questions/3415664
-/

namespace OMA.S_mse_3415664

theorem main : {g : ℕ | ∃ n : ℕ, 0 < n ∧ Nat.gcd (n ^ 2 + 2) (n ^ 4 + 4) = g} = {1, 2} := by
  sorry

end OMA.S_mse_3415664
