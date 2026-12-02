import Mathlib

/-!
# m^4 + n^2 = 2017^2017 has an integer solution

The question asks for a proof that there are integers `m` and `n` with `m^4 + n^2 = 2017^2017`.
Formalized here: there exist integers `m, n` with `m ^ 4 + n ^ 2 = 2017 ^ 2017`.

Source: https://math.stackexchange.com/questions/2202953
-/

namespace OMA.S_mse_2202953

theorem main : ∃ m n : ℤ, m ^ 4 + n ^ 2 = 2017 ^ 2017 := by
  sorry

end OMA.S_mse_2202953
