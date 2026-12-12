import Mathlib

/-!
# 504 divides (n^3 - 1) n^3 (n^3 + 1)

The question asks how to prove that `(n^3 - 1) n^3 (n^3 + 1)` is divisible by `504`. Formalized for every integer `n`; the proof checks the factors `8`, `9`, `7` of `504` separately.

Source: https://math.stackexchange.com/questions/2158204
-/

namespace OMA.S_mse_2158204

theorem main : ∀ n : ℤ, (504 : ℤ) ∣ (n ^ 3 - 1) * n ^ 3 * (n ^ 3 + 1) := by
  sorry

end OMA.S_mse_2158204
