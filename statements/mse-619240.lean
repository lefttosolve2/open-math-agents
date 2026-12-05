import Mathlib

/-!
# (n!)^4 ≤ 2^(n² + n) for n ≥ 1

The question asks to prove `(n!)⁴ ≤ 2^(n² + n)` for `n = 1, 2, 3, …`.

Source: https://math.stackexchange.com/questions/619240
-/

namespace OMA.S_mse_619240

theorem main : ∀ n : ℕ, 1 ≤ n → (n.factorial) ^ 4 ≤ 2 ^ (n ^ 2 + n) := by
  sorry

end OMA.S_mse_619240
