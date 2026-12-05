import Mathlib

/-!
# 10^{3n} + 1 is not prime for n ≥ 1

The question asks to show that the number `100…01` with `3n − 1` zeros (`n ∈ ℕ`), that is `10^{3n} + 1`, is not prime.
Formalized here for natural `n ≥ 1`.

Source: https://math.stackexchange.com/questions/2509211
-/

namespace OMA.S_mse_2509211

theorem main : ∀ n : ℕ, 1 ≤ n → ¬ (10 ^ (3 * n) + 1).Prime := by
  sorry

end OMA.S_mse_2509211
