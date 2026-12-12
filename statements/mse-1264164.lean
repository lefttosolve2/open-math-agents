import Mathlib

/-!
# The product of two consecutive integers ends in 0, 2 or 6

The question asks to prove that if `n` is a product of two consecutive integers, its units digit is `0, 2` or `6`. Formalized as `n = k(k + 1)` for natural `k`; for negative `k`, `k(k + 1) = m(m + 1)` with `m = -k - 1 ≥ 0`.

Source: https://math.stackexchange.com/questions/1264164
-/

namespace OMA.S_mse_1264164

theorem main : ∀ k : ℕ, (k * (k + 1)) % 10 = 0 ∨ (k * (k + 1)) % 10 = 2 ∨ (k * (k + 1)) % 10 = 6 := by
  sorry

end OMA.S_mse_1264164
