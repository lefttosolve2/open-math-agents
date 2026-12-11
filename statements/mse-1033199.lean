import Mathlib

/-!
# 2ⁿ ≢ 1 (mod n) for every n > 1

The question asks to prove that `2ⁿ ≢ 1 (mod n)` for any `n > 1`.

Source: https://math.stackexchange.com/questions/1033199
-/

namespace OMA.S_mse_1033199

theorem main : ∀ n : ℕ, 1 < n → ¬ 2 ^ n ≡ 1 [MOD n] := by
  sorry

end OMA.S_mse_1033199
