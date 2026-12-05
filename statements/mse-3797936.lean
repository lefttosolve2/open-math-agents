import Mathlib

/-!
# 7^(2(n^2 + n)) ≡ 1 (mod 60)

The question asks to show that `7^(2(n^2 + n)) ≡ 1 (mod 60)` for all `n ∈ ℕ`.

Source: https://math.stackexchange.com/questions/3797936
-/

namespace OMA.S_mse_3797936

theorem main : ∀ n : ℕ, 7 ^ (2 * (n ^ 2 + n)) ≡ 1 [MOD 60] := by
  sorry

end OMA.S_mse_3797936
