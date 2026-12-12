import Mathlib

/-!
# 2^(2^(6k) · 4) ≡ 2^4 (mod 19) for all k ≥ 0

The question asks to prove that for all integers `k ≥ 0`, `2^(2^(6k) · 4) ≡ 2^4 (mod 19)`.

Source: https://math.stackexchange.com/questions/3949047
-/

namespace OMA.S_mse_3949047

theorem main : ∀ k : ℕ, 2 ^ (2 ^ (6 * k) * 4) ≡ 2 ^ 4 [MOD 19] := by
  sorry

end OMA.S_mse_3949047
