import Mathlib

/-!
# Every composite Fermat number is a base-2 pseudoprime

The question asks to show that every composite Fermat number `F_m = 2^(2^m) + 1` is a pseudoprime to base `2`, i.e. `2^(F_m - 1) ≡ 1 (mod F_m)`. Here `F_m - 1 = 2^(2^m)`.

Source: https://math.stackexchange.com/questions/2176998
-/

namespace OMA.S_mse_2176998

theorem main : ∀ m : ℕ, ¬ (2 ^ 2 ^ m + 1).Prime → 2 ^ (2 ^ 2 ^ m) ≡ 1 [MOD 2 ^ 2 ^ m + 1] := by
  sorry

end OMA.S_mse_2176998
