import Mathlib

/-!
# 341 is not prime, shown by Fermat's little theorem with base 7

If `341` were prime, Fermat's little theorem would give `7^340 ≡ 1 (mod 341)`. It does not, so `341` is
not prime.

Source: https://math.stackexchange.com/questions/2167609
-/

namespace OMA.S_mse_2167609

theorem main : ¬ Nat.Prime 341 ∧ ¬ (7 ^ 340 ≡ 1 [MOD 341]) := by
  sorry

end OMA.S_mse_2167609
