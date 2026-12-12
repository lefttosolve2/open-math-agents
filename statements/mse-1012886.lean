import Mathlib

/-!
# 11111111 is divisible by 73; its prime factorization

The question asks why `11111111` is divisible by `73` and for all of its prime factors.
Formalized here: `11111111 = 11 * 73 * 101 * 137` with `11`, `73`, `101` and `137` prime.

Source: https://math.stackexchange.com/questions/1012886
-/

namespace OMA.S_mse_1012886

theorem main : (11111111 : ℕ) = 11 * 73 * 101 * 137 ∧ Nat.Prime 11 ∧ Nat.Prime 73 ∧ Nat.Prime 101 ∧ Nat.Prime 137 := by
  sorry

end OMA.S_mse_1012886
