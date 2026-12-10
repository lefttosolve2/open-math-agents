import Mathlib

namespace OMA.S_mo_207321

/-!
MathOverflow 207321: How did Cole factor 2^67 - 1 in 1903?
https://mathoverflow.net/questions/207321

The 67th Mersenne number `2 ^ 67 - 1` is composite (factored by Frank Nelson Cole in 1903
as `193707721 * 761838257287`).
-/

theorem main :
    ¬ Nat.Prime (2 ^ 67 - 1) := by
  sorry

end OMA.S_mo_207321
