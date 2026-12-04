import Mathlib

/-!
# 2^10 + 5^12 is composite

The question asks to prove that `2^{10} + 5^{12}` is composite.
Formalized here as: the natural number `2^10 + 5^12` is not prime (it is larger than `1`).

Source: https://math.stackexchange.com/questions/978222
-/

namespace OMA.S_mse_978222

theorem main : 1 < 2 ^ 10 + 5 ^ 12 ∧ ¬ Nat.Prime (2 ^ 10 + 5 ^ 12) := by
  sorry

end OMA.S_mse_978222
