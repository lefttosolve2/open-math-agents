import Mathlib

/-!
# The repunit with 91 ones is composite

The question asks how to prove that the number `11…1` with exactly `91` ones is composite.
Formalized here with the repunit written as `(10^91 - 1) / 9`; it is not prime (it is larger than `1`).

Source: https://math.stackexchange.com/questions/2192249
-/

namespace OMA.S_mse_2192249

theorem main : 1 < (10 ^ 91 - 1) / 9 ∧ ¬ Nat.Prime ((10 ^ 91 - 1) / 9) := by
  sorry

end OMA.S_mse_2192249
