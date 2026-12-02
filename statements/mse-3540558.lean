import Mathlib

/-!
# 5 + 5^2 + ... + 5^150 is divisible by 930

The question asks for a proof that `n = 5 + 5^2 + 5^3 + ... + 5^150` is divisible by `930`.
Formalized here: `930` divides `∑ i < 150, 5 ^ (i + 1)`.

Source: https://math.stackexchange.com/questions/3540558
-/

namespace OMA.S_mse_3540558

theorem main : 930 ∣ ∑ i ∈ Finset.range 150, 5 ^ (i + 1) := by
  sorry

end OMA.S_mse_3540558
