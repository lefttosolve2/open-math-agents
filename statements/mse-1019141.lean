import Mathlib

/-!
# For even n > 0, n² − 1 divides 2^{n!} − 1

The question asks to prove that for any even positive integer `n`, `n² − 1` divides `2^{n!} − 1`.
Formalized here for natural `n`.

Source: https://math.stackexchange.com/questions/1019141
-/

namespace OMA.S_mse_1019141

theorem main : ∀ n : ℕ, 0 < n → Even n → n ^ 2 - 1 ∣ 2 ^ (Nat.factorial n) - 1 := by
  sorry

end OMA.S_mse_1019141
