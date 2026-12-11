import Mathlib

/-!
# a ≡ b mod 4 implies 3^a ≡ 3^b mod 10

The question asks to prove `a ≡ b (mod 4) → 3^a ≡ 3^b (mod 10)`. The exponents are taken as natural numbers, so that `3^a` and `3^b` are integers.

Source: https://math.stackexchange.com/questions/2986021
-/

namespace OMA.S_mse_2986021

theorem main : ∀ a b : ℕ, a ≡ b [MOD 4] → 3 ^ a ≡ 3 ^ b [MOD 10] := by
  sorry

end OMA.S_mse_2986021
