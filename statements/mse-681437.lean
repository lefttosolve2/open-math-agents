import Mathlib

/-!
# If 3 divides n³ then 3 divides n

The question asks for a proof that if the cube of `n` is divisible by `3`, then `n` is divisible by `3`.
Formalized here: for a natural number `n`, `3 ∣ n ^ 3` implies `3 ∣ n`.

Source: https://math.stackexchange.com/questions/681437
-/

namespace OMA.S_mse_681437

theorem main : ∀ n : ℕ, 3 ∣ n ^ 3 → 3 ∣ n := by
  sorry

end OMA.S_mse_681437
