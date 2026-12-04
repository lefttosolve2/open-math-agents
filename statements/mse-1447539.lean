import Mathlib

/-!
# (2n)! / (2^n n!) is an integer

The question asks to prove that `(2n)! / (2^n n!)` is always an integer.
Formalized here as the divisibility `2^n * n! ∣ (2n)!` for every natural `n`.

Source: https://math.stackexchange.com/questions/1447539
-/

namespace OMA.S_mse_1447539

theorem main : ∀ n : ℕ, 2 ^ n * n.factorial ∣ (2 * n).factorial := by
  sorry

end OMA.S_mse_1447539
