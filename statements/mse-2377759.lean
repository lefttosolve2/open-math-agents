import Mathlib

/-!
# n! (n + 1)! divides (2n)!

The question asks to prove that `(2n)!` is always divisible by `n! · (n + 1)!`. Formalized for every natural `n`.

Source: https://math.stackexchange.com/questions/2377759
-/

namespace OMA.S_mse_2377759

theorem main : ∀ n : ℕ, Nat.factorial n * Nat.factorial (n + 1) ∣ Nat.factorial (2 * n) := by
  sorry

end OMA.S_mse_2377759
