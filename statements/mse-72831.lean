import Mathlib

/-!
# n < n! for n > 2

The question asks for a proof by induction that `n < n!` for `n > 2`.
Formalized here: for every natural number `n > 2`, `n < n!`.

Source: https://math.stackexchange.com/questions/72831
-/

namespace OMA.S_mse_72831

theorem main : ∀ n : ℕ, 2 < n → n < Nat.factorial n := by
  sorry

end OMA.S_mse_72831
