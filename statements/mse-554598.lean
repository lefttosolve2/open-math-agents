import Mathlib

/-!
# n^2 < n! for every n > 3

The question asks to prove by induction that `n² < n!` for all `n > 3`.
Formalized here for natural `n`.

Source: https://math.stackexchange.com/questions/554598
-/

namespace OMA.S_mse_554598

theorem main : ∀ n : ℕ, 3 < n → n ^ 2 < Nat.factorial n := by
  sorry

end OMA.S_mse_554598
