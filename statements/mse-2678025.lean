import Mathlib

/-!
# (n!)^2 ≥ n^n

The question asks to prove `(n!)^2 ≥ n^n` for natural numbers `n`.
Formalized in ℕ for every `n` (the case `n = 0` reads `1 ≥ 1`).

Source: https://math.stackexchange.com/questions/2678025
-/

namespace OMA.S_mse_2678025

theorem main : ∀ n : ℕ, n ^ n ≤ Nat.factorial n ^ 2 := by
  sorry

end OMA.S_mse_2678025
