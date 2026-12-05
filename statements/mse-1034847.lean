import Mathlib

/-!
# n^2 ≤ n! for n ≥ 4

The question asks for an induction proof that `n^2 ≤ n!` for `n ≥ 4`.
Formalized here: for natural `n ≥ 4`, `n^2 ≤ n!`.

Source: https://math.stackexchange.com/questions/1034847
-/

namespace OMA.S_mse_1034847

theorem main : ∀ n : ℕ, 4 ≤ n → n ^ 2 ≤ Nat.factorial n := by
  sorry

end OMA.S_mse_1034847
