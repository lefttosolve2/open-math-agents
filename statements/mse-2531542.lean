import Mathlib

/-!
# (2n)! > (n!)^2 for n >= 1

The question asks to show by induction that `(2n)! > (n!)²`.
Formalized here for every natural `n ≥ 1` (at `n = 0` both sides are `1`).

Source: https://math.stackexchange.com/questions/2531542
-/

namespace OMA.S_mse_2531542

theorem main : ∀ n : ℕ, 1 ≤ n → Nat.factorial n ^ 2 < Nat.factorial (2 * n) := by
  sorry

end OMA.S_mse_2531542
