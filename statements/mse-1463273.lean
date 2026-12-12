import Mathlib

/-!
# There is a perfect square between n and 2n

The question asks to prove by induction that for every natural `n` there is an `m` with `n ≤ m² ≤ 2n`.
Formalized here for every `n ≥ 1`.

Source: https://math.stackexchange.com/questions/1463273
-/

namespace OMA.S_mse_1463273

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, n ≤ m ^ 2 ∧ m ^ 2 ≤ 2 * n := by
  sorry

end OMA.S_mse_1463273
