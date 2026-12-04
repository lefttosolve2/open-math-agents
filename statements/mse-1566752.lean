import Mathlib

/-!
# No integer of the form 7k + 3 is a perfect square

The question asks to prove that no integer of the form `7k + 3` (`k ∈ ℤ`) is a perfect square.
Formalized here: for all integers `k, n`, `n^2 ≠ 7k + 3`.

Source: https://math.stackexchange.com/questions/1566752
-/

namespace OMA.S_mse_1566752

theorem main : ∀ k n : ℤ, n ^ 2 ≠ 7 * k + 3 := by
  sorry

end OMA.S_mse_1566752
