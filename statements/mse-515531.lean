import Mathlib

/-!
# m^2 + m + 1 = n^2 has no solution in positive integers

The question asks to prove that there exist no positive integers `m` and `n` with `m^2 + m + 1 = n^2`.

Source: https://math.stackexchange.com/questions/515531
-/

namespace OMA.S_mse_515531

theorem main : ¬ ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m ^ 2 + m + 1 = n ^ 2 := by
  sorry

end OMA.S_mse_515531
