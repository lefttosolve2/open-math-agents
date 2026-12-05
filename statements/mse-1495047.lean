import Mathlib

/-!
# n^(n-3) >= n! for n = 9, 10, ...

The question asks to show that `n^{n-3} ≥ n!` for `n = 9, 10, …`.
Formalized here for natural `n ≥ 9`.

Source: https://math.stackexchange.com/questions/1495047
-/

namespace OMA.S_mse_1495047

theorem main : ∀ n : ℕ, 9 ≤ n → n.factorial ≤ n ^ (n - 3) := by
  sorry

end OMA.S_mse_1495047
