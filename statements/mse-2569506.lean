import Mathlib

/-!
# C(n,1) + 6 C(n,2) + 6 C(n,3) = n^3

The question asks to show that `C(n,1) + 6 C(n,2) + 6 C(n,3) = n^3`. Formalized for every natural `n`.

Source: https://math.stackexchange.com/questions/2569506
-/

namespace OMA.S_mse_2569506

theorem main : ∀ n : ℕ, n.choose 1 + 6 * n.choose 2 + 6 * n.choose 3 = n ^ 3 := by
  sorry

end OMA.S_mse_2569506
