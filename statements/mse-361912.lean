import Mathlib

/-!
# C(n,r) ≤ 2^n

The question asks to show that `C(n, r) ≤ 2^n`.
Formalized here: `∀ n r : ℕ, n.choose r ≤ 2 ^ n`.

Source: https://math.stackexchange.com/questions/361912
-/

namespace OMA.S_mse_361912

theorem main : ∀ n r : ℕ, n.choose r ≤ 2 ^ n := by
  sorry

end OMA.S_mse_361912
