import Mathlib

/-!
# C(n+m, 2) = nm + C(n, 2) + C(m, 2)

The question asks to prove algebraically that `C(n+m, 2) = nm + C(n, 2) + C(m, 2)`.
Formalized here for all naturals `n, m` with `Nat.choose`.

Source: https://math.stackexchange.com/questions/711311
-/

namespace OMA.S_mse_711311

theorem main : ∀ n m : ℕ, (n + m).choose 2 = n * m + n.choose 2 + m.choose 2 := by
  sorry

end OMA.S_mse_711311
