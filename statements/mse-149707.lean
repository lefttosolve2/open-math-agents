import Mathlib

/-!
# A prime p divides C(p,r) for 1 ≤ r ≤ p-1

The question asks for a proof that a prime `p` divides `C(p,r)` for `r = 1, …, p-1`.
Formalized here: that statement.

Source: https://math.stackexchange.com/questions/149707
-/

namespace OMA.S_mse_149707

theorem main : ∀ p r : ℕ, p.Prime → 1 ≤ r → r < p → p ∣ p.choose r := by
  sorry

end OMA.S_mse_149707
