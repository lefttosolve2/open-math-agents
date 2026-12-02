import Mathlib

/-!
# 2^p leaves remainder 2 on division by a prime p ≥ 3

The question asks for a proof that `2^p` divided by `p` has remainder `2` for any prime `p ≥ 3`.
Formalized here: for a prime `p ≥ 3`, `2 ^ p % p = 2`.

Source: https://math.stackexchange.com/questions/1005144
-/

namespace OMA.S_mse_1005144

theorem main : ∀ p : ℕ, p.Prime → 3 ≤ p → 2 ^ p % p = 2 := by
  sorry

end OMA.S_mse_1005144
