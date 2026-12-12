import Mathlib

/-!
# C(r,r) + C(r+1,r) + ... + C(n,r) = C(n+1,r+1)

The question asks to prove `C(r,r) + C(r+1,r) + ... + C(n,r) = C(n+1,r+1)` for positive integers `n ≥ r`.
Formalized here with natural numbers `0 < r ≤ n`.

Source: https://math.stackexchange.com/questions/1031651
-/

namespace OMA.S_mse_1031651

theorem main : ∀ n r : ℕ, 0 < n → 0 < r → r ≤ n → ∑ i ∈ Finset.Icc r n, i.choose r = (n + 1).choose (r + 1) := by
  sorry

end OMA.S_mse_1031651
