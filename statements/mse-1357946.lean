import Mathlib

/-!
# Pascal's rule C(n,k) + C(n,k+1) = C(n+1,k+1)

The question asks for an algebraic proof of `C(n,k) + C(n,k+1) = C(n+1,k+1)` for `n > k ≥ 0`.
Formalized here: for natural numbers `n k` with `k < n`, `n.choose k + n.choose (k+1) = (n+1).choose (k+1)`.

Source: https://math.stackexchange.com/questions/1357946
-/

namespace OMA.S_mse_1357946

theorem main : ∀ n k : ℕ, k < n → n.choose k + n.choose (k + 1) = (n + 1).choose (k + 1) := by
  sorry

end OMA.S_mse_1357946
