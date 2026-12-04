import Mathlib

/-!
# C(n+2, k+2) = C(n, k+2) + 2 C(n, k+1) + C(n, k)

The question asks to prove `C(n+2, k+2) = C(n, k+2) + 2·C(n, k+1) + C(n, k)`.
Formalized here for natural `n, k`.

Source: https://math.stackexchange.com/questions/719989
-/

namespace OMA.S_mse_719989

theorem main : ∀ n k : ℕ, (n + 2).choose (k + 2) = n.choose (k + 2) + 2 * n.choose (k + 1) + n.choose k := by
  sorry

end OMA.S_mse_719989
