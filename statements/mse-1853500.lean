import Mathlib

/-!
# 1·2 + 2·3 + ... + n(n+1) = n(n+1)(n+2)/3

The question asks for a proof of `1·2 + 2·3 + ... + n(n+1) = n(n+1)(n+2)/3`.
Formalized here: `3 · ∑_{i<n} (i+1)(i+2) = n(n+1)(n+2)`.

Source: https://math.stackexchange.com/questions/1853500
-/

namespace OMA.S_mse_1853500

theorem main : ∀ n : ℕ, 3 * ∑ i ∈ Finset.range n, (i + 1) * (i + 2) = n * (n + 1) * (n + 2) := by
  sorry

end OMA.S_mse_1853500
