import Mathlib

/-!
# (1 + 2 + ... + n)^2 = 1^3 + 2^3 + ... + n^3

The question asks to show `(∑_{r=1}^{n} r)^2 = ∑_{r=1}^{n} r^3` (asking for a route that avoids expanding both sides to closed form).
Formalized here for natural `n`.

Source: https://math.stackexchange.com/questions/2437635
-/

namespace OMA.S_mse_2437635

theorem main : ∀ n : ℕ, (∑ r ∈ Finset.Icc 1 n, r) ^ 2 = ∑ r ∈ Finset.Icc 1 n, r ^ 3 := by
  sorry

end OMA.S_mse_2437635
