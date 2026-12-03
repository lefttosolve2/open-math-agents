import Mathlib

/-!
# The sum of C(i, 2) equals C(n+1, 3)

The question asks how to show `∑_{i=1}^n C(i,2) = C(n+1,3)`.
Formalized here: for every `n`, `∑_{i=0}^{n} C(i,2) = C(n+1,3)`, the terms with `i < 2` being zero.

Source: https://math.stackexchange.com/questions/707256
-/

namespace OMA.S_mse_707256

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), Nat.choose i 2 = Nat.choose (n + 1) 3 := by
  sorry

end OMA.S_mse_707256
