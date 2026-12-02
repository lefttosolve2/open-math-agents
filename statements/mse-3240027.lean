import Mathlib

/-!
# The hockey stick identity: the sum of C(r+k, r) is C(r+n+1, r+1)

The question asks for a lattice-path proof of `∑_{k=0}^n C(r+k, r) = C(r+n+1, r+1)`.
Formalized here: that identity in the natural numbers.

Source: https://math.stackexchange.com/questions/3240027
-/

namespace OMA.S_mse_3240027

theorem main : ∀ r n : ℕ, ∑ k ∈ Finset.range (n + 1), (r + k).choose r = (r + n + 1).choose (r + 1) := by
  sorry

end OMA.S_mse_3240027
