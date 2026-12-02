import Mathlib

/-!
# The sum of C(n,2) for n from 2 to m is C(m+1,3)

The question asks for a proof of `∑_{n=2}^m C(n,2) = C(m+1,3)`.
Formalized here: that identity for every natural number `m`.

Source: https://math.stackexchange.com/questions/583402
-/

namespace OMA.S_mse_583402

theorem main : ∀ m : ℕ, ∑ n ∈ Finset.Icc 2 m, n.choose 2 = (m + 1).choose 3 := by
  sorry

end OMA.S_mse_583402
