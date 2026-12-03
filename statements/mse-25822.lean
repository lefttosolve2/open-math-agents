import Mathlib

/-!
# A polynomial of degree n has at most n roots

The question asks for a proof that a polynomial of degree `n` has at most `n` roots.
Formalized here: the number of distinct roots of a real polynomial is at most its degree.

Source: https://math.stackexchange.com/questions/25822
-/

namespace OMA.S_mse_25822

theorem main : ∀ p : Polynomial ℝ, p.roots.toFinset.card ≤ p.natDegree := by
  sorry

end OMA.S_mse_25822
