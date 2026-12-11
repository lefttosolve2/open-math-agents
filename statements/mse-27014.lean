import Mathlib

/-!
# Euclid's lemma for polynomials

The question asks for Euclid's lemma for polynomials.
Formalized here: for real polynomials, an irreducible `p` dividing `a * b` divides `a` or `b`.

Source: https://math.stackexchange.com/questions/27014
-/

namespace OMA.S_mse_27014

theorem main : ∀ p a b : Polynomial ℝ, Irreducible p → p ∣ a * b → p ∣ a ∨ p ∣ b := by
  sorry

end OMA.S_mse_27014
