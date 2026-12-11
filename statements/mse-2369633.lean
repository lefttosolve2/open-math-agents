import Mathlib

/-!
# ℤ₃[x]/⟨x² + x + 1⟩ is not a field

The question: show `ℤ₃[x]/⟨x² + x + 1⟩` is not a field. In `ℤ₃[x]`, `x² + x + 1 = (x + 2)²`. If the ideal were maximal it would be prime, so `x + 2` would lie in it, which is impossible since `x² + x + 1` has degree 2 and `x + 2` has degree 1.

Source: https://math.stackexchange.com/questions/2369633
-/

namespace OMA.S_mse_2369633

theorem main : ¬ IsField (Polynomial (ZMod 3) ⧸ (Ideal.span {Polynomial.X ^ 2 + Polynomial.X + 1} : Ideal (Polynomial (ZMod 3)))) := by
  sorry

end OMA.S_mse_2369633
