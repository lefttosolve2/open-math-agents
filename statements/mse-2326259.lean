import Mathlib

/-!
# The ideal (X², X + 1) is principal in ℤ[X] and in ℚ[X]

The question: decide whether `I = ⟨X², X + 1⟩` is principal in `ℤ[X]` and in `ℚ[X]`. It is principal in both, because it is the whole ring: `1 = X² + (1 − X)(X + 1)`, so `I = ⟨1⟩`.

Source: https://math.stackexchange.com/questions/2326259
-/

namespace OMA.S_mse_2326259

theorem main : (Ideal.span {Polynomial.X ^ 2, Polynomial.X + 1} : Ideal (Polynomial ℤ)).IsPrincipal ∧ (Ideal.span {Polynomial.X ^ 2, Polynomial.X + 1} : Ideal (Polynomial ℚ)).IsPrincipal := by
  sorry

end OMA.S_mse_2326259
