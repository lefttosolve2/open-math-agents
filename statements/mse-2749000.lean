import Mathlib

/-!
# In any field, x³ + x² + 1 divides x²⁰¹⁸ + ax³ + bx + c for some a, b, c

The question: prove that in a field `F` there are `a, b, c ∈ F` such that `x³ + x² + 1` divides `x²⁰¹⁸ + ax³ + bx + c`. Write `x²⁰¹⁸ = (x³ + x² + 1)q + r₀ + r₁x + r₂x²` (division by a monic cubic). Then `a = r₂`, `b = −r₁`, `c = r₂ − r₀` work, since the difference is `r₂(x³ + x² + 1)`.

Source: https://math.stackexchange.com/questions/2749000
-/

namespace OMA.S_mse_2749000

theorem main : ∀ (F : Type) [Field F], ∃ a b c : F, (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1 : Polynomial F) ∣ Polynomial.X ^ 2018 + Polynomial.C a * Polynomial.X ^ 3 + Polynomial.C b * Polynomial.X + Polynomial.C c := by
  sorry

end OMA.S_mse_2749000
