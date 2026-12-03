import Mathlib

/-!
# The polynomial remainder theorem

The question asks for a proof that dividing `f(x)` by `x - a` leaves the remainder `f(a)`.
Formalized here: over the reals, `f %ₘ (X - C a) = C (f.eval a)`.

Source: https://math.stackexchange.com/questions/1911946
-/

namespace OMA.S_mse_1911946

theorem main : ∀ (p : Polynomial ℝ) (a : ℝ), p %ₘ (Polynomial.X - Polynomial.C a) = Polynomial.C (p.eval a) := by
  sorry

end OMA.S_mse_1911946
