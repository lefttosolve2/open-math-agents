import Mathlib

/-!
# A real polynomial with p(x) = p(x + 3) for all x is constant

The question: determine the polynomials `p` with `p(x) = p(x + 3)`. Stated over `ℝ`: every such polynomial is a constant `C c`. The polynomial `p − p(0)` vanishes at `0, 3, 6, 9, …`, infinitely many points, so it is zero.

Source: https://math.stackexchange.com/questions/339732
-/

namespace OMA.S_mse_339732

theorem main : ∀ p : Polynomial ℝ, (∀ x : ℝ, p.eval x = p.eval (x + 3)) → ∃ c : ℝ, p = Polynomial.C c := by
  sorry

end OMA.S_mse_339732
