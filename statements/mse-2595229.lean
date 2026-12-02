import Mathlib

/-!
# A polynomial with f'(a) = f'''(a) = 0 but f''(a) ≠ 0

The question asks whether a polynomial can have `f'(a) = f'''(a) = 0` while `f''(a) ≠ 0`.
Formalized here: there is a real polynomial `f` and a point `a` with that property (take `f = x^2`, `a = 0`).

Source: https://math.stackexchange.com/questions/2595229
-/

namespace OMA.S_mse_2595229

theorem main : ∃ (f : Polynomial ℝ) (a : ℝ), (Polynomial.derivative f).eval a = 0 ∧ (Polynomial.derivative (Polynomial.derivative (Polynomial.derivative f))).eval a = 0 ∧ (Polynomial.derivative (Polynomial.derivative f)).eval a ≠ 0 := by
  sorry

end OMA.S_mse_2595229
