import Mathlib

/-!
# Exact error term for the Dirichlet-kernel Fourier integral
Source: https://mathoverflow.net/questions/221602
The asker wants an explicit formula for the error in
`(1/pi) * int f(x) sin(Tx)/x dx = f(0) + error`, for `f` continuous with `f` and `hat f` integrable.
Claim (exact formula, no approximation): with `F(w) = int e^{-2 pi i w x} f(x) dx`,
the error equals `- int_{|w| > T/(2 pi)} F(w) dw`, i.e. the tail of the Fourier transform.
This is the standard consequence of Fourier inversion; it yields any decay estimate
for the error from decay of the Fourier transform.
-/

open MeasureTheory Complex

namespace OMA.S_mo_221602

theorem main : ∀ (f : ℝ → ℂ), Continuous f → Integrable f →
    Integrable (fun w : ℝ => ∫ x : ℝ, Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * w * x)) * f x) →
    ∀ T : ℝ, 0 ≤ T →
    (1 / (Real.pi : ℂ)) * ∫ x : ℝ, ((Real.sin (T * x) / x : ℝ) : ℂ) * f x
      = f 0 - ∫ w in {w : ℝ | T / (2 * Real.pi) < |w|},
          ∫ x : ℝ, Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * w * x)) * f x := by
  sorry

end OMA.S_mo_221602
