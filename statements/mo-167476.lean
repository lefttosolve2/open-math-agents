import Mathlib

/-!
# Hilbert-Schmidt condition in the Gaussian measurement-error model
Source: https://mathoverflow.net/questions/167476

The asker considers W = X + U with X, U independent and the conditional expectation
operator E_W : L2(P_X) -> L2(P_W), which has the kernel
k(x, w) = f_U(w - x) / f_W(w) with respect to P_X x P_W, and asks when the
Hilbert-Schmidt assumption  int int k(x,w)^2 f_X(x) f_W(w) dx dw < infinity  is reasonable,
in particular in the measurement error case.

Claim: for the classical Gaussian measurement-error model X ~ N(0, s), U ~ N(0, u)
(s, u > 0), f_W is the convolution f_X * f_U (the density of W = X + U), the function
(x, w) -> k(x,w)^2 f_X(x) f_W(w) is integrable on R x R, and its integral (the squared
Hilbert-Schmidt norm of E_W) equals exactly 1 + s / u.  So the assumption holds
in this model, and E_W is Hilbert-Schmidt (hence compact).
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace OMA.S_mo_167476

/-- The density of `W = X + U` as the convolution of the densities of `X ~ N(0,s)` and
`U ~ N(0,u)`. -/
noncomputable def fW (s u : ℝ≥0) (w : ℝ) : ℝ :=
  ∫ x, gaussianPDFReal 0 s x * gaussianPDFReal 0 u (w - x)

/-- The kernel `k(x,w) = f_U(w-x) / f_W(w)` of the conditional expectation operator. -/
noncomputable def kern (s u : ℝ≥0) (x w : ℝ) : ℝ :=
  gaussianPDFReal 0 u (w - x) / fW s u w

theorem main : ∀ s u : ℝ≥0, 0 < s → 0 < u →
    Integrable (fun p : ℝ × ℝ =>
      kern s u p.1 p.2 ^ 2 * gaussianPDFReal 0 s p.1 * fW s u p.2) ∧
    ∫ p : ℝ × ℝ, kern s u p.1 p.2 ^ 2 * gaussianPDFReal 0 s p.1 * fW s u p.2
      = 1 + (s : ℝ) / u := by
  sorry

end OMA.S_mo_167476
