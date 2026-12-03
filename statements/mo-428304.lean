import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# A polynomial evaluation formula for the differentiated Mehler kernel

Source: https://mathoverflow.net/questions/428304

The question's expression (3), equivalently its Bell-polynomial sum (4), uses
the physicists' Hermite normalization. On the real convergence interval the
whole sum is one polynomial evaluation times the original kernel and an
explicit rational factor. The numerator polynomials use only addition,
multiplication and formal polynomial differentiation.
-/
namespace OMA.S_mo_428304

open Polynomial

noncomputable def kernel (x y u : ℝ) : ℝ :=
  Real.exp (-(Real.log (1 - u^2)) / 2 + 2*u*x*y/(1+u) - u^2*(x-y)^2/(1-u^2))

noncomputable def denominator : Polynomial ℝ := (1 - X^2)^2

noncomputable def numerator (x y : ℝ) : Polynomial ℝ :=
  X * (1-X^2) + C (2*x*y) * (1-X)^2 - C (2*(x-y)^2) * X

noncomputable def coeffPoly (x y : ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | n+1 => denominator * (coeffPoly x y n).derivative +
      (numerator x y - C (n : ℝ) * denominator.derivative) * coeffPoly x y n

theorem main : ∀ (s : ℕ) (x y u : ℝ), -1 < u → u < 1 →
    u^s * iteratedDeriv s (kernel x y) u =
      kernel x y u * (u / (1-u^2)^2)^s * (coeffPoly x y s).eval u := by
  sorry

end OMA.S_mo_428304
