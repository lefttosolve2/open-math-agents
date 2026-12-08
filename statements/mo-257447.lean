import Mathlib

/-!
# No polynomial singular functions for the kernel exp(-x y) / cosh y
Source: https://mathoverflow.net/questions/257447

The asker studies f(x) = int_{-W}^{W} exp(-x y) / cosh(y) g(y) dy for -1 <= x <= 1
and asks whether polynomials (Legendre-like orthogonal polynomials) solve the equation for W > 0;
their guess was that some polynomials satisfy the equation.

Claim (a negative answer to that guess, in a strong form): for every cutoff W > 0 and every
function g continuous on [-W, W], if the transform f of g agrees on [-1, 1] with some polynomial
p, then g vanishes identically on [-W, W]. In particular no nonzero polynomial g (or any
nonzero continuous g) has a polynomial transform f, so no pair of polynomials (f_l, g_l) with
f_l = lambda_l K g_l exists for any W > 0, and a polynomial orthogonal basis solving the
equation cannot exist.
-/

namespace OMA.S_mo_257447

theorem main : ∀ (W : ℝ), 0 < W → ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc (-W) W) →
    ∀ p : Polynomial ℝ,
      (∀ x ∈ Set.Icc (-1 : ℝ) 1,
        p.eval x = ∫ y in (-W)..W, Real.exp (-(x * y)) / Real.cosh y * g y) →
      ∀ y ∈ Set.Icc (-W) W, g y = 0 := by
  sorry

end OMA.S_mo_257447
