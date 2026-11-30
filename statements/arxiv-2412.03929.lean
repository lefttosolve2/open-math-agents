import Mathlib

/-!
# Hirota identity for a theta vector on the quantum two-torus

Wanli Cheng, *KdV Equation for Theta Functions on Non-commutative Tori*,
Theorem 7.1, equations (138)–(140).
https://arxiv.org/abs/2412.03929

The theta vector is a complex Gaussian with parameter in the upper
half-plane. The time connection is the ordinary derivative and the
spatial connection is multiplication by 2πix/θ. The mixed term applies
the time connection first, as in the calculation of equation (143).
-/

namespace OMA.S_arxiv_2412_03929

noncomputable def thetaVector (τ : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) ^ 2 * τ)

noncomputable def spatial (θ : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) / (θ : ℂ)) * f x

theorem main : ∀ (θ : ℝ) (_ : θ ≠ 0) (τ : ℂ) (_ : 0 < τ.im) (x : ℝ),
    let f := thetaVector τ
    let fy := spatial θ f
    let fyy := spatial θ fy
    let fyyy := spatial θ fyy
    let fyyyy := spatial θ fyyy
    f x * fyyyy x + 3 * (fyy x) ^ 2 - 4 * fy x * fyyy x -
      deriv f x * fy x + f x * spatial θ (deriv f) x = 0 := by
  sorry

end OMA.S_arxiv_2412_03929
