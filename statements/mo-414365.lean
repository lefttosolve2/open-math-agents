import Mathlib

/-!
# Absolute convergence of a vertical integral with powers of Gamma and zeta

MathOverflow 414365 asks for the region of absolute convergence in the complex
parameter `s`. We take the moment index `k` to be a nonnegative integer. A
logarithm of the base of a complex power can be chosen in different ways.
We give the criterion for every such logarithm, specialize it to the principal
power, and identify the vertical strip for the logarithm continued in `s`.
The factor `I` is the derivative of the vertical parametrization.
https://mathoverflow.net/questions/414365
-/

open Complex Set MeasureTheory
noncomputable section
namespace OMA.S_mo_414365

def z (t : ℝ) : ℂ := 1/2 + (t:ℂ)*I
def base (k : ℕ) (s : ℂ) : ℂ := (2*(Real.pi:ℂ)*I)^k * exp (-I*s)
def continuedLog (k : ℕ) (s : ℂ) : ℂ :=
  k*((Real.log (2*Real.pi):ℂ) + ((Real.pi/2:ℝ):ℂ)*I) - I*s

def contour (k : ℕ) (s L : ℂ) (t : ℝ) : ℂ :=
  exp (I*s/2) * (Gamma (z t)^k * riemannZeta (z t)^(2*k) * exp (-(z t)*L)) * I

def principalContour (k : ℕ) (s : ℂ) (t : ℝ) : ℂ :=
  exp (I*s/2) * (Gamma (z t)^k * riemannZeta (z t)^(2*k) * base k s ^ (-(z t))) * I

theorem main : ∀ (k : ℕ) (s : ℂ),
    (∀ L : ℂ, exp L = base k s →
      (Integrable (contour k s L) ↔ |L.im| < (k:ℝ)*Real.pi/2)) ∧
    (Integrable (principalContour k s) ↔ |(base k s).arg| < (k:ℝ)*Real.pi/2) ∧
    exp (continuedLog k s) = base k s ∧
    (Integrable (contour k s (continuedLog k s)) ↔ 0 < s.re ∧ s.re < (k:ℝ)*Real.pi) := by
  sorry

end OMA.S_mo_414365
