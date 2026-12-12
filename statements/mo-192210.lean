import Mathlib

/-!
# A counterexample to the printed hypersingular operator formula

Source: https://mathoverflow.net/questions/192210 (math110)
Credit: @asternberg

Use the unit disk, with boundary z(t) = (cos(πt), sin(πt)) and also
z(t−3/4), on [−1,1]. At t=0 and t=3/4 these are the same point with
the same derivative and speed π. The density on the circle is the
restriction of a smooth plane function supported in the closed second
quadrant. It vanishes in a neighborhood of the observation point, so the
displayed integrals are ordinary integrals, irrespective of the chosen
regularization on the diagonal.

The two evaluations cannot give a common value, even allowing arbitrary
complex functions in BOTH Hankel slots. Thus the obstruction also applies
to the stated Hankel functions and to any common value of the normal
derivative on the left. The entire right side on [−1,1] is tested,
including the three geometry-dependent terms. We use the posted
coefficients 1/(2π) and −1/π.
-/

namespace OMA.S_mo_192210
open Real
open scoped ContDiff
noncomputable section

abbrev Plane := ℝ × ℝ
def point (s : ℝ) : Plane := (cos (π*s), sin (π*s))
def tangent (s : ℝ) : Plane := (-π * sin (π*s), π * cos (π*s))
def dot (x y : Plane) : ℝ := x.1*y.1 + x.2*y.2
def density (y : Plane) : ℝ := expNegInvGlue y.2 * expNegInvGlue (-y.1)
def bump (s : ℝ) := density (point s)

def geometric (h₀ h₁ : ℝ → ℂ) (k : ℝ) (x y u v : Plane) : ℂ :=
  let r := Real.sqrt (dot (x-y) (x-y))
  let H := h₀ (k*r)
  let J := h₁ (k*r)
  (-Complex.I)/2 * (dot u (x-y) * dot v (x-y) : ℝ) / (r:ℂ)^2 *
      ((k:ℂ)^2*H - 2*k*J/r)
    - Complex.I*k/2 * dot u v/r * J
    + Complex.I*(k:ℂ)^2/2 * H * dot u v

/-- u is the new chart origin in the parameter domain. Evaluate at t=u. -/
def integrand (h₀ h₁ : ℝ → ℂ) (k u τ : ℝ) : ℂ :=
  let G := geometric h₀ h₁ k (point (u-u)) (point (τ-u)) (tangent (u-u)) (tangent (τ-u))
  ((1/(2*π) * deriv (fun z => density (point (z-u))) τ / (τ-u) : ℝ) : ℂ) +
    (G - ((1/π/(τ-u)^2 : ℝ) : ℂ)) * density (point (τ-u))

def gives (h₀ h₁ : ℝ → ℂ) (k u : ℝ) (v : ℂ) : Prop :=
  IntervalIntegrable (integrand h₀ h₁ k u) MeasureTheory.volume (-1) 1 ∧
    v = (∫ τ in (-1:ℝ)..1, integrand h₀ h₁ k u τ) / (π:ℂ)

theorem main :
    ContDiff ℝ ∞ density ∧
    (∀ t : ℝ, HasDerivAt point (tangent t) t ∧ dot (tangent t) (tangent t) = π^2) ∧
    (∀ t ∈ Set.Ioo (-1/4:ℝ) (1/4), density (point t) = 0) ∧
    ∀ (k : ℝ), 0 < k → ∀ h₀ h₁ : ℝ → ℂ,
      ¬ ∃ v : ℂ, gives h₀ h₁ k 0 v ∧ gives h₀ h₁ k (3/4) v := by
  sorry

end
end OMA.S_mo_192210
