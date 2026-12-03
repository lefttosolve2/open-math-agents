import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Saddle point approximation for multiple contour integrals

Source: https://mathoverflow.net/questions/375398

We use the first of the two contour formulas in the question. Each variable
runs once counterclockwise around a circle centered at zero, with independently
chosen positive radii. These are admissible contours for every dimension.

The integrand in the equivalent planar Gaussian moment attains its maximum
on the circle of radius `sqrt n` for `n > 0`. The statement gives the exact rescaling
at this circle and the pointwise and integrated Gaussian limits in radial and
angular coordinates. The resulting contour asymptotic is Stirling's formula.

For the reference request, Baryshnikov, Melczer, and Pemantle give applications
of multivariate saddle point approximation to coefficient integrals in
https://arxiv.org/abs/2207.00717.
-/

namespace OMA.S_mo_375398

open Filter MeasureTheory Set
open scoped Topology

/-- Each step integrates one more variable and adds that variable to the sum
passed to the innermost integrand. -/
noncomputable def iteratedCircle (r : ℕ → ℝ) : ℕ → (ℂ → ℂ) → ℂ → ℂ
  | 0, f, s => f s
  | n + 1, f, s =>
    circleIntegral (fun z => iteratedCircle r n f (s + z) / z ^ 2) 0 (r n) /
      (2 * (Real.pi : ℂ) * Complex.I)

noncomputable def contourIntegral (n : ℕ) (r : ℕ → ℝ) : ℂ :=
  iteratedCircle r n (fun z => z ^ n) 0

noncomputable def planarMoment (n : ℕ) : ℝ :=
  (∫ z : ℂ, ‖z‖ ^ (2 * n) * Real.exp (-‖z‖ ^ 2)) / Real.pi

noncomputable def saddleScale (n : ℕ) : ℝ :=
  Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n

/-- The radial density after writing the radius as `sqrt n + x` and dividing
by `saddleScale n`. The indicator imposes positive radius. -/
noncomputable def radialKernel (n : ℕ) (x : ℝ) : ℝ :=
  (Ioi (-Real.sqrt n)).indicator
    (fun x => (1 + x / Real.sqrt n) *
      Real.exp (-x ^ 2 - 2 * (n : ℝ) * (x / Real.sqrt n - Real.log (1 + x / Real.sqrt n)))) x

noncomputable def angularWeight (θ : ℝ) : ℝ :=
  (Ioo (-Real.pi) Real.pi).indicator (fun _ => 1 / Real.pi) θ

noncomputable def saddleKernel (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  radialKernel n p.1 * angularWeight p.2

theorem main :
    (∀ (n : ℕ) (r : ℕ → ℝ), (∀ j < n, 0 < r j) →
      contourIntegral n r = (planarMoment n : ℂ)) ∧
    (∀ (n : ℕ), 0 < n →
      planarMoment n = saddleScale n * ∫ p : ℝ × ℝ, saddleKernel n p) ∧
    (∀ p : ℝ × ℝ,
      Tendsto (fun n => saddleKernel n p) atTop
        (𝓝 (Real.exp (-(2 : ℝ) * p.1 ^ 2) * angularWeight p.2))) ∧
    Tendsto (fun n => ∫ p : ℝ × ℝ, saddleKernel n p) atTop
      (𝓝 (Real.sqrt (2 * Real.pi))) ∧
    (∀ (r : ℕ → ℕ → ℝ), (∀ n j, j < n → 0 < r n j) →
      Tendsto (fun n =>
        (contourIntegral n (r n)).re /
          (Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n)) atTop (𝓝 1)) := by
  sorry

end OMA.S_mo_375398
