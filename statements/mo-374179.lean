import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Failure of metric-volume L² uniqueness on a semi-infinite strip

Source: https://mathoverflow.net/questions/374179
Credit: @thatoneguy006

On the strip with cross-section (0, π), the coordinate s = 1 - exp(-t)
pulls back the flat metric to diag(exp(-t)^2, 1). This metric has
smooth bounded coefficients on the half-strip. Its volume density is
exp(-t), and its coordinate Laplace–Beltrami operator is the operator
below. We give a nonzero homogeneous Dirichlet solution with finite
weighted squared integral. Thus finiteness of the natural metric-volume
L² norm alone does not supply a boundary condition at the missing end.
-/

open MeasureTheory Real Set

namespace OMA.S_mo_374179

noncomputable def density (t : ℝ) : ℝ := exp (-t)

noncomputable def laplace (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  (deriv (fun s => deriv (fun r => u r x) s) t + deriv (fun r => u r x) t) /
      density t ^ 2 + deriv (fun z => deriv (u t) z) x

def strip : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioo 0 π

theorem main :
    (∀ t ≥ 0, 0 < density t ^ 2 ∧ density t ^ 2 ≤ 1) ∧
    ∃ u : ℝ → ℝ → ℝ,
      ContDiff ℝ ⊤ (fun p : ℝ × ℝ => u p.1 p.2) ∧
      (∀ p ∈ strip, laplace u p.1 p.2 = 0) ∧
      (∀ t, u t 0 = 0 ∧ u t π = 0) ∧ (∀ x, u 0 x = 0) ∧
      u 1 (π / 2) ≠ 0 ∧
      IntegrableOn (fun p : ℝ × ℝ => u p.1 p.2 ^ 2 * density p.1) strip := by
  sorry

end OMA.S_mo_374179

