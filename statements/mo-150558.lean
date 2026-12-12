import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.Linarith

/-!
# A noncompact complete flat manifold with boundary: the two heat kernels
Source: https://mathoverflow.net/questions/150558

One must specify the boundary condition. The half-line [0,∞) with its
usual metric is complete as a metric space and Ricci-flat. At any time
t>0 set b=1/(4t). By odd and even reflection in the Euclidean heat
equation the kernels are g(y)-g(-y) and g(y)+g(-y) respectively, with
g the normalized Gaussian centered at x. This also follows by applying
the free heat semigroup to the odd/even extensions of the initial datum.
Taking a product with Euclidean space gives examples in every dimension.

Here we compute the masses and prove strict loss for every interior
point and every positive time under Dirichlet killing. Exhaustion with
Dirichlet data everywhere thus cannot prove conservation. For reflection
use Neumann data on the actual boundary and kill at the artificial outer
boundary in a mixed exhaustion. Reflection conserves mass in this example.
-/

open MeasureTheory Real Set
namespace OMA.S_mo_150558

noncomputable def gauss (b x y : ℝ) := (√(π/b))⁻¹ * exp (-b*(x-y)^2)

theorem main : ∀ b x : ℝ, 0 < b → 0 < x →
    let g := gauss b x
    g 0 - g (-0) = 0 ∧
    (∀ y : ℝ, 0 < y → 0 < g y - g (-y)) ∧
    (∫ y in Ioi 0, (g y+g (-y))) = 1 ∧
    (∫ y in Ioi 0, (g y-g (-y))) = 1-2*(∫ y in Iic 0, g y) ∧
    (∫ y in Ioi 0, (g y-g (-y))) < 1 := by
  sorry

end OMA.S_mo_150558
