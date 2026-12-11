import Mathlib

/-!
# Stokes theorem on the punctured projective line

https://mathoverflow.net/questions/289739

The conjecture for functions smooth on the divisor complement, evaluated on the compact
Kähler manifold CP¹ with the simple normal crossings divisor consisting of the point at
infinity. Its complement has global stereographic coordinates (x, y). The round metric
has conformal factor 4 / (1 + x² + y²)², and its inverse in the Laplace–Beltrami
operator cancels the same factor in the area element. Thus the ordinary flat Laplacian
is precisely the density of the proposed integral in these coordinates.
-/

namespace OMA.S_mo_289739

open MeasureTheory
open scoped ContDiff

noncomputable def laplacianAreaDensity (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  deriv (deriv fun x => u (x, z.2)) z.1 +
    deriv (deriv fun y => u (z.1, y)) z.2

theorem main : ∀ u : ℝ × ℝ → ℝ, ContDiff ℝ ∞ u →
    Integrable (laplacianAreaDensity u) ∧ ∫ z, laplacianAreaDensity u z = 0 := by
  sorry

end OMA.S_mo_289739
