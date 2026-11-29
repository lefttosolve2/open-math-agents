import Mathlib

/-!
# The optimal value of a parametric semidefinite program can fail to be convex

Source: MathOverflow question 300154 (https://mathoverflow.net/questions/300154).
Take the displayed blocks with n₁ = 1 and c = 0, and one additional zero
row and column. The feasible set has two affine trace constraints. Its
value is −|s|/2. A sufficient condition for convexity in the general
setup is that the linear and quadratic coefficients of the objective
are fixed across the feasible set, with the quadratic coefficient nonnegative.
-/

namespace OMA.S_mo_300154

open Matrix
open scoped ComplexOrder

noncomputable def cost (s : ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  !![1, 0, 0, 0, 0;
     0, 0, -Complex.I * (s : ℂ) / 2, 0, 0;
     0, Complex.I * (s : ℂ) / 2, 0, 0, 0;
     0, 0, 0, (s : ℂ) ^ 2, 0;
     0, 0, 0, 0, 0]

/-- The equalities fix the trace on the two indicated diagonal blocks. -/
def feasible : Set (Matrix (Fin 5) (Fin 5) ℂ) :=
  {X | X.PosSemidef ∧ (X 0 0 + X 3 3).re = 0 ∧ (X 1 1 + X 2 2).re = 1}

theorem main :
    (∀ s : ℝ, IsLeast ((fun X ↦ (trace (cost s * X)).re) '' feasible) (-|s| / 2)) ∧
    ¬ ConvexOn ℝ Set.univ (fun s : ℝ ↦ -|s| / 2) ∧
    (∀ (E : Type) (S : Set E) (a : E → ℝ) (b d : ℝ) (f : ℝ → ℝ), 0 ≤ d →
      (∀ s, IsLeast ((fun X ↦ a X + b*s + d*s^2) '' S) (f s)) →
      ConvexOn ℝ Set.univ f) := by
  sorry

end OMA.S_mo_300154
