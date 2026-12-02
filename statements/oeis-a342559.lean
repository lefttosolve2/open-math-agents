import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-! [Left to Solve](https://lefttosolve.com/p/oeis-a342559) · [OEIS A342559](https://oeis.org/A342559)

The six conjectured record sizes after 48. Normalize the sphere containing the
small-ball centers to radius one. The optimal small-ball radius is half the
maximal minimum distance in the Tammes problem. -/

namespace OMA.S_oeis_a342559

abbrev Space := EuclideanSpace ℝ (Fin 3)

noncomputable def optimalRadius (n : ℕ) : ℝ :=
  sSup { r : ℝ | 0 ≤ r ∧ ∃ x : Fin n → Space, (∀ i, ‖x i‖ = 1) ∧
    ∀ i j, i ≠ j → 2*r ≤ dist (x i) (x j) }

/-- The volume of the n balls divided by the shell volume; 4π/3 cancels. -/
noncomputable def shellFraction (n : ℕ) : ℝ :=
  let r := optimalRadius n
  (n : ℝ) * r^3 / ((1 + r)^3 - (1 - r)^3)

def isRecord (n : ℕ) : Prop :=
  2 ≤ n ∧ ∀ m : ℕ, 2 ≤ m → m < n → shellFraction m < shellFraction n

theorem main :
    ∀ n : ℕ, 48 < n → n ≤ 120 →
      (isRecord n ↔ n = 72 ∨ n = 78 ∨ n = 84 ∨ n = 92 ∨ n = 98 ∨ n = 120) := by
  sorry

end OMA.S_oeis_a342559
