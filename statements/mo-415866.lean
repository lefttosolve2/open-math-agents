import Mathlib

/-!
https://mathoverflow.net/questions/415866

The question asks for a direct proof that the badly approximable
real numbers have full Hausdorff dimension, without Schmidt games.
We quantify over integer numerators and positive natural denominators.
Allowing unreduced fractions gives the same condition because reducing
the fraction can only decrease the denominator. The dimension is
Mathlib's Hausdorff dimension for the ordinary real metric.
Already answered on MathOverflow: yes, using effective dimension.
Credit: @mjkang-estrella
-/

open Set

namespace OMA.S_mo_415866

def BadlyApproximable : Set ℝ :=
  {x | ∃ c : ℝ, 0 < c ∧ ∀ (p : ℤ) (q : ℕ), 0 < q →
    c / (q : ℝ)^2 < |x - (p : ℝ) / q|}

theorem main : dimH BadlyApproximable = 1 := by
  sorry

end OMA.S_mo_415866
