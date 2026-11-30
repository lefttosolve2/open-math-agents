import Mathlib

/-!
# A concrete three-circle instance of the prescribed outer-face packing question

Source: https://mathoverflow.net/questions/110141
Credit: Hooman

The source asks whether the three circles on a triangular outer face may be prescribed
before solving for the remaining circles.  The answer says yes.  This statement records
the explicit equal-radius instance: three unit circles can be placed with every pair
externally tangent.  A point is represented by its two Cartesian coordinates, and
`touches` is the squared-distance formulation of external tangency for unit circles.
-/

namespace OMA.S_mo_110141

def touches (p q : ℝ × ℝ) : Prop :=
  (p.1 - q.1)^2 + (p.2 - q.2)^2 = 4

theorem main : ∃ p q r : ℝ × ℝ,
    touches p q ∧ touches q r ∧ touches r p := by
  sorry

end OMA.S_mo_110141
