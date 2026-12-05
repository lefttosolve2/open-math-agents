import Mathlib

/-!
# Existence of hypersurfaces in projective space not containing any lines

Source: https://mathoverflow.net/questions/473109
Credit: @marcusbuffett
-/

namespace OMA.S_mo_473109

open scoped BigOperators

/-- Over the prime field there is a projective hypersurface with no rational
points, so in particular it contains no projective line defined over that field. -/
theorem main : ∀ (p n : ℕ) [Fact p.Prime],
    ∃ (d : ℕ) (P : MvPolynomial (Fin (n + 1)) (ZMod p)),
      0 < d ∧ P.IsHomogeneous d ∧ P ≠ 0 ∧
      ∀ x : Fin (n + 1) → ZMod p, x ≠ 0 → MvPolynomial.eval x P ≠ 0 := by sorry

end OMA.S_mo_473109
