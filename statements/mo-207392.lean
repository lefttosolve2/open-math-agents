import Mathlib
/-! # Do discrete valuation rings correspond to local rings of points in fibre?
https://mathoverflow.net/questions/207392

Local integral-closure formulation over the DVR at Q. The displayed fraction
condition identifies the valuation ring inside the function field with B localized at P.
-/
namespace OMA.S_mo_207392
theorem main : ∀ (L : Type*) [Field L] (A B : Subring L) (h : A ≤ B)
    [IsDiscreteValuationRing A] [IsDedekindDomain B] [IsFractionRing B L],
    (∀ b : B, IsIntegral A (b : L)) →
    ∀ W : ValuationSubring L, IsDiscreteValuationRing W → A ≤ W.toSubring →
    ∃ P : Ideal B, P.IsMaximal ∧ P.comap (Subring.inclusion h) = IsLocalRing.maximalIdeal A ∧
      ∀ x : L, x ∈ W ↔ ∃ a s : B, s ∉ P ∧ x * (s : L) = a := by sorry
end OMA.S_mo_207392
