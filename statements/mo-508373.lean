import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Localization.Integral

/-!
# Number-field residue fields in Lang's specialization question

Source: https://mathoverflow.net/questions/508373
Credit: @thatoneguy006

This is the residue-field question raised about Corollary 6.3. When the
fraction field is a number field, the generic point is the unique point
whose residue field is finite over the rationals. A model of an abelian
variety over the domain therefore cannot have infinitely many such points
at which to specialize.
-/

namespace OMA.S_mo_508373

universe u v

/-- The only number-field residue field is at the zero prime. -/
theorem main : ∀ (R : Type u) (K : Type v) [CommRing R] [IsDomain R]
    [Field K] [NumberField K] [Algebra R K] [IsFractionRing R K]
    (p : Ideal R) [p.IsPrime],
    NumberField p.ResidueField ↔ p = ⊥ := by
  sorry

end OMA.S_mo_508373