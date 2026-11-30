import Mathlib

/-!
# A relation between ideals and annihilators in reduced rings

Source: https://mathoverflow.net/questions/259764

Status: open question (MathOverflow, Anderias Beto, 2017-01-16)

Consider the following property of a commutative reduced ring `R` with identity: whenever `I`
and `J` are ideals of `R` such that `I + J` is not contained in any minimal prime ideal of `R`,
there exist ideals `I'` and `J'` of `R` such that `I' * J' = 0` and neither `I + I'` nor
`J + J'` is contained in any minimal prime ideal of `R`.

The asker asks whether there exists a commutative reduced ring with identity that does not
have this property.

Conventions:
* `R` is a commutative ring with identity (`CommRing R`) that is reduced (`IsReduced R`).
* `minimalPrimes R` is the set of minimal prime ideals of `R`.
* Sum of ideals is `I ⊔ J`, product of ideals is `I' * J'`, and the zero ideal is `⊥`.
* `main` asserts the existence of a commutative reduced ring `R` failing this property.
-/

namespace OMA.S_mo_259764

/-- The property from MathOverflow 259764 for a commutative ring `R`. -/
def HasSeparationProperty (R : Type) [CommRing R] : Prop :=
  ∀ I J : Ideal R,
    (∀ P ∈ minimalPrimes R, ¬ I ⊔ J ≤ P) →
    ∃ I' J' : Ideal R,
      I' * J' = ⊥ ∧
      (∀ P ∈ minimalPrimes R, ¬ I ⊔ I' ≤ P) ∧
      (∀ P ∈ minimalPrimes R, ¬ J ⊔ J' ≤ P)

/-- There exists a commutative reduced ring with identity that fails `HasSeparationProperty`. -/
theorem main : ∃ (R : Type) (_ : CommRing R), IsReduced R ∧ ¬ HasSeparationProperty R := by
  sorry

end OMA.S_mo_259764
