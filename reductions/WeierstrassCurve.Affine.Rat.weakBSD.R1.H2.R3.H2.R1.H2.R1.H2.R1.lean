import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H2.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H2.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the existence of a Tate-Shafarevich-preserving corestriction map
satisfying the restriction-corestriction identity into two independent
extension-degree parity regimes:
- `H1`: even-degree number field extensions (`Even (Module.finrank ℚ K)`).
- `H2`: odd-degree number field extensions (`Odd (Module.finrank ℚ K)`).
-/

open ContinuousCohomology WeierstrassCurve WeierstrassCurve.Affine CategoryTheory NumberField
  IsDedekindDomain TopRep ContRepresentation
open scoped Classical

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H2_R1_H2_R1

/-- Corestriction and restriction-corestriction identity for even-degree number fields `K / ℚ`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine ℚ),
    Even (Module.finrank ℚ K) →
    let φ := Field.absoluteGaloisGroup.«map» (algebraMap ℚ K)
    ∀ F : res φ.«toMonoidHom» E.galoisRepresentation ⟶ (E.baseChange K).«toAffine».galoisRepresentation,
      Function.Bijective F.hom →
      ∃ t : continuousCohomology 1 (E.baseChange K).«toAffine».galoisRepresentation →+
        continuousCohomology 1 E.galoisRepresentation,
        (∀ x : (E.baseChange K).«toAffine».tateShafarevich, t x.val ∈ E.tateShafarevich) ∧
        ∀ x, t ((ContinuousCohomology.«map» φ F 1).hom x) = Module.finrank ℚ K • x

/-- Corestriction and restriction-corestriction identity for odd-degree number fields `K / ℚ`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine ℚ),
    Odd (Module.finrank ℚ K) →
    let φ := Field.absoluteGaloisGroup.«map» (algebraMap ℚ K)
    ∀ F : res φ.«toMonoidHom» E.galoisRepresentation ⟶ (E.baseChange K).«toAffine».galoisRepresentation,
      Function.Bijective F.hom →
      ∃ t : continuousCohomology 1 (E.baseChange K).«toAffine».galoisRepresentation →+
        continuousCohomology 1 E.galoisRepresentation,
        (∀ x : (E.baseChange K).«toAffine».tateShafarevich, t x.val ∈ E.tateShafarevich) ∧
        ∀ x, t ((ContinuousCohomology.«map» φ F 1).hom x) = Module.finrank ℚ K • x

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H2_R1.H2 := by
  intro heven hodd K _ _ E
  rcases Nat.even_or_odd (Module.finrank ℚ K) with h | h
  · exact heven K E h
  · exact hodd K E h

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H2_R1_H2_R1
