import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H2.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H2.R1.H1
-- Credit: @LiJiaHua1024

/-!
Separates base-change restriction on Tate-Shafarevich groups into two
independent steps:
- `H1`: existence of a bijective morphism `F` of continuous Galois
  representations between the restricted representation of `E / ℚ` and the
  representation of `E.baseChange K`.
- `H2`: preservation of local triviality at all places (mapping
  `E.tateShafarevich` into `(E.baseChange K).«toAffine».tateShafarevich`) under
  the induced map in degree-1 continuous cohomology for any such bijective `F`.
-/

open ContinuousCohomology WeierstrassCurve WeierstrassCurve.Affine CategoryTheory NumberField
  IsDedekindDomain TopRep ContRepresentation
open scoped Classical

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H2_R1_H1_R1

/-- Existence of a bijective morphism of continuous Galois representations under base change. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine ℚ),
    let φ := Field.absoluteGaloisGroup.«map» (algebraMap ℚ K)
    ∃ F : res φ.«toMonoidHom» E.galoisRepresentation ⟶ (E.baseChange K).«toAffine».galoisRepresentation,
      Function.Bijective F.hom

/-- Preservation of Tate-Shafarevich membership under the induced map in continuous cohomology. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine ℚ),
    let φ := Field.absoluteGaloisGroup.«map» (algebraMap ℚ K)
    ∀ F : res φ.«toMonoidHom» E.galoisRepresentation ⟶ (E.baseChange K).«toAffine».galoisRepresentation,
      Function.Bijective F.hom →
      ∀ x : E.tateShafarevich,
        (ContinuousCohomology.«map» φ F 1).hom x.val ∈ (E.baseChange K).«toAffine».tateShafarevich

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H2_R1.H1 := by
  intro hrep hloc K _ _ E
  obtain ⟨F, hbij⟩ := hrep K E
  exact ⟨F, hbij, hloc K E F hbij⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H2_R1_H1_R1
