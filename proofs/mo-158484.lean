import OMAStatements.S_mo_158484
import Mathlib
open scoped BigOperators
open CategoryTheory Opposite

theorem OMA.solution : type_of% @OMA.S_mo_158484.main := by
  

  let P : OMA.S_mo_158484.PointSite ᵒᵖ ⥤ Type := (Functor.const _).obj ℕ
  have hP : Presheaf.IsSheaf OMA.S_mo_158484.pointTopology P := by
    exact Presheaf.isSheaf_bot P
  let F : Sheaf OMA.S_mo_158484.pointTopology Type := ⟨P, hP⟩
  refine ⟨F, ?_, ?_⟩
  · have := isIso_toSheafify OMA.S_mo_158484.pointTopology hP
    exact Sheaf.isConstant_of_iso OMA.S_mo_158484.pointTopology (X := ℕ) ((sheafToPresheaf OMA.S_mo_158484.pointTopology Type).preimageIso (X := F) (Y := (presheafToSheaf OMA.S_mo_158484.pointTopology Type).obj P) (asIso (toSheafify OMA.S_mo_158484.pointTopology P)))
  · intro hf
    have e : OMA.S_mo_158484.pointFiber.obj F ≅ ℕ :=
      ((GrothendieckTopology.pointBotPresheafFiberIso (A := Type) OMA.S_mo_158484.pointObject).app P)
    have := Finite.of_equiv _ e.toEquiv
    exact not_finite ℕ
