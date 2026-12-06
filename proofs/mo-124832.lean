import OMAStatements.S_mo_124832
import Mathlib

/-!
# Proof of mo-124832: Pointwise Kan extensions as adjoints and (co)limits

Applies `Functor.lanAdjunction` and `Functor.ranAdjunction` for the left and right Kan
adjunctions, and `IsColimit.coconePointUniqueUpToIso` / `IsLimit.conePointUniqueUpToIso`
using the pointwise left/right Kan extension property.
-/

namespace OMA.P_mo_124832

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

theorem main_proof :
    ∀ (C D E : Type) [Category C] [Category D] [Category E] (F : D ⥤ E)
      [∀ H : D ⥤ C, F.HasPointwiseLeftKanExtension H]
      [∀ H : D ⥤ C, F.HasPointwiseRightKanExtension H],
      Nonempty (F.lan ⊣ (whiskeringLeft D E C).obj F) ∧
        Nonempty ((whiskeringLeft D E C).obj F ⊣ F.ran) ∧
        (∀ (H : D ⥤ C) (X : E),
          Nonempty ((F.lan.obj H).obj X ≅ colimit (CostructuredArrow.proj F X ⋙ H))) ∧
        (∀ (H : D ⥤ C) (X : E),
          Nonempty ((F.ran.obj H).obj X ≅ limit (StructuredArrow.proj X F ⋙ H))) := by
  intro C D E _ _ _ F _ _
  refine ⟨⟨F.lanAdjunction C⟩, ⟨F.ranAdjunction C⟩, ?_, ?_⟩
  · intro H X
    have hpt : (LeftExtension.mk (F.lan.obj H) (F.lanUnit.app H)).IsPointwiseLeftKanExtensionAt X :=
      F.isPointwiseLeftKanExtensionOfIsLeftKanExtension (F.lan.obj H) (F.lanUnit.app H) X
    exact ⟨hpt.coconePointUniqueUpToIso (colimit.isColimit _)⟩
  · intro H X
    have hpt : (RightExtension.mk (F.ran.obj H) (F.ranCounit.app H)).IsPointwiseRightKanExtensionAt X :=
      F.isPointwiseRightKanExtensionOfIsRightKanExtension (F.ran.obj H) (F.ranCounit.app H) X
    exact ⟨hpt.conePointUniqueUpToIso (limit.isLimit _)⟩

end OMA.P_mo_124832

theorem OMA.solution : type_of% @OMA.S_mo_124832.main := OMA.P_mo_124832.main_proof
