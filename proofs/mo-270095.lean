import OMAStatements.S_mo_270095

namespace EquivariantKernelProof

open CategoryTheory Category Functor Limits OMA.S_mo_270095

universe u

variable {A B : Type u} [Groupoid.{u} A] [Groupoid.{u} B]

theorem extension (K : Aᵒᵖ ⥤ Presheaves B) :
    ∃ L, Realizes K L ∧ ∀ L', Realizes K L' → Nonempty (L' ≅ L) := by
  let T : A ⥤ Presheaves B := (Groupoid.invEquivalence A).functor ⋙ K
  let L : Presheaves A ⥤ Presheaves B := uliftYoneda.{u}.leftKanExtension T
  have hL : PreservesColimitsOfSize.{u, u} L :=
    Presheaf.preservesColimitsOfSize_leftKanExtension.{u,u,u,u,u,u+1,u} T
  refine ⟨L, ⟨hL,
    ⟨(Presheaf.isExtensionAlongULiftYoneda.{u,u,u,u,u+1} T).symm⟩⟩, ?_⟩
  rintro L' ⟨hL', ⟨e⟩⟩
  let := hL'
  exact ⟨Presheaf.uniqueExtensionAlongULiftYoneda.{u,u,u,u,u+1} L' e⟩

theorem kernel (L : Presheaves A ⥤ Presheaves B) (hL : PreservesColimitsOfSize.{u, u} L) :
    ∃ K, Realizes K L := by
  let e := Groupoid.invEquivalence A
  let T := uliftYoneda.{u} ⋙ L
  refine ⟨e.inverse ⋙ T, hL, ⟨?_⟩⟩
  exact (Functor.associator _ _ _).symm ≪≫ isoWhiskerRight e.unitIso.symm T ≪≫ Functor.leftUnitor T

end EquivariantKernelProof

open CategoryTheory Limits EquivariantKernelProof OMA.S_mo_270095

theorem OMA.solution : type_of% @OMA.S_mo_270095.main := by
  intro G H X Y _ _ _ _ _ _
  dsimp only
  refine ⟨fun K => ⟨extension K, extension K.flip⟩, kernel, ?_⟩
  intro R hR
  obtain ⟨K, hK⟩ := kernel R hR
  exact ⟨K.flip, hK⟩
