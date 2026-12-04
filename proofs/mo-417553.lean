import OMAStatements.S_mo_417553

namespace OMA.P_mo_417553

open OMA.S_mo_417553 CategoryTheory

universe v u

theorem solution : type_of% @OMA.S_mo_417553.main.{v, u} := by
  intro A B C _ _ _ F G _ _ _ _
  dsimp only
  let U := F.essImage ⊔ G.essImage
  let I := F.essImage ⊓ G.essImage
  have hF_equiv : F.toEssImage.IsEquivalence := inferInstance
  have hG_equiv : G.toEssImage.IsEquivalence := inferInstance
  have hU_closed : U.IsClosedUnderIsomorphisms :=
    ⟨fun {X Y} e hX => hX.elim
      (fun hXF => Or.inl (F.essImage.prop_of_iso e hXF))
      (fun hXG => Or.inr (G.essImage.prop_of_iso e hXG))⟩
  have hI_closed : I.IsClosedUnderIsomorphisms :=
    ⟨fun {X Y} e hX => ⟨F.essImage.prop_of_iso e hX.1, G.essImage.prop_of_iso e hX.2⟩⟩
  refine ⟨hF_equiv, hG_equiv, hU_closed, hI_closed, ?_, ?_⟩
  · intro P hP
    constructor
    · rintro ⟨⟨H, iso⟩⟩
      constructor
      · refine ⟨⟨F.toEssImage ⋙ ObjectProperty.ιOfLE le_sup_left ⋙ H, ?_⟩⟩
        exact (Functor.associator _ _ _).trans
          ((Functor.isoWhiskerLeft F.toEssImage
            ((Functor.associator _ _ _).trans (Functor.isoWhiskerLeft _ iso))).trans
          (Functor.toEssImageCompι F))
      · refine ⟨⟨G.toEssImage ⋙ ObjectProperty.ιOfLE le_sup_right ⋙ H, ?_⟩⟩
        exact (Functor.associator _ _ _).trans
          ((Functor.isoWhiskerLeft G.toEssImage
            ((Functor.associator _ _ _).trans (Functor.isoWhiskerLeft _ iso))).trans
          (Functor.toEssImageCompι G))
    · rintro ⟨⟨⟨HA, isoA⟩⟩, ⟨⟨HB, isoB⟩⟩⟩
      have hU_le_P : U ≤ P := by
        intro X hX
        rcases hX with ⟨a, ⟨ea⟩⟩ | ⟨b, ⟨eb⟩⟩
        · have hFa : P (F.obj a) := P.prop_of_iso (isoA.app a) (HA.obj a).property
          exact P.prop_of_iso ea hFa
        · have hGb : P (G.obj b) := P.prop_of_iso (isoB.app b) (HB.obj b).property
          exact P.prop_of_iso eb hGb
      exact ⟨⟨ObjectProperty.ιOfLE hU_le_P, Iso.refl _⟩⟩
  · intro P
    exact le_inf_iff

end OMA.P_mo_417553

theorem OMA.solution : type_of% @OMA.S_mo_417553.main :=
  OMA.P_mo_417553.solution
