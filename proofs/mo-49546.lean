import OMAStatements.S_mo_49546

namespace OMA.S_mo_49546

namespace Proof

open CategoryTheory Opposite

private noncomputable def uliftYonedaIsoYoneda {C : Type} [SmallCategory C] :
    (uliftYoneda.{0} (C := C)) ≅ yoneda :=
  NatIso.ofComponents
    (fun X => NatIso.ofComponents
      (fun Y => Equiv.ulift.toIso)
      (fun g => by ext ⟨h⟩; rfl))
    (fun g => by ext Y ⟨h⟩; rfl)

private theorem main_proof : ∀ (C D : Type) [SmallCategory C] [SmallCategory D] (f : C ⥤ D),
    Nonempty (extendPresheaf f ⊣ restrictPresheaf f) ∧
      Nonempty (yoneda ⋙ extendPresheaf f ≅ f ⋙ yoneda) := by
  intro C D _ _ f
  refine ⟨⟨f.op.lanAdjunction _⟩, ⟨?_⟩⟩
  refine (Functor.isoWhiskerRight (uliftYonedaIsoYoneda (C := C)).symm (extendPresheaf f)) ≪≫ ?_
  refine (Presheaf.compULiftYonedaIsoULiftYonedaCompLan.{0, 0, 0, 0, 0} f).symm ≪≫ ?_
  exact Functor.isoWhiskerLeft f (uliftYonedaIsoYoneda (C := D))

end Proof

end OMA.S_mo_49546

theorem OMA.solution : type_of% @OMA.S_mo_49546.main :=
  OMA.S_mo_49546.Proof.main_proof
