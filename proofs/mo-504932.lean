import OMAStatements.S_mo_504932
import Mathlib

open OMA.S_mo_504932
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_504932.main := by
  intro C _ D _ F h
  constructor
  · choose Y hY using h
    have i : ∀ X, coyoneda.obj (Opposite.op (Y X)) ≅ F.obj X := fun X => Classical.choice (hY X)
    let H : Cᵒᵖ ⥤ Dᵒᵖ :=
      { obj := fun X => Opposite.op (Y X)
        map := fun {X X'} f => coyoneda.preimage ((i X).hom ≫ F.map f ≫ (i X').inv)
        map_id := fun X => coyoneda.map_injective (by
          simp only [Functor.map_preimage, CategoryTheory.Functor.map_id, Category.id_comp,
            Iso.hom_inv_id])
        map_comp := fun f g => coyoneda.map_injective (by
          simp only [Functor.map_preimage, Functor.map_comp, Category.assoc,
            Iso.inv_hom_id_assoc]) }
    have e : H ⋙ coyoneda ≅ F := NatIso.ofComponents i (by
      intro X X' f
      change coyoneda.map (coyoneda.preimage ((i X).hom ≫ F.map f ≫ (i X').inv)) ≫ (i X').hom
        = (i X).hom ≫ F.map f
      rw [Functor.map_preimage]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])
    exact ⟨H.unop, ⟨e⟩⟩
  · rintro G G' ⟨e⟩ ⟨e'⟩
    have α : G.op ≅ G'.op :=
      ((Functor.whiskeringRight Cᵒᵖ Dᵒᵖ _).obj coyoneda).preimageIso (e ≪≫ e'.symm)
    exact ⟨(NatIso.removeOp α).symm⟩
