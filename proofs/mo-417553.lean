import OMAStatements.S_mo_417553
import Mathlib

namespace OMA.X_mo_417553
open OMA.S_mo_417553
open CategoryTheory
universe v u

theorem fac {C : Type u} [Category.{v} C] (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    {X : Type u} [Category.{v} X] (K : X ⥤ C) :
    Nonempty (Σ H : X ⥤ P.FullSubcategory, H ⋙ P.ι ≅ K) ↔ ∀ x, P (K.obj x) := by
  constructor
  · rintro ⟨H, e⟩ x
    exact P.prop_of_iso (e.app x) (H.obj x).property
  · intro h
    exact ⟨⟨P.lift K h, P.liftCompιIso K h⟩⟩

theorem sol : ∀ {A B C : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C]
    (F : A ⥤ C) (G : B ⥤ C) [F.Full] [F.Faithful] [G.Full] [G.Faithful],
    let U := F.essImage ⊔ G.essImage
    let I := F.essImage ⊓ G.essImage
    F.toEssImage.IsEquivalence ∧ G.toEssImage.IsEquivalence ∧
    U.IsClosedUnderIsomorphisms ∧ I.IsClosedUnderIsomorphisms ∧
    (∀ (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms],
      (Nonempty (Σ H : U.FullSubcategory ⥤ P.FullSubcategory, H ⋙ P.ι ≅ U.ι) ↔
        (Nonempty (Σ H : A ⥤ P.FullSubcategory, H ⋙ P.ι ≅ F) ∧
         Nonempty (Σ H : B ⥤ P.FullSubcategory, H ⋙ P.ι ≅ G)))) ∧
    (∀ P : ObjectProperty C, P ≤ I ↔ P ≤ F.essImage ∧ P ≤ G.essImage) := by
  intro A B C _ _ _ F G _ _ _ _ U I
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · intro P _
    rw [fac P U.ι, fac P F, fac P G]
    constructor
    · intro h
      exact ⟨fun a => h ⟨F.obj a, Or.inl (F.obj_mem_essImage a)⟩,
        fun b => h ⟨G.obj b, Or.inr (G.obj_mem_essImage b)⟩⟩
    · rintro ⟨hA, hB⟩ ⟨X, hX⟩
      rcases hX with ⟨a, ⟨e⟩⟩ | ⟨b, ⟨e⟩⟩
      · exact P.prop_of_iso e (hA a)
      · exact P.prop_of_iso e (hB b)
  · intro P
    exact le_inf_iff

end OMA.X_mo_417553

theorem OMA.solution : type_of% @OMA.S_mo_417553.main := by
  intro A B C _ _ _ F G _ _ _ _
  exact OMA.X_mo_417553.sol F G
