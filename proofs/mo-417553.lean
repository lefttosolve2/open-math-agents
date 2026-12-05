import OMAStatements.S_mo_417553
open CategoryTheory
universe v u
open OMA.S_mo_417553
namespace OMAAux_S_mo_417553

theorem main_aux : ∀ {A B C : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C]
    (F : A ⥤ C) (G : B ⥤ C) [F.Full] [F.Faithful] [G.Full] [G.Faithful],
    let U := F.essImage ⊔ G.essImage
    let I := F.essImage ⊓ G.essImage
    F.toEssImage.IsEquivalence ∧ G.toEssImage.IsEquivalence ∧
    U.IsClosedUnderIsomorphisms ∧ I.IsClosedUnderIsomorphisms ∧
    (∀ (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms],
      (Nonempty (Σ H : U.FullSubcategory ⥤ P.FullSubcategory, H ⋙ P.ι ≅ U.ι) ↔
        (Nonempty (Σ H : A ⥤ P.FullSubcategory, H ⋙ P.ι ≅ F) ∧
         Nonempty (Σ H : B ⥤ P.FullSubcategory, H ⋙ P.ι ≅ G)))) ∧
    (∀ P : ObjectProperty C, P ≤ I ↔ P ≤ F.essImage ∧ P ≤ G.essImage)  := by
  intro A B C _ _ _ F G _ _ _ _ U I
  refine ⟨{}, {}, inferInstanceAs (F.essImage ⊔ G.essImage).IsClosedUnderIsomorphisms,
    inferInstanceAs (F.essImage ⊓ G.essImage).IsClosedUnderIsomorphisms, ?_, fun P => le_inf_iff⟩
  intro P _
  have lift : ∀ {D : Type u} [CategoryTheory.Category.{v} D] (K : D ⥤ C),
      (Nonempty (Σ H : D ⥤ P.FullSubcategory, H ⋙ P.ι ≅ K) ↔ ∀ X, P (K.obj X)) := by
    intro D _ K
    constructor
    · rintro ⟨H, e⟩ X
      exact P.prop_of_iso (e.app X) (H.obj X).property
    · intro h
      exact ⟨⟨P.lift K h, P.liftCompιIso K h⟩⟩
  have img : ∀ {D : Type u} [CategoryTheory.Category.{v} D] (K : D ⥤ C),
      (∀ X, P (K.obj X)) ↔ K.essImage ≤ P := by
    intro D _ K
    constructor
    · rintro h Y ⟨X, ⟨e⟩⟩
      exact P.prop_of_iso e (h X)
    · intro h X
      exact h _ (K.obj_mem_essImage X)
  have incl : (∀ X : U.FullSubcategory, P (U.ι.obj X)) ↔ U ≤ P :=
    ⟨fun h Y hY => h ⟨Y, hY⟩, fun h X => h _ X.property⟩
  rw [lift U.ι, lift F, lift G, incl, img F, img G]
  exact sup_le_iff
end OMAAux_S_mo_417553

theorem OMA.solution : type_of% @OMA.S_mo_417553.main := by exact @OMAAux_S_mo_417553.main_aux
