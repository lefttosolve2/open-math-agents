import OMAStatements.S_mo_417553

open CategoryTheory

universe u v

private theorem factor {D C : Type u} [Category.{v} D] [Category.{v} C] (J : D ⥤ C) (P : ObjectProperty C)
    [P.IsClosedUnderIsomorphisms] :
    Nonempty (Σ H : D ⥤ P.FullSubcategory, H ⋙ P.ι ≅ J) ↔ J.essImage ≤ P := by
  constructor
  · rintro ⟨⟨H, e⟩⟩ X ⟨Y, ⟨i⟩⟩
    exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso (e.app Y ≪≫ i) (H.obj Y).property
  · intro h
    have hm (x : D) : P (J.obj x) := h _ (J.obj_mem_essImage x)
    exact ⟨⟨P.lift J hm, P.liftCompιIso J hm⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_417553.main := by
  intro A B C _ _ _ F G _ _ _ _
  dsimp only
  let U := F.essImage ⊔ G.essImage
  let I := F.essImage ⊓ G.essImage
  have union : U.IsClosedUnderIsomorphisms := ⟨fun e h =>
    h.elim (fun hf => Or.inl (Functor.essImage.ofIso e hf))
      (fun hg => Or.inr (Functor.essImage.ofIso e hg))⟩
  have inter : I.IsClosedUnderIsomorphisms := ⟨fun e h =>
    ⟨Functor.essImage.ofIso e h.1, Functor.essImage.ofIso e h.2⟩⟩
  refine ⟨inferInstance, inferInstance, union, inter, ?_, fun _ => le_inf_iff⟩
  intro P _
  have hU := factor U.ι P
  change _ ↔ _ ∧ _
  rw [hU, factor F P, factor G P, ← sup_le_iff]
  have he : U.ι.essImage = U := by
    funext X
    apply propext
    exact ⟨fun ⟨Y, ⟨e⟩⟩ => union.of_iso e Y.property,
      fun h => ⟨⟨X, h⟩, ⟨Iso.refl X⟩⟩⟩
  rw [he]
