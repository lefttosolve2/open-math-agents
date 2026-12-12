import OMAStatements.S_mo_263348

open OMA.S_mo_263348

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_263348.main := by
  intro C D _ _ A F X e
  refine ⟨e.hom ≫ yonedaEquiv.symm (𝟙 (A.obj X)), fun G => ?_⟩
  have key : ∀ φ : yoneda.obj (A.obj X) ⟶ G,
      yonedaEquiv.symm (𝟙 (A.obj X)) ≫ Functor.whiskerLeft A.op φ =
        (yonedaEquiv (F := A.op ⋙ G)).symm (yonedaEquiv (F := G) φ) := by
    intro φ
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  have h : (fun φ : yoneda.obj (A.obj X) ⟶ G =>
      (e.hom ≫ yonedaEquiv.symm (𝟙 (A.obj X))) ≫ Functor.whiskerLeft A.op φ) =
      (fun θ : yoneda.obj X ⟶ A.op ⋙ G => e.hom ≫ θ) ∘
        (fun φ : yoneda.obj (A.obj X) ⟶ G => (yonedaEquiv (F := A.op ⋙ G)).symm (yonedaEquiv (F := G) φ)) := by
    funext φ
    simp only [Function.comp, Category.assoc, key]
  rw [h]
  refine Function.Bijective.comp ⟨fun a b hab => ?_, fun θ => ⟨e.inv ≫ θ, ?_⟩⟩
    (yonedaEquiv.symm.bijective.comp yonedaEquiv.bijective)
  · simpa using hab
  · simp
