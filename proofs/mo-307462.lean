import OMAStatements.S_mo_307462

open CategoryTheory CategoryTheory.Limits

private abbrev D2 := Discrete (Fin 2)

private def swapD2 : D2 ⥤ D2 :=
  Discrete.functor fun i => Discrete.mk (if i = 0 then (1 : Fin 2) else 0)

private abbrev eval0 : (D2 ⥤ Type) ⥤ Type := (evaluation D2 Type).obj ⟨0⟩
private abbrev eval1 : (D2 ⥤ Type) ⥤ Type := (evaluation D2 Type).obj ⟨1⟩

private def swapSwapIso (X : D2 ⥤ Type) : swapD2 ⋙ swapD2 ⋙ X ⟶ X where
  app
    | ⟨⟨0, _⟩⟩ => 𝟙 (X.obj ⟨0⟩)
    | ⟨⟨1, _⟩⟩ => 𝟙 (X.obj ⟨1⟩)
  naturality := by
    intro i j f
    rcases f with ⟨⟨h⟩⟩
    have hij : i = j := Discrete.ext h
    subst hij
    rcases i with ⟨⟨i, hi⟩⟩
    match i, hi with
    | 0, _ =>
      change (X.map (𝟙 (⟨0⟩ : D2))) ≫ 𝟙 (X.obj ⟨0⟩) = 𝟙 (X.obj ⟨0⟩) ≫ X.map (𝟙 (⟨0⟩ : D2))
      simp
    | 1, _ =>
      change (X.map (𝟙 (⟨1⟩ : D2))) ≫ 𝟙 (X.obj ⟨1⟩) = 𝟙 (X.obj ⟨1⟩) ≫ X.map (𝟙 (⟨1⟩ : D2))
      simp

private def endEquiv : End eval0 ≃* End eval1 where
  toFun η :=
    { app := fun X => η.app (swapD2 ⋙ X)
      naturality := fun {X Y} f => η.naturality (Functor.whiskerLeft swapD2 f) }
  invFun η :=
    { app := fun X => η.app (swapD2 ⋙ X)
      naturality := fun {X Y} f => η.naturality (Functor.whiskerLeft swapD2 f) }
  left_inv η := by
    apply NatTrans.ext
    funext X
    have hnat := η.naturality (swapSwapIso X)
    change 𝟙 (eval0.obj X) ≫ η.app X =
      η.app (swapD2 ⋙ swapD2 ⋙ X) ≫ 𝟙 (eval0.obj (swapD2 ⋙ swapD2 ⋙ X)) at hnat
    rw [Category.id_comp, Category.comp_id] at hnat
    exact hnat.symm
  right_inv η := by
    apply NatTrans.ext
    funext X
    have hnat := η.naturality (swapSwapIso X)
    change 𝟙 (eval1.obj X) ≫ η.app X =
      η.app (swapD2 ⋙ swapD2 ⋙ X) ≫ 𝟙 (eval1.obj (swapD2 ⋙ swapD2 ⋙ X)) at hnat
    rw [Category.id_comp, Category.comp_id] at hnat
    exact hnat.symm
  map_mul' η θ := by
    apply NatTrans.ext
    funext X
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_307462.main := by
  refine ⟨D2 ⥤ Type, inferInstance, eval0, eval1,
    inferInstance, inferInstance,
    inferInstance, inferInstance,
    inferInstance, inferInstance,
    ⟨endEquiv⟩, ?_⟩
  refine ⟨fun α => ?_⟩
  let X : D2 ⥤ Type := Discrete.functor fun i => if i = 0 then PUnit else PEmpty
  exact PEmpty.elim (α.hom.app X PUnit.unit)
