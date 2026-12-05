import OMAStatements.S_mo_507285

open CategoryTheory Opposite

private def representingMap {C : Type} [SmallCategory C] [Preadditive C]
    (F : Cᵒᵖ ⥤ AddCommGrpCat.{0}) [F.Additive] (X : C) (p : F.obj (op X)) :
    preadditiveYoneda.obj X ⟶ F where
  app Y := AddCommGrpCat.ofHom
    { toFun := fun g => F.map (Quiver.Hom.op g) p
      map_zero' := by
        change F.map ((0 : unop Y ⟶ X).op) p = 0
        simp
      map_add' := by
        intro g h
        change unop Y ⟶ X at g h
        change F.map (g + h).op p = F.map g.op p + F.map h.op p
        simp [op_add] }
  naturality Y Z f := by
    ext g
    change unop Y ⟶ X at g
    change F.map (Quiver.Hom.op (f.unop ≫ g)) p = F.map f (F.map (Quiver.Hom.op g) p)
    rw [op_comp, F.map_comp]
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_507285.main := by
  intro C _ _
  refine ⟨preadditiveYoneda, inferInstance, inferInstance, fun _ => inferInstance, ?_⟩
  intro X F G _ _ e he h
  obtain ⟨p, hp⟩ := he (op X) (h.app (op X) (𝟙 X))
  refine ⟨representingMap F X p, ?_⟩
  ext Y g
  change unop Y ⟶ X at g
  change e.app Y (F.map (Quiver.Hom.op g) p) = h.app Y g
  have h₁ := congrArg (fun f : F.obj (op X) ⟶ G.obj Y => f p) (e.naturality g.op)
  have h₂ := congrArg (fun f : (preadditiveYoneda.obj X).obj (op X) ⟶ G.obj Y => f (𝟙 X))
    (h.naturality g.op)
  change e.app Y (F.map (Quiver.Hom.op g) p) =
    G.map (Quiver.Hom.op g) (e.app (op X) p) at h₁
  change h.app Y (g ≫ 𝟙 X) = G.map (Quiver.Hom.op g) (h.app (op X) (𝟙 X)) at h₂
  rw [h₁, hp, ← h₂, Category.comp_id]
