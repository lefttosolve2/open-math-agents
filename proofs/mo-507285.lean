import OMAStatements.S_mo_507285

open CategoryTheory Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_507285.main := by
  intro C _ _
  refine ⟨preadditiveYoneda,inferInstance,inferInstance,fun _ => inferInstance,?_⟩
  intro X F G _ _ e he h
  obtain ⟨x,hx⟩ := he (op X) (h.app (op X) (𝟙 X))
  let g : preadditiveYoneda.obj X ⟶ F := {
    app := fun Y => AddCommGrpCat.ofHom {
      toFun := fun f : Y.unop ⟶ X => F.map f.op x
      map_zero' := by change F.map (0 : op X ⟶ Y) x = 0; rw [F.map_zero]; rfl
      map_add' := fun f g => by
        change F.map ((show Y.unop ⟶ X from f).op + (show Y.unop ⟶ X from g).op) x = _
        rw [F.map_add]; rfl }
    naturality := by
      intro Y Z f
      apply AddCommGrpCat.ext
      intro u
      change F.map (f.unop ≫ u).op x = F.map f (F.map u.op x)
      change F.map (u.op ≫ f) x = _
      rw [F.map_comp]; rfl }
  refine ⟨g,?_⟩
  apply NatTrans.ext
  funext Y
  apply AddCommGrpCat.ext
  intro f
  change e.app Y (F.map f.op x) = h.app Y f
  have n := congrArg (fun z : F.obj (op X) ⟶ G.obj Y => z x) (e.naturality f.op)
  change e.app Y (F.map f.op x) = G.map f.op (e.app (op X) x) at n
  rw [n,hx]
  have m := congrArg (fun z : (preadditiveYoneda.obj X).obj (op X) ⟶ G.obj Y => z (𝟙 X)) (h.naturality f.op)
  change h.app Y (f ≫ 𝟙 X) = G.map f.op (h.app (op X) (𝟙 X)) at m
  exact m.symm.trans (congrArg (fun u : Y.unop ⟶ X => h.app Y u) (Category.comp_id (show Y.unop ⟶ X from f)))
