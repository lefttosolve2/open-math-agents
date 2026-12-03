import OMAStatements.S_mo_507285
import Mathlib

open CategoryTheory Opposite

theorem OMA.solution : type_of% @OMA.S_mo_507285.main := by
  intro C _ _
  refine ⟨preadditiveYoneda, inferInstance, inferInstance, fun X => inferInstance, ?_⟩
  intro X F G _ _ e he h
  obtain ⟨x, hx⟩ := he (op X) (h.app (op X) (𝟙 X))
  let g : preadditiveYoneda.obj X ⟶ F :=
    { app := fun Y => AddCommGrpCat.ofHom
        { toFun := fun f => F.map f.op x
          map_zero' := by
            change F.map (0 : op X ⟶ Y) x = 0
            rw [Functor.map_zero]
            rfl
          map_add' := fun f₁ f₂ => by
            have ha : (f₁ + f₂).op = f₁.op + f₂.op := rfl
            rw [ha, Functor.map_add]
            rfl }
      naturality := fun Y Z u => by
        ext f
        change F.map (u.unop ≫ f).op x = F.map u (F.map f.op x)
        have hcomp : (u.unop ≫ f).op = f.op ≫ u := rfl
        rw [hcomp, Functor.map_comp]
        rfl }
  refine ⟨g, ?_⟩
  ext Y f
  let f' : Y.unop ⟶ X := f
  change e.app Y (F.map f'.op x) = h.app Y f'
  have he_nat := congrArg (fun k : F.obj (op X) ⟶ G.obj Y => k x) (e.naturality f'.op)
  have hh_nat := congrArg
    (fun k : (preadditiveYoneda.obj X).obj (op X) ⟶ G.obj Y => k (𝟙 X)) (h.naturality f'.op)
  change e.app Y (F.map f'.op x) = G.map f'.op (e.app (op X) x) at he_nat
  change h.app Y (f' ≫ 𝟙 X) = G.map f'.op (h.app (op X) (𝟙 X)) at hh_nat
  rw [Category.comp_id] at hh_nat
  rw [he_nat, hx, ← hh_nat]
