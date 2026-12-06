import OMAStatements.S_mo_370486

open CategoryTheory

namespace OMA.mo370486

universe uI uC uD vI vC vD

theorem restrict_eq {I : Type uI} {C : Type uC} {D : Type uD}
    [Category.{vI} I] [Category.{vC} C] [Category.{vD} D]
    (J : I ⥤ C) [J.Initial] {F : C ⥤ D} {X : D}
    (α : (Functor.const C).obj X ⟶ F) (d : C) :
    α.app d = α.app (J.obj (Functor.Initial.lift J d)) ≫ F.map (Functor.Initial.homToLift J d) := by
  have := α.naturality (Functor.Initial.homToLift J d)
  simp only [Functor.const_obj_map] at this
  exact (Category.id_comp _).symm.trans this

theorem restrict_inj {I : Type uI} {C : Type uC} {D : Type uD}
    [Category.{vI} I] [Category.{vC} C] [Category.{vD} D]
    (J : I ⥤ C) [J.Initial] {F : C ⥤ D} {X : D}
    (α β : (Functor.const C).obj X ⟶ F) (h : ∀ i, α.app (J.obj i) = β.app (J.obj i)) :
    α = β := by
  ext d
  rw [restrict_eq J α d, restrict_eq J β d, h]

end OMA.mo370486

open OMA.mo370486 in
theorem OMA.solution : type_of% @OMA.S_mo_370486.main := by
  intro I C D _ _ _ J _ F G η hη X
  constructor
  · intro α β hαβ
    apply restrict_inj J
    intro i
    have := congrArg (fun γ : (Functor.const C).obj X ⟶ G => γ.app (J.obj i)) hαβ
    simp only [NatTrans.comp_app] at this
    exact (cancel_mono (η.app (J.obj i))).1 this
  · intro γ
    let c : Limits.Cone (J ⋙ F) :=
      { pt := X
        π :=
          { app := fun i => γ.app (J.obj i) ≫ inv (η.app (J.obj i))
            naturality := by
              intro i i' f
              dsimp
              rw [Category.id_comp, IsIso.comp_inv_eq, Category.assoc, Category.assoc,
                η.naturality, IsIso.inv_hom_id_assoc]
              have := γ.naturality (J.map f)
              simp only [Functor.const_obj_map] at this
              exact (Category.id_comp _).symm.trans this } }
    let α : (Functor.const C).obj X ⟶ F := (Functor.Initial.extendCone.obj c).π
    have hα : ∀ i, α.app (J.obj i) = c.π.app i := by
      intro i
      have h := Functor.Initial.extendCone_obj_π_app' c (𝟙 (J.obj i))
      refine h.trans ?_
      have e : F.map (𝟙 (J.obj i)) = 𝟙 _ := F.map_id _
      rw [e]
      exact Category.comp_id _
    refine ⟨α, ?_⟩
    apply restrict_inj J
    intro i
    change α.app (J.obj i) ≫ η.app (J.obj i) = γ.app (J.obj i)
    rw [hα]
    simp [c]

