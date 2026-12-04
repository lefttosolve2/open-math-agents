import OMAStatements.S_mo_370486
import Mathlib

open CategoryTheory

theorem OMA.restr_inj {I : Type*} {C : Type*} {D : Type*}
    [Category I] [Category C] [Category D]
    (J : I ⥤ C) [J.Initial] {F : C ⥤ D} {X : D}
    (α β : (Functor.const C).obj X ⟶ F)
    (h : ∀ i, α.app (J.obj i) = β.app (J.obj i)) : α = β := by
  ext c
  obtain ⟨a⟩ : Nonempty (CostructuredArrow J c) := inferInstance
  have h1 : α.app c = α.app (J.obj a.left) ≫ F.map a.hom := by
    simpa using α.naturality a.hom
  have h2 : β.app c = β.app (J.obj a.left) ≫ F.map a.hom := by
    simpa using β.naturality a.hom
  rw [h1, h2, h a.left]

theorem OMA.solution : type_of% @OMA.S_mo_370486.main := by
  intro I C D _ _ _ J _ F G η hη X
  constructor
  · intro α β hab
    simp only at hab
    apply OMA.restr_inj J
    intro i
    have := congrArg (fun t => NatTrans.app t (J.obj i)) hab
    simp only [NatTrans.comp_app] at this
    exact (cancel_mono (η.app (J.obj i))).1 this
  · intro γ
    let c : Limits.Cone (J ⋙ F) :=
      { pt := X
        π := { app := fun i => γ.app (J.obj i) ≫ inv (η.app (J.obj i))
               naturality := by
                 intro i i' f
                 simp only [Functor.const_obj_obj, Functor.comp_obj, Functor.const_obj_map,
                   Category.id_comp, Functor.comp_map]
                 rw [IsIso.comp_inv_eq, Category.assoc, Category.assoc, η.naturality,
                   IsIso.inv_hom_id_assoc]
                 have := γ.naturality (J.map f)
                 simpa using this } }
    let α : (Functor.const C).obj X ⟶ F := (Functor.Initial.extendCone.obj c).π
    refine ⟨α, ?_⟩
    apply OMA.restr_inj J
    intro i
    simp only [NatTrans.comp_app]
    show (Functor.Initial.extendCone.obj c).π.app (J.obj i) ≫ _ = _
    rw [Functor.Initial.extendCone_obj_π_app' c (𝟙 (J.obj i))]
    show ((γ.app (J.obj i) ≫ inv (η.app (J.obj i))) ≫ F.map (𝟙 (J.obj i))) ≫
      η.app (J.obj i) = γ.app (J.obj i)
    simp
