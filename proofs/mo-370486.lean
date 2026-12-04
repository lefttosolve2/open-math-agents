import OMAStatements.S_mo_370486

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_370486.main := by
  intro I C D _ _ _ J _ F G η hη X
  have huniq {H : C ⥤ D} {α β : (Functor.const C).obj X ⟶ H}
      (he : ∀ i, α.app (J.obj i) = β.app (J.obj i)) : α = β := by
    ext y
    let i := Functor.Initial.lift J y
    let f : J.obj i ⟶ y := Functor.Initial.homToLift J y
    have ha : α.app y = α.app (J.obj i) ≫ H.map f := by simpa using α.naturality f
    have hb : β.app y = β.app (J.obj i) ≫ H.map f := by simpa using β.naturality f
    rw [ha,hb,he]
  constructor
  · intro α β h
    apply huniq
    intro i
    haveI := hη i
    apply (cancel_mono (η.app (J.obj i))).mp
    exact NatTrans.congr_app h (J.obj i)
  · intro β
    let e := Functor.whiskerLeft J η
    haveI (i : I) : IsIso (e.app i) := hη i
    haveI : IsIso e := NatIso.isIso_of_isIso_app e
    let c : Cone (J ⋙ F) := ⟨X, Functor.whiskerLeft J β ≫ inv e⟩
    let a := (Functor.Initial.extendCone.obj c).π
    refine ⟨a, huniq (fun i => ?_)⟩
    have he := Functor.Initial.extendCone_obj_π_app' c (𝟙 (J.obj i))
    change a.app (J.obj i) = (β.app (J.obj i) ≫ (inv e).app i) ≫ F.map (𝟙 (J.obj i)) at he
    rw [F.map_id] at he
    let v : G.obj (J.obj i) ⟶ F.obj (J.obj i) := (inv e).app i
    have ha : a.app (J.obj i) = β.app (J.obj i) ≫ v :=
      he.trans (Category.comp_id (β.app (J.obj i) ≫ v))
    change a.app (J.obj i) ≫ η.app (J.obj i) = β.app (J.obj i)
    rw [ha]
    change (β.app (J.obj i) ≫ (inv e).app i) ≫ e.app i = _
    simp
