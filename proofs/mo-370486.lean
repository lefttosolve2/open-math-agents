import OMAStatements.S_mo_370486

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_370486.main := by
  intro I C D _ _ _ J _ F G η hη X
  constructor
  · intro α β h
    ext c
    let i := Functor.Initial.lift J c
    let f : J.obj i ⟶ c := Functor.Initial.homToLift J c
    let := hη i
    have h' : α.app (J.obj i) = β.app (J.obj i) :=
      (cancel_mono (η.app (J.obj i))).mp (NatTrans.congr_app h (J.obj i))
    calc
      α.app c = α.app (J.obj i) ≫ F.map f := by simpa using α.naturality f
      _ = β.app (J.obj i) ≫ F.map f := by rw [h']
      _ = β.app c := by simpa using (β.naturality f).symm
  · intro β
    let : ∀ i : I, IsIso ((Functor.whiskerLeft J η).app i) := hη
    let := NatIso.isIso_of_isIso_app (Functor.whiskerLeft J η)
    let γ : (Functor.const I).obj X ⟶ J ⋙ F := Functor.whiskerLeft J β ≫ inv (Functor.whiskerLeft J η)
    let s : Cone (J ⋙ F) := ⟨X, γ⟩
    refine ⟨(Functor.Initial.extendCone.obj s).π, ?_⟩
    ext c
    let i := Functor.Initial.lift J c
    let f : J.obj i ⟶ c := Functor.Initial.homToLift J c
    have hγ : γ.app i ≫ η.app (J.obj i) = β.app (J.obj i) := by
      have h : γ ≫ Functor.whiskerLeft J η = Functor.whiskerLeft J β := by simp [γ]
      exact NatTrans.congr_app h i
    change (Functor.Initial.extendCone.obj s).π.app c ≫ η.app c = β.app c
    rw [Functor.Initial.extendCone_obj_π_app' s f]
    change (γ.app i ≫ F.map f) ≫ η.app c = β.app c
    rw [Category.assoc, η.naturality, ← Category.assoc, hγ]
    simpa using (β.naturality f).symm
