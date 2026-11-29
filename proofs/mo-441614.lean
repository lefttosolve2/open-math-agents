import OMAStatements.S_mo_441614

open CategoryTheory CategoryTheory.Idempotents

theorem OMA.solution : type_of% @OMA.S_mo_441614.main := by
  intro C _
  constructor
  · constructor
    intro F e he
    have hf (X) (x : F.obj X) : e.app X (e.app X x) = e.app X x :=
      congrArg (fun t : F ⟶ F => t.app X x) he
    have hn {X Y} (f : X ⟶ Y) (x : F.obj X) :
        e.app Y (F.map f x) = F.map f (e.app X x) :=
      congrArg (fun t : F.obj X ⟶ F.obj Y => t x) (e.naturality f)
    let R : Cᵒᵖ ⥤ Type _ :=
      { obj X := {x : F.obj X // e.app X x = x}
        map f := ↾fun x => ⟨F.map f x.1, by rw [hn, x.2]⟩
        map_id X := by
          ext x
          simpa using congrArg (fun t : F.obj X ⟶ F.obj X => t x.1) (F.map_id X)
        map_comp f g := by ext x; exact congrArg (fun t => t x.1) (F.map_comp f g) }
    let i : R ⟶ F :=
      { app _ := ↾fun x => x.1
        naturality _ _ _ := rfl }
    let p : F ⟶ R :=
      { app X := ↾fun x => ⟨e.app X x, hf X x⟩
        naturality X Y f := by ext x; exact hn f x }
    refine ⟨R, i, p, ?_, ?_⟩
    · ext X x
      exact x.2
    · ext X x
      rfl
  · constructor
    intro P e he
    have hidem : e.f ≫ e.f = e.f :=
      congrArg (fun t : P ⟶ P => t.f) he
    let R : Karoubi C := ⟨P.X, e.f, hidem⟩
    let i : R ⟶ P := ⟨e.f, by change e.f ≫ e.f ≫ P.p = e.f; simp [hidem]⟩
    let p : P ⟶ R := ⟨e.f, by change P.p ≫ e.f ≫ e.f = e.f; rw [hidem]; simp⟩
    exact ⟨R, i, p, Karoubi.hom_ext _ _ hidem, Karoubi.hom_ext _ _ hidem⟩
