import OMAStatements.S_mo_437473

open CategoryTheory OMA.S_mo_437473

theorem OMA.solution : type_of% @OMA.S_mo_437473.main := by
  intro C _ T S φ
  constructor
  · rintro ⟨hη, hμ⟩
    let f : MonadHom T S :=
      { app := φ.app
        naturality := φ.naturality
        app_η := hη
        app_μ := fun X => by simpa only [Category.assoc] using hμ X }
    refine ⟨f, fun _ => rfl, ?_⟩
    intro g hg
    apply MonadHom.ext
    ext X
    exact hg X
  · rintro ⟨f, hf, _⟩
    constructor
    · intro X
      rw [← hf]
      exact f.app_η X
    · intro X
      simp_rw [← hf]
      simpa only [Category.assoc] using f.app_μ X
