import OMAStatements.S_mo_404630

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_404630.main := by
  classical
  rintro ⟨m, hF, hS⟩
  obtain ⟨f, hf⟩ := hS (fun i => 𝟙 (m i))
  obtain ⟨i, hi⟩ : ∃ i, i ∉ f.support := f.support.exists_notMem
  have h0 : f i = 0 := by simpa using hi
  have hid : 𝟙 (m i) = 0 := by
    have := congrFun hf i
    simp only [OMA.S_mo_404630.coproductComparison] at this
    rw [← this, h0]
  have hsub : ∀ x : m i, x = 0 := by
    intro x
    have := congrArg (fun g => g.hom x) hid
    simpa using this
  let X : OMA.S_mo_404630.Families := fun _ => ModuleCat.of ℚ ℚ
  let g : X ⟶ X := fun _ => 𝟙 _
  let h : X ⟶ X := fun j => if j = i then 0 else 𝟙 _
  have key : (coyoneda.obj (Opposite.op m)).map g = (coyoneda.obj (Opposite.op m)).map h := by
    ext φ
    funext j
    change φ j ≫ g j = φ j ≫ h j
    by_cases hj : j = i
    · subst hj
      ext x
      have : x = 0 := hsub x
      subst this
      simp
    · simp [g, h, hj]
  have := hF.map_injective key
  have := congrArg (fun k => (k i).hom (1 : ℚ)) this
  simp [g, h] at this
