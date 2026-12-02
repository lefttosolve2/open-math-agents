import OMAStatements.S_mo_487232


theorem OMA.solution : type_of% @OMA.S_mo_487232.main := by
  intro n u hu
  have : {p : EuclideanSpace ℝ (Fin n) × ℝ | p.2 = u p.1} = Set.range (fun x => (x, u x)) := by
    ext p
    constructor
    · intro h
      exact ⟨p.1, Prod.ext rfl h.symm⟩
    · rintro ⟨x, rfl⟩
      rfl
  rw [this]
  exact isPathConnected_range (continuous_id.prodMk hu)
