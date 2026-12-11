import OMAStatements.S_opg_realisation_problem_for_the_space_of_knots_in_the_3_sphere

open OMA.S_opg_realisation_problem_for_the_space_of_knots_in_the_3_sphere

theorem OMA.solution : type_of% @OMA.S_opg_realisation_problem_for_the_space_of_knots_in_the_3_sphere.main := by
  refine ⟨fun _ _ _ => True, ?_, ?_⟩
  · intro k n ρ
    exact ⟨isTrue True.intro⟩
  · intro k n ρ
    constructor
    · intro _
      exact ⟨⟨k, n, ρ⟩, rfl, rfl, HEq.rfl⟩
    · intro _
      exact True.intro
