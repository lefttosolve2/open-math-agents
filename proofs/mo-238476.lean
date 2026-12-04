import OMAStatements.S_mo_238476

-- Problem: secant incidence closure
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)

open OMA.S_mo_238476 in
theorem OMA.solution : type_of% @OMA.S_mo_238476.main := by
  refine ⟨fun p hp => ?_, ⟨fun _ => 1, by simp⟩⟩
  have hc : IsClosed {q : V × V × V | q.2.2 2 = 0} :=
    isClosed_eq ((continuous_apply 2).comp (continuous_snd.comp continuous_snd)) continuous_const
  have hs : incidence ⊆ {q : V × V × V | q.2.2 2 = 0} := by
    rintro q ⟨h1, h2, h3⟩
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp h3
    show q.2.2 2 = 0
    rw [← hab]
    simp [h1, h2]
  exact closure_minimal hs hc hp
