-- Credit: @longvvy
import OMAStatements.S_mo_158836

theorem OMA.solution : type_of% @OMA.S_mo_158836.main := by
  intro p k hp hk x
  haveI := Fact.mk hp
  simp only [Algebra.trace_self_apply]
  constructor
  · rintro ⟨h, _⟩
    exact h
  · intro h
    subst h
    simp [hk.ne']
