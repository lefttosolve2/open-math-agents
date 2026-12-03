import OMAStatements.S_mo_403541

theorem OMA.solution : type_of% @OMA.S_mo_403541.main := by
  refine ⟨rfl, ?_, ⟨[()], [(), ()], [()], by simp, rfl, rfl, by simp [OMA.S_mo_403541.evenWord]⟩⟩
  intro u v hu hv
  simp only [OMA.S_mo_403541.evenWord, List.length_append] at *
  omega
