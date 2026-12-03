import OMAStatements.S_mo_238476

open OMA.S_mo_238476 in
theorem OMA.solution : type_of% @OMA.S_mo_238476.main := by
  refine ⟨?_, ⟨![0, 0, 1], by simp⟩⟩
  have hclosed : IsClosed {p : V × V × V | p.2.2 2 = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  have hsub : incidence ⊆ {p : V × V × V | p.2.2 2 = 0} := by
    rintro ⟨a, b, c⟩ ⟨ha, hb, hc⟩
    simp only [Set.mem_ofPred_eq]
    obtain ⟨s, t, hst⟩ := Submodule.mem_span_pair.mp hc
    simp only at ha hb hst ⊢
    rw [← hst]
    simp [ha, hb]
  intro p hp
  exact closure_minimal hsub hclosed hp
