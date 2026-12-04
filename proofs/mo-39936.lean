import OMAStatements.S_mo_39936

open CategoryTheory OMA.S_mo_39936 in
theorem OMA.solution : type_of% @OMA.S_mo_39936.main := by
  intro C _ E L p q h
  obtain ⟨e, he⟩ := h
  letI := p.epi
  exact ⟨e, he, fun i hi => Iso.ext ((cancel_epi p.quotient).mp (hi.trans he.symm))⟩
