import OMAStatements.S_mo_352286

open OMA.S_mo_352286 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_352286.main) := fun h => by
  obtain ⟨n, s, ⟨e⟩⟩ := h 0 1 ⟨1, by simp [totalChernPoint]⟩
  have h1 := e.finrank_eq
  simp only [Fiber, Module.finrank_prod, Module.finrank_fin_fun] at h1
  omega
