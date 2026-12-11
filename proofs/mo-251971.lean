import OMAStatements.S_mo_251971
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251971.main) := by
  intro h
  obtain ⟨_, G, _⟩ := h 0 (fun i => i.elim0) ⟨fun i => i.elim0, fun j => j.elim0⟩
    ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      Matrix.det_isEmpty.trans (Fin.prod_univ_zero _).symm⟩
  exact G.one.elim0
