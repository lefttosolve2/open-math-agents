import OMAStatements.S_mo_127027

open OMA.S_mo_127027

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_127027.main) := by
  intro h
  have key := h {0} {0}
    ⟨{0}, ⟨1, fun i hi => by simpa using hi⟩, ⟨1, fun i hi => by simpa using hi⟩, rfl⟩
    Finset.univ ⟨1, fun i _ => Finset.mem_univ i⟩ ⟨Equiv.swap 0 1, fun i _ => Finset.mem_univ i⟩
  have h2 := congrArg (fun d => d.2 0) key
  simp [pull, canonical] at h2
