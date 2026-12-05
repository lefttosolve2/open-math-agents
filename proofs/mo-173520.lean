import OMAStatements.S_mo_173520

theorem OMA.solution : type_of% @OMA.S_mo_173520.main := by
  intro a b hab ha hb
  have h := frobeniusNumber_iff.mp (frobeniusNumber_pair hab ha hb)
  constructor
  · rintro ⟨i, j, e⟩
    apply h.1
    exact (AddSubmonoid.mem_closure_pair _ _ _).2 ⟨i, j, by simpa [nsmul_eq_mul] using e.symm⟩
  · intro k hk
    obtain ⟨i, j, e⟩ := (AddSubmonoid.mem_closure_pair _ _ _).1 (h.2 k hk)
    exact ⟨i, j, by simpa [nsmul_eq_mul] using e.symm⟩
