import OMAStatements.S_mo_426988

theorem OMA.solution : type_of% @OMA.S_mo_426988.main := by
  intro n φ rows hp hc a
  constructor
  · rintro ⟨r, hr, h⟩
    exact (hp r hr).2.1 a h
  · rintro ⟨t, ht, h⟩
    obtain ⟨r, hr, hsub⟩ := hc t ht
    exact ⟨r, hr, fun l hl => h l (hsub hl)⟩
