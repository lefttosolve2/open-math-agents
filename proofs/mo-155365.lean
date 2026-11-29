import OMAStatements.S_mo_155365

open CategoryTheory OMA.S_mo_155365

theorem OMA.solution : type_of% @OMA.S_mo_155365.main := by
  intro C _ F
  constructor
  · constructor
    · rintro ⟨x, a⟩ ⟨y, b⟩ h
      have hx : x = y := congrArg (fun p => p.val.1) h
      subst y
      have hf := congrArg (fun p => p.val.2) h
      cases hf
      rfl
    · rintro ⟨⟨x, ⟨c, a⟩⟩, h⟩
      change F.obj x = c at h
      subst c
      exact ⟨⟨x, a⟩, rfl⟩
  · intro X Y
    constructor
    · rintro ⟨f, a⟩ ⟨g, b⟩ h
      have hf : f = g := congrArg (fun p => p.val.1) h
      subst g
      have hb := congrArg (fun p => p.val.2) h
      cases hb
      rfl
    · rintro ⟨⟨f, ⟨g, b⟩⟩, h⟩
      change F.map f = g at h
      subst g
      exact ⟨⟨f, b⟩, rfl⟩
