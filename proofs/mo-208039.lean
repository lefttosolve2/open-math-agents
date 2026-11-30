import OMAStatements.S_mo_208039

open OMA.S_mo_208039

theorem OMA.solution : type_of% @OMA.S_mo_208039.main := by
  intro dx dy dt hx hy ht
  have h : step dx dy dt (step dx dy dt origin) (-1) 1 = -(dy * dt / (2 * dx)) := by
    norm_num [step, origin]
    field_simp
  refine ⟨h, ?_⟩
  rintro ⟨p, h0, hs, hn⟩
  have h1 : p 1 = step dx dy dt origin := (hs 0).trans (congrArg _ h0)
  have h2 : p 2 = step dx dy dt (step dx dy dt origin) :=
    (hs 1).trans (congrArg _ h1)
  have hp := hn 2 (-1) 1
  rw [h2, h] at hp
  have hpos : 0 < dy * dt / (2 * dx) := by positivity
  linarith
