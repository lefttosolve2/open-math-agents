import OMAStatements.S_mo_180963

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_180963.main := by
  intro n
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · constructor
    · intro _
      ring_nf
      omega
    · intro h
      omega
  · constructor
    · intro h
      omega
    · intro _
      ring_nf
      omega
