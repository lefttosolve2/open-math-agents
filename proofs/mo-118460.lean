import OMAStatements.S_mo_118460

-- Problem: MO 118460 (the symmetric group on n letters has n! elements)
-- Credit: @dashu-code

theorem OMA.solution : type_of% @OMA.S_mo_118460.main := by
  intro n
  have h : Fintype.card (Equiv.Perm (Fin n)) = (Fintype.card (Fin n)).factorial := Fintype.card_perm
  simpa using h
