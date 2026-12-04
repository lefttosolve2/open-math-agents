import OMAStatements.S_mo_180963

-- Problem: mo-180963
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_180963.main := by
  intro n
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' n
  · subst hk
    have e : (2*k)^2+1 = 4*(k*k)+1 := by ring
    rw [e]; constructor <;> intro h <;> omega
  · subst hk
    have e : (2*k+1)^2+1 = 4*(k*k+k)+2 := by ring
    rw [e]; constructor <;> intro h <;> omega
