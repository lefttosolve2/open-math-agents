import OMAStatements.S_oeis_a172470

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.key2 (n : ℕ) : OMA.S_oeis_a172470.a172470 n = 9 ∨ OMA.S_oeis_a172470.a172470 n = 52 ∨ OMA.S_oeis_a172470.a172470 n = 61 := by
  have hall : ∀ x ∈ OMA.S_oeis_a172470.a172470List, x = 9 ∨ x = 52 ∨ x = 61 := by
    intro x hx
    simp [OMA.S_oeis_a172470.a172470List] at hx
    omega
  unfold OMA.S_oeis_a172470.a172470
  by_cases h : n - 1 < OMA.S_oeis_a172470.a172470List.length
  · rw [List.getD_eq_getElem _ _ h]
    exact hall _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ (by omega)]
    simp

theorem OMA.solution : type_of% @OMA.S_oeis_a172470.main := by
  intro n _
  simpa using OMA.key2 n
