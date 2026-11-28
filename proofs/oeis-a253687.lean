import OMAStatements.S_oeis_a253687

-- Problem: A253687, Barker's recurrence for n > 7 fails at n = 9.
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! At n = 9 the recurrence asks for a(9) = 2*a(8) - a(7) + a(5) - 2*a(4) + a(3)
= 2*129 - 94 + 39 - 2*21 + 10 = 171, but the definition gives a(9) = 167. -/

open OMA.S_oeis_a253687 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a253687.main) := by
  intro h
  have h9 := h 9 (by norm_num)
  have e : ((a 9 : ℕ) : ℤ) = 167 ∧ ((a 8 : ℕ) : ℤ) = 129 ∧ ((a 7 : ℕ) : ℤ) = 94 ∧
      ((a 5 : ℕ) : ℤ) = 39 ∧ ((a 4 : ℕ) : ℤ) = 21 ∧ ((a 3 : ℕ) : ℤ) = 10 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  obtain ⟨e9, e8, e7, e5, e4, e3⟩ := e
  norm_num at h9
  rw [e9, e8, e7, e5, e4, e3] at h9
  norm_num at h9
