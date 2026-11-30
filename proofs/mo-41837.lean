import OMAStatements.S_mo_41837

/- Carl Johan, MathOverflow question 41837. User omg previously reported a
   different minimax counterexample (answer 41865). Here the total prize is
   odd and each player has exactly the eight units needed for a majority. -/
set_option maxHeartbeats 4000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_41837.main) := by
  intro h
  have bad := h 5 8 4 [3, 1, 2, 5] 2 (by decide) (by decide) (by decide +kernel)
  exact (by decide : ¬ ((2 : ℕ) = 4 ∨ 2 = 4 - 1)) bad
