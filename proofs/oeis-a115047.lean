import OMAStatements.S_oeis_a115047

-- First solve: @Volkopat, PR #83243.
-- Earlier shortening: @momiji555.
-- At p = 3, the target would claim that 3 divides b 0 = 1.

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a115047.main) := by
  intro h
  have bad := h 3 (by decide) (by decide)
  simp [OMA.S_oeis_a115047.b] at bad
