import OMAStatements.S_oeis_a301674

-- Problem: A301674, Mathar's identity (no range given) fails at n = 1.
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! At n = 1: 9*a(1) = 36, while 40 - 18*(-1) - 6*(-1)*A076118(2) + 6*A049347(1)
- 4*A049347(0) = 40 + 18 + 6 - 6 - 4 = 54 (A076118(2) = 1). -/

open OMA.S_oeis_a301674 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a301674.main) := by
  intro h
  exact absurd (h 1 (le_refl 1)) (by decide +kernel)
