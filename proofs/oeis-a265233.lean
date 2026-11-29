import OMAStatements.S_oeis_a265233

-- Problem: A265233, Mathar's recurrence (no range given) fails at n = 3.
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! At n = 3 the recurrence reads 9*a(3) - 120*a(2) + 384*a(1) - 288*a(0) = 0. With a(0) = 1,
a(1) = 1 and a(2) = 7 (finite counts, by `decide +kernel`) this says 9*a(3) = 744, which is
impossible since 9 does not divide 744. -/

namespace OMA_A265233_Proof

open OMA.S_oeis_a265233

theorem a0 : a 0 = 1 := by decide +kernel

theorem a1 : a 1 = 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem a2 : a 2 = 7 := by decide +kernel

end OMA_A265233_Proof

open OMA.S_oeis_a265233 OMA_A265233_Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a265233.main) := by
  intro h
  have h3 := h 3 (le_refl 3)
  rw [show (3 : ℕ) - 1 = 2 by norm_num, show (3 : ℕ) - 2 = 1 by norm_num,
    show (3 : ℕ) - 3 = 0 by norm_num, a0, a1, a2] at h3
  generalize (a 3 : ℤ) = x at h3
  norm_num at h3
  all_goals omega
