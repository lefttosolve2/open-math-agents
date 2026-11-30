import OMAStatements.S_oeis_a179988

-- Problem: A179988: Smallest m such that n = sum of digits of A108971(m).
-- Upstream: formal-conjectures statements/oeis-a179988.lean:0 (declaration OMA.S_oeis_a179988.main)
-- Credit: @hamishll (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_oeis_a179988.main := by
  intro n hn
  unfold OMA.S_oeis_a179988.a
  rw [if_neg (Nat.not_lt.mpr hn)]
