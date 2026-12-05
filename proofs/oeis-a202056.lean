import OMAStatements.S_oeis_a202056

-- Problem: A202056: Smallest d such that Mordell's elliptic curve x^3-y^2=d (for positive d) has an integral point in the quadratic extension sqrt(A20
-- Upstream: formal-conjectures statements/oeis-a202056.lean:0 (declaration OMA.S_oeis_a202056.main)
-- Credit: @peva3 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_oeis_a202056.main := by
    first | decide | rfl | simp | norm_num | omega | aesop | tauto
