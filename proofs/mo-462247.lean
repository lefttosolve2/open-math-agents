import OMAStatements.S_mo_462247

-- Problem: Filling in some missing squares for classes of power series
-- Upstream: formal-conjectures statements/mo-462247.lean:0 (declaration OMA.S_mo_462247.main)
-- Credit: @Krishiv-Thakuria (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_462247.main := by
  intro n
  have h : (n + 1) * Nat.choose (2 * (n + 1)) (n + 1) = 2 * (2 * n + 1) * Nat.choose (2 * n) n := by
    have h0 := Nat.succ_mul_centralBinom_succ n
    unfold Nat.centralBinom at h0
    exact h0
  refine ⟨h, ?_⟩
  calc (n + 1) ^ 2 * (Nat.choose (2 * (n + 1)) (n + 1)) ^ 2
      = ((n + 1) * Nat.choose (2 * (n + 1)) (n + 1)) ^ 2 := by ring
    _ = (2 * (2 * n + 1) * Nat.choose (2 * n) n) ^ 2 := by rw [h]
    _ = 4 * (2 * n + 1) ^ 2 * (Nat.choose (2 * n) n) ^ 2 := by ring
