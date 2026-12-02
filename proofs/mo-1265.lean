import OMAStatements.S_mo_1265

-- Problem: The existence of primitive and sufficiently ample line bundles on K3 surfaces?
-- Upstream: formal-conjectures statements/mo-1265.lean:0 (declaration OMA.S_mo_1265.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_1265.main := by
  intro k hk ⟨m, hm⟩
  by_cases h : m ≤ 2 * k + 1
  · have h1 : m * m ≤ (2 * k + 1) * (2 * k + 1) := Nat.mul_le_mul h h
    have h2 : (2 * k + 1) * (2 * k + 1) + 2 * k = 2 * k * (2 * k + 3) + 1 := by grind
    have h3 : m ^ 2 = m * m := Nat.pow_two m
    omega
  · have h' : 2 * k + 2 ≤ m := by omega
    have h1 : (2 * k + 2) * (2 * k + 2) ≤ m * m := Nat.mul_le_mul h' h'
    have h2 : (2 * k + 2) * (2 * k + 2) = 2 * k * (2 * k + 3) + 2 * k + 4 := by grind
    have h3 : m ^ 2 = m * m := Nat.pow_two m
    omega
